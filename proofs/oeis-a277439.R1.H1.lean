import OMAReductions.R_oeis_a277439_R1

/-!
# The large-prime-factor branch of OEIS A277439

The original recurrence conjecture is due to Mats Granvik; the reduction is
by @ATLAS33137. This proves H1 only.

An iterated divisor contributing to a nonzero p-adic valuation has an
integer certificate: its index is within k of k times a multiple of p.
After an initial proper-divisor step, the error is at most k minus the
initial quotient. The p² bound then pins down the nearby multiple of p.
For a neighbor divisible by p, the valuation sum counts its proper
divisors divisible by p. For the opposite neighbor, only the quotient
by 2 can contribute. Halving strictly decreases the divisor count, so
this correction cannot cancel the positive contribution.
-/

open OMA.S_oeis_a277439 Finset

namespace A277439Proof

private def factor (n m i : ℕ) : ℚ :=
  if m / (i + 1) < n then
    if (i + 1) ∣ m then c (m / (i + 1)) else 1
  else 1

private theorem c_eq (n : ℕ) :
    c n = (n : ℚ) / (∏ i ∈ Icc 1 (n-1), factor n (n+1) i) /
      (∏ i ∈ Icc 1 (n-1), factor n (n-1) i) := by
  rw [c]
  rfl

private theorem c_pos (n : ℕ) (hn : 0 < n) : 0 < c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have H (m : ℕ) (hm : 0 < m) (i : ℕ) : 0 < factor n m i := by
      unfold factor
      split_ifs with h hd
      · exact ih _ h (Nat.div_pos (Nat.le_of_dvd hm hd) (by omega))
      · norm_num
      · norm_num
    have hplus : 0 < ∏ i ∈ Icc 1 (n-1), factor n (n+1) i :=
      prod_pos fun i _ => H (n+1) (by omega) i
    rcases n with _ | n
    · omega
    rcases n with _ | n
    · rw [c_eq]; norm_num
    · have hminus : 0 < ∏ i ∈ Icc 1 (n+1+1-1), factor (n+1+1) (n+1+1-1) i :=
        prod_pos fun i _ => H _ (by omega) i
      rw [c_eq]
      exact div_pos (div_pos (by positivity) hplus) hminus

private theorem factor_ne_zero (n m i : ℕ) (hm : 0 < m) : factor n m i ≠ 0 := by
  unfold factor
  split_ifs with h hd
  · exact (c_pos _ (Nat.div_pos (Nat.le_of_dvd hm hd) (by omega))).ne'
  · norm_num
  · norm_num

private theorem val_prod (p : ℕ) [Fact p.Prime] {α : Type} (s : Finset α)
    (f : α → ℚ) (hf : ∀ a ∈ s, f a ≠ 0) :
    padicValRat p (∏ a ∈ s, f a) = ∑ a ∈ s, padicValRat p (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hb := hf a (mem_insert_self a s)
    have hs : ∀ b ∈ s, f b ≠ 0 := fun b h => hf b (mem_insert_of_mem h)
    rw [prod_insert ha, sum_insert ha, padicValRat.mul hb (prod_ne_zero_iff.mpr hs), ih hs]

private theorem val_c (p n : ℕ) [Fact p.Prime] (hn : 1 < n) :
    padicValRat p (c n) = (padicValNat p n : ℤ) -
      (∑ i ∈ Icc 1 (n-1), padicValRat p (factor n (n+1) i)) -
      (∑ i ∈ Icc 1 (n-1), padicValRat p (factor n (n-1) i)) := by
  have hp : (∏ i ∈ Icc 1 (n-1), factor n (n+1) i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => factor_ne_zero n (n+1) i (by omega)
  have hm : (∏ i ∈ Icc 1 (n-1), factor n (n-1) i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => factor_ne_zero n (n-1) i (by omega)
  have hq : (n : ℚ) ≠ 0 := by positivity
  rw [c_eq, padicValRat.div (div_ne_zero hq hp) hm, padicValRat.div hq hp,
    padicValRat.of_nat,
    val_prod _ _ _ (fun i _ => factor_ne_zero n (n+1) i (by omega)),
    val_prod _ _ _ (fun i _ => factor_ne_zero n (n-1) i (by omega))]

private theorem lift_cert (n m i p : ℕ) [Fact p.Prime]
    (hi : i ∈ Icc 1 (n-1)) (h0 : padicValRat p (factor n m i) ≠ 0)
    (ih : ∀ x < n, padicValRat p (c x) ≠ 0 →
      ∃ k t : ℕ, 0 < k ∧ p ≤ t ∧ p ∣ t ∧
        -(k : ℤ) < (x : ℤ) - k*t ∧ (x : ℤ) - k*t < k) :
    ∃ k t : ℕ, i+1 ≤ k ∧ (i+1) ∣ k ∧ p ≤ t ∧ p ∣ t ∧
        -((k : ℤ) - (i+1 : ℕ)) ≤ (m : ℤ) - k*t ∧
          (m : ℤ) - k*t ≤ (k : ℤ) - (i+1 : ℕ) := by
  have H := (mem_Icc.mp hi).1
  unfold factor at h0
  split_ifs at h0 with hx hd
  · obtain ⟨k,t,hk,ht,hdvd,hl,hu⟩ := ih _ hx h0
    have he : (i+1) * (m/(i+1)) = m := Nat.mul_div_cancel' hd
    have hE : ((i : ℤ) + 1) * ((m/(i+1) : ℕ) : ℤ) = m := by exact_mod_cast he
    have hq : 0 ≤ (i : ℤ)+1 := by positivity
    have L := mul_le_mul_of_nonneg_left (show 1-(k : ℤ) ≤ (↑(m/(i+1)) : ℤ)-k*t by omega) hq
    have U := mul_le_mul_of_nonneg_left (show (↑(m/(i+1)) : ℤ)-k*t ≤ (k : ℤ)-1 by omega) hq
    have hkq : i+1 ≤ (i+1)*k := by
      simpa using Nat.mul_le_mul_left (i+1) (show 1 ≤ k by omega)
    refine ⟨(i+1)*k,t,hkq,dvd_mul_right _ _,ht,hdvd,?_,?_⟩
    · push_cast
      nlinarith only [L,hE]
    · push_cast
      nlinarith only [U,hE]
  · exact (h0 (padicValRat.one)).elim
  · exact (h0 (padicValRat.one)).elim

private theorem cert (p n : ℕ) [Fact p.Prime] (hv : padicValRat p (c n) ≠ 0) :
    ∃ k t : ℕ, 0 < k ∧ p ≤ t ∧ p ∣ t ∧
      -(k : ℤ) < (n : ℤ) - k*t ∧ (n : ℤ) - k*t < k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hn : 1 < n := by
      by_contra! h
      interval_cases n <;> exact hv (by rw [c_eq]; norm_num)
    by_cases h : p ∣ n
    · refine ⟨1,n,by omega,Nat.le_of_dvd (by omega) h,h,?_⟩
      norm_num
    · have hp : padicValNat p n = 0 := padicValNat.eq_zero_of_not_dvd h
      have hσ : (∃ i ∈ Icc 1 (n-1), padicValRat p (factor n (n+1) i) ≠ 0) ∨
          (∃ i ∈ Icc 1 (n-1), padicValRat p (factor n (n-1) i) ≠ 0) := by
        by_contra! H
        obtain ⟨H1,H2⟩ := H
        rw [val_c p n hn, hp, sum_eq_zero H1, sum_eq_zero H2] at hv
        exact hv (by norm_num)
      rcases hσ with ⟨i,hi,h0⟩ | ⟨i,hi,h0⟩
      · obtain ⟨k,t,hk,_,ht,hd,hl,hu⟩ := lift_cert n (n+1) i p hi h0 ih
        have hI := (mem_Icc.mp hi).1
        refine ⟨k,t,by omega,ht,hd,?_⟩
        push_cast at hl hu
        omega
      · obtain ⟨k,t,hk,_,ht,hd,hl,hu⟩ := lift_cert n (n-1) i p hi h0 ih
        have hI := (mem_Icc.mp hi).1
        have hj : (↑(n-1) : ℤ) = n-1 := by omega
        rw [hj] at hl hu
        push_cast at hl hu
        exact ⟨k,t,by omega,ht,hd,by omega⟩

private def proper (m : ℕ) : Finset ℕ :=
  m.divisors.filter fun d => 1 < d ∧ d < m

private theorem proper_iff {m d : ℕ} : d ∈ proper m ↔ d ∣ m ∧ 1 < d ∧ d < m := by
  unfold proper
  rw [mem_filter, Nat.mem_divisors]
  omega

private def dv (p m : ℕ) : ℤ :=
  ∑ d ∈ proper m, padicValRat p (c d)

private theorem reindex (p n m : ℕ) (hn : 2 ≤ n) (hm : 0 < m) (hmax : m ≤ n+1) :
    (∑ i ∈ Icc 1 (n-1), padicValRat p (factor n m i)) = dv p m := by
  classical
  let good (i : ℕ) : Prop := m/(i+1) < n ∧ (i+1) ∣ m ∧ 1 < m/(i+1)
  have : DecidablePred good := fun i => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  have hgood : (∑ i ∈ Icc 1 (n-1), padicValRat p (factor n m i)) =
      ∑ i ∈ (Icc 1 (n-1)).filter good, padicValRat p (c (m/(i+1))) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i hi
    unfold factor
    by_cases hl : m / (i+1) < n
    · by_cases hd : (i+1) ∣ m
      · by_cases hD : 1 < m/(i+1)
        · simp [hl,hd,hD]
        · have hpos := Nat.div_pos (Nat.le_of_dvd hm hd) (show 0 < i+1 by omega)
          have h1 : m/(i+1) = 1 := by omega
          simp only [hd,if_true,h1]
          rw [c_eq]
          norm_num
      · simp [hl,hd,padicValRat.one]
    · simp [hl,padicValRat.one]
  rw [hgood]
  unfold dv
  refine sum_bij (fun i _ => m/(i+1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    obtain ⟨hI,_,hd,hD⟩ := mem_filter.mp hi
    have hi0 := (mem_Icc.mp hI).1
    have hE := Nat.mul_div_cancel' hd
    apply proper_iff.mpr
    refine ⟨⟨i+1, ((Nat.mul_comm _ _).trans hE).symm⟩,hD,?_⟩
    all_goals first
      | nlinarith [Nat.mul_le_mul_right (m/(i+1)) (show 2 ≤ i+1 by omega)]
  · intro i hi j hj he
    have h := (mem_filter.mp hi).2
    have h' := (mem_filter.mp hj).2
    have h1 := Nat.mul_div_cancel' h.2.1
    have h2 := Nat.mul_div_cancel' h'.2.1
    rw [he] at h1
    have hq := h'.2.2
    have heq : i+1 = j+1 := Nat.eq_of_mul_eq_mul_right (by omega) (h1.trans h2.symm)
    omega
  · intro d hd
    obtain ⟨hdvd,hd₁,hdm⟩ := proper_iff.mp hd
    obtain ⟨q,hq⟩ := hdvd
    have q₂ : 2 ≤ q := by
      by_contra! ht
      interval_cases q <;> simp_all
    have hpq : q ∣ m := ⟨d,by rw [hq, Nat.mul_comm]⟩
    have he : m/q = d := by rw [hq, Nat.mul_comm d, Nat.mul_div_cancel_left _ (by omega)]
    have hdle : d < n := by
      nlinarith [Nat.mul_le_mul_left d q₂]
    have hqle : q ≤ n := by
      nlinarith [Nat.mul_le_mul_right q (show 2 ≤ d by omega)]
    refine ⟨q-1,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,?_⟩
    · change m/(q-1+1) < n ∧ (q-1+1) ∣ m ∧ 1 < m/(q-1+1)
      rw [show q-1+1 = q by omega, he]
      exact ⟨hdle,hpq,hd₁⟩
    · rwa [show q-1+1 = q by omega]

private theorem val_c_dv (p n : ℕ) [Fact p.Prime] (hn : 2 ≤ n) :
    padicValRat p (c n) = (padicValNat p n : ℤ) - dv p (n+1) - dv p (n-1) := by
  rw [val_c p n (by omega), reindex p n _ hn (by omega) (by omega),
      reindex p n _ hn (by omega) (by omega)]

private theorem multiplier (p m d q : ℕ) [Fact p.Prime] (hq : 2 ≤ q)
    (hm : m = q*d) (hv : padicValRat p (c d) ≠ 0) :
    ∃ K t : ℕ, q ≤ K ∧ q ∣ K ∧ p ≤ t ∧ p ∣ t ∧
      -((K : ℤ)-q) ≤ (m : ℤ)-K*t ∧ (m : ℤ)-K*t ≤ (K : ℤ)-q := by
  obtain ⟨k,t,hk,ht,hd,hl,hu⟩ := cert p d hv
  have hq' : (0 : ℤ) ≤ q := by positivity
  have L := mul_le_mul_of_nonneg_left (show (1 : ℤ)-k ≤ (d : ℤ)-k*t by omega) hq'
  have U := mul_le_mul_of_nonneg_left (show (d : ℤ)-k*t ≤ (k : ℤ)-1 by omega) hq'
  have he : (m : ℤ) = q*d := by exact_mod_cast hm
  have hkq : q ≤ q*k := by
    simpa using Nat.mul_le_mul_left q (show 1 ≤ k by omega)
  refine ⟨q*k,t,hkq,dvd_mul_right _ _,ht,hd,?_,?_⟩
  · push_cast
    nlinarith only [L, he]
  · push_cast
    nlinarith only [U, he]

private theorem small_dvd (p : ℕ) (x : ℤ) (hp : 2 ≤ p) (h : (p : ℤ) ∣ x)
    (hl : -(p : ℤ) ≤ x) (hu : x ≤ p) : x = 0 ∨ x = p ∨ x = -(p : ℤ) := by
  obtain ⟨z,rfl⟩ := h
  have hzL : -1 ≤ z := by
    by_contra! hbad
    have H := mul_le_mul_of_nonneg_left (show z ≤ -2 by omega) (show (0 : ℤ) ≤ p by positivity)
    omega
  have hzU : z ≤ 1 := by
    by_contra! hbad
    have H := mul_le_mul_of_nonneg_left (show 2 ≤ z by omega) (show (0 : ℤ) ≤ p by positivity)
    omega
  interval_cases z <;> simp

private theorem geometry (p b m d q : ℕ) [Fact p.Prime] (hpodd : p % 2 = 1)
    (hb : p ∣ b) (hbnd : m ≤ p^2) (hq : 2 ≤ q)
    (hm : m = q*d) (Δ : ℤ) (hΔ : (m : ℤ) = (b : ℤ)+Δ)
    (hΔl : -2 ≤ Δ) (hΔu : Δ ≤ 2) (hv : padicValRat p (c d) ≠ 0) :
    (q : ℤ) ∣ Δ ∧ (Δ = 0 → p ∣ d) := by
  obtain ⟨K,t,hqK,hqdiv,ht,htdvd,L,U⟩ := multiplier p m d q hq hm hv
  have hp : Nat.Prime p := Fact.out
  have hp₂ := hp.two_le
  have Kcap : K ≤ p := by
    by_contra! hbig
    have hA : (p : ℤ)+1 ≤ K := by omega
    have hB : (p : ℤ)-1 ≤ (t : ℤ)-1 := by omega
    have hC := mul_le_mul hA hB (show (0 : ℤ) ≤ (p : ℤ)-1 by omega)
       (show (0 : ℤ) ≤ K by positivity)
    have hD : (m : ℤ) ≤ (p : ℤ)^2 := by exact_mod_cast hbnd
    nlinarith only [hC, L, hD, show (2 : ℤ) ≤ q by omega]
  have hqmul : (q : ℤ) ∣ (K : ℤ)*t :=
    dvd_mul_of_dvd_left (by exact_mod_cast hqdiv) _
  have hpmul : (p : ℤ) ∣ (K : ℤ)*t :=
    dvd_mul_of_dvd_right (by exact_mod_cast htdvd) _
  have HD : (p : ℤ) ∣ (K : ℤ)*t - b := dvd_sub hpmul (by exact_mod_cast hb)
  have HL : -(p : ℤ) ≤ (K : ℤ)*t-b := by omega
  have HU : (K : ℤ)*t-b ≤ p := by omega
  have hme : (m : ℤ) = (q : ℤ)*d := by exact_mod_cast hm
  have heq : (K : ℤ)*t-b = 0 := by
    rcases small_dvd p _ hp₂ HD HL HU with he | he | he
    · exact he
    all_goals
      have hq2 : q = 2 := by omega
      have hdelta : Δ = -2 ∨ Δ = 2 := by omega
      rw [hq2] at hqmul hme
      obtain ⟨z,hz⟩ := hqmul
      push_cast at hz hme
      omega
  have hbEq : (K : ℤ)*t = b := by omega
  have hdvdD : (q : ℤ) ∣ Δ := by
    have h := dvd_sub (show (q : ℤ) ∣ (m : ℤ) from ⟨d,hme⟩) (hbEq ▸ hqmul)
    rwa [show (m : ℤ)-b = Δ by omega] at h
  refine ⟨hdvdD,fun h0 => ?_⟩
  obtain ⟨k,hk⟩ := hqdiv
  have hE : m = K*t := by exact_mod_cast (show (m : ℤ) = (K : ℤ)*t by omega)
  rw [hk, Nat.mul_assoc, hm] at hE
  have hdEq := Nat.eq_of_mul_eq_mul_left (by omega) hE
  rw [hdEq]
  exact dvd_mul_of_dvd_right htdvd _

private theorem quotient {d m : ℕ} (h : d ∈ proper m) :
    ∃ q : ℕ, 2 ≤ q ∧ m = q*d := by
  obtain ⟨⟨q,hq⟩,hd,ht⟩ := proper_iff.mp h
  have hQ : 2 ≤ q := by
    by_contra! H
    interval_cases q <;> simp_all
  exact ⟨q,hQ,hq.trans (Nat.mul_comm _ _)⟩

private theorem val_on_multiple (p d : ℕ) [Fact p.Prime] (hpodd : p % 2 = 1)
    (hd : p ∣ d) (hd₂ : 2 ≤ d) (hdp : d < p^2) : padicValRat p (c d) = 1 := by
  have A (m : ℕ) (hbnd : m ≤ p^2) (Δ : ℤ) (hΔ : (m : ℤ) = (d : ℤ)+Δ)
      (hΔ' : Δ = 1 ∨ Δ = -1) : dv p m = 0 := by
    unfold dv
    apply sum_eq_zero
    intro j hj
    by_contra hv
    obtain ⟨q,hq,hm⟩ := quotient hj
    have h := (geometry p d m j q hpodd hd hbnd hq hm Δ hΔ (by omega) (by omega) hv).1
    rcases small_dvd q Δ hq h (by omega) (by omega) with H | H | H <;> omega
  have hpv : padicValNat p d = 1 := by
    have h1 := one_le_padicValNat_of_dvd (show d ≠ 0 by omega) hd
    by_contra! hn
    have h2 : p^2 ∣ d := (padicValNat_dvd_iff_le (show d ≠ 0 by omega)).2 (by omega)
    exact (not_le_of_gt hdp) (Nat.le_of_dvd (by omega) h2)
  rw [val_c_dv p d hd₂, hpv, A (d+1) (by omega) 1 (by omega) (Or.inl rfl),
      A (d-1) (by omega) (-1) (by omega) (Or.inr rfl)]
  norm_num

private def dp (p m : ℕ) : Finset ℕ :=
  (proper m).filter fun d => p ∣ d

private theorem dv_multiple (p m : ℕ) [Fact p.Prime] (hpodd : p % 2 = 1)
    (hpm : p ∣ m) (hmax : m ≤ p^2) : dv p m = ((dp p m).card : ℤ) := by
  unfold dv dp
  -- The count is a sum of ones over the selected proper divisors.
  classical
  calc
    _ = ∑ d ∈ proper m, if p ∣ d then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro d hd
      obtain ⟨q,hq,hm⟩ := quotient hd
      have ⟨_,hd1,hdm⟩ := proper_iff.mp hd
      by_cases H : p ∣ d
      · rw [if_pos H, val_on_multiple p d hpodd H (by omega) (by omega)]
      · rw [if_neg H]
        by_contra hv
        exact H ((geometry p m m d q hpodd hpm hmax hq hm 0 (by omega)
          (by omega) (by omega) hv).2 rfl)
    _ = ((Finset.filter (fun d => p ∣ d) (proper m)).card : ℤ) := by
      rw [← sum_filter]
      simp

private theorem dv_shift (p b m : ℕ) [Fact p.Prime] (hpodd : p % 2 = 1)
    (hb : p ∣ b) (hbnd : m ≤ p^2) (Δ : ℤ)
    (hΔ : (m : ℤ) = (b : ℤ)+Δ) (hΔ' : Δ = -2 ∨ Δ = 2) :
    dv p m = if m % 2 = 0 then padicValRat p (c (m/2)) else 0 := by
  by_cases hm : 4 ≤ m
  swap
  · interval_cases m
    · rw [dv, show proper 0 = ∅ by decide]
      norm_num [show c 0 = 0 by rw [c_eq]; norm_num]
    · rw [dv, show proper 1 = ∅ by decide]
      norm_num
    · rw [dv, show proper 2 = ∅ by decide]
      norm_num [show c 1 = 1 by rw [c_eq]; norm_num]
    · rw [dv, show proper 3 = ∅ by decide]
      norm_num
  have key (d : ℕ) (hd : d ∈ proper m) (hv : padicValRat p (c d) ≠ 0) :
      m % 2 = 0 ∧ d = m/2 := by
    obtain ⟨q,hq,hQ⟩ := quotient hd
    have H := (geometry p b m d q hpodd hb hbnd hq hQ Δ hΔ
      (by omega) (by omega) hv).1
    have he : q = 2 := by
      rcases small_dvd q Δ hq H (by omega) (by omega) with H' | H' | H' <;> omega
    rw [he] at hQ
    omega
  unfold dv
  split_ifs with h
  · apply sum_eq_single (m/2)
    · intro x hx hne
      by_contra hv
      exact hne (key x hx hv).2
    · intro hnot
      exfalso
      apply hnot
      apply proper_iff.mpr
      exact ⟨⟨2,by omega⟩,by omega,by omega⟩
  · exact sum_eq_zero fun d hd => by
      by_contra hv
      exact h (key d hd hv).1

private theorem halve_dvd (p b : ℕ) (hp : p.Prime) (h3 : 3 ≤ p)
    (hb : p ∣ b) (he : b % 2 = 0) : p ∣ b/2 := by
  have H : b = 2*(b/2) := by omega
  rw [H] at hb
  rcases hp.dvd_mul.mp hb with hd | hd
  · exact False.elim (by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega)
  · exact hd

private theorem count_drop (p b : ℕ) (hp : 2 ≤ p) (hb : 0 < b)
    (he : b % 2 = 0) (hd : p ∣ b/2) :
    (dp p (b/2)).card < (dp p b).card := by
  have hdiv : b/2 ∣ b := ⟨2,by omega⟩
  have h2 : 1 < b/2 := by
    have H := Nat.le_of_dvd (show 0 < b/2 by omega) hd
    omega
  have hself : b/2 ∈ dp p b := mem_filter.mpr
    ⟨proper_iff.mpr ⟨hdiv,h2,by omega⟩,hd⟩
  have hnot : b/2 ∉ dp p (b/2) := fun H => (Nat.lt_irrefl _) (proper_iff.mp (mem_filter.mp H).1).2.2
  have sub : insert (b/2) (dp p (b/2)) ⊆ dp p b := by
    intro d hd'
    rcases mem_insert.mp hd' with rfl | hy
    · exact hself
    obtain ⟨ht,hpd⟩ := mem_filter.mp hy
    obtain ⟨hD,hL,hU⟩ := proper_iff.mp ht
    exact mem_filter.mpr ⟨proper_iff.mpr ⟨hD.trans hdiv,hL,by omega⟩,hpd⟩
  have hC := card_le_card sub
  rw [card_insert_of_notMem hnot] at hC
  omega

private def other (up : Bool) (b : ℕ) : ℕ :=
  if up then b+2 else b-2

private def middle (up : Bool) (b : ℕ) : ℕ :=
  if up then b+1 else b-1

private def bal (p : ℕ) (up : Bool) (b : ℕ) : ℤ :=
  dv p b + dv p (other up b)

private theorem neighbor_val (p x b : ℕ) [Fact p.Prime] (hb : p ∣ b)
    (h : x = b + 1 ∨ x+1 = b) : padicValNat p x = 0 := by
  have hp : Nat.Prime p := Fact.out
  have hp₂ := hp.two_le
  apply padicValNat.eq_zero_of_not_dvd
  intro hx
  have hb' : (p : ℤ) ∣ (b : ℤ) := by exact_mod_cast hb
  have hx' : (p : ℤ) ∣ (x : ℤ) := by exact_mod_cast hx
  rcases h with h | h
  · have H := small_dvd p ((x : ℤ)-b) hp₂ (dvd_sub hx' hb') (by omega) (by omega)
    omega
  · have H := small_dvd p ((x : ℤ)-b) hp₂ (dvd_sub hx' hb') (by omega) (by omega)
    omega

private theorem balance (p b : ℕ) [Fact p.Prime] (hpodd : p % 2 = 1)
    (up : Bool) (hb0 : 0 < b) (hb : p ∣ b)
    (hbmax : b ≤ p^2) (homax : other up b ≤ p^2) :
    0 ≤ bal p up b ∧ bal p up b ≤ dv p b ∧ (¬ b.Prime → 0 < bal p up b) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    have hp : Nat.Prime p := Fact.out
    have hp₃ : 3 ≤ p := by have := hp.two_le; omega
    have hpb := Nat.le_of_dvd hb0 hb
    have hv := dv_multiple p b hpodd hb hbmax
    have hnonneg : 0 ≤ dv p b := by rw [hv]; positivity
    have hoth : dv p (other up b) =
        if b % 2 = 0 then padicValRat p (c ((other up b)/2)) else 0 := by
      cases up
      · unfold other at homax ⊢
        simp only [Bool.false_eq_true, if_false] at homax ⊢
        rw [dv_shift p b (b-2) hpodd hb homax (-2) (by omega) (Or.inl rfl)]
        rw [show (b-2)%2 = b%2 by omega]
      · unfold other at homax ⊢
        simp only [if_true] at homax ⊢
        rw [dv_shift p b (b+2) hpodd hb homax 2 (by omega) (Or.inr rfl)]
        rw [show (b+2)%2 = b%2 by omega]
    by_cases he : b % 2 = 0
    · let a := b/2
      have ha0 : 0 < a := by dsimp [a]; omega
      have halt : a < b := by dsimp [a]; omega
      have hpa : p ∣ a := halve_dvd p b hp hp₃ hb he
      have hPA := Nat.le_of_dvd ha0 hpa
      have hab : a ≤ p^2 := by omega
      have hoa : other up a ≤ p^2 := by
        cases up <;> simp [other] at homax ⊢ <;> omega
      obtain ⟨ih0,ihU,_⟩ := ih a halt ha0 hpa hab hoa
      have drop : dv p a < dv p b := by
        rw [dv_multiple p a hpodd hpa hab,hv]
        exact_mod_cast count_drop p b hp.two_le hb0 he hpa
      have hval : padicValRat p (c (other up b/2)) = -bal p up a := by
        have H : other up b/2 = middle up a := by
          dsimp [a]; cases up <;> simp [other,middle] <;> omega
        rw [H,val_c_dv p _ (by cases up <;> simp [middle] <;> omega)]
        have hz : padicValNat p (middle up a) = 0 := by
          apply neighbor_val p _ a hpa
          cases up <;> simp [middle] <;> omega
        rw [hz]
        cases up
        · simp only [middle,other,bal,Bool.false_eq_true,if_false]
          rw [show a-1+1 = a by omega, show a-1-1 = a-2 by omega]
          omega
        · simp only [middle,other,bal,if_true]
          rw [show a+1+1 = a+2 by omega, show a+1-1 = a by omega]
          omega
      rw [if_pos he,hval] at hoth
      unfold bal
      rw [hoth]
      exact ⟨by omega,by omega,fun _ => by omega⟩
    · rw [if_neg he] at hoth
      unfold bal
      rw [hoth,add_zero]
      refine ⟨hnonneg,le_rfl,fun hnp => ?_⟩
      have hlt : p < b := lt_of_le_of_ne hpb (fun h => hnp (h ▸ hp))
      have hpMem : p ∈ dp p b := mem_filter.mpr
        ⟨proper_iff.mpr ⟨hb,by omega,hlt⟩,dvd_rfl⟩
      rw [hv]
      exact_mod_cast card_pos.mpr ⟨p,hpMem⟩

theorem main : OMA.R_oeis_a277439_R1.H1 := by
  intro n m p hn hm hnp hp hd hlarge
  rcases hp.eq_two_or_odd with rfl | hpodd
  · have hn3 : n = 3 := by norm_num at hlarge; omega
    subst n
    have hc1 : c 1 = 1 := by rw [c_eq]; norm_num
    have hc2 : c 2 = 2 := by
      rw [c_eq]
      norm_num [factor, show Icc 1 (2-1 : ℕ) = {1} by decide]
    rw [c_eq]
    norm_num [factor, hc1, hc2, show Icc 1 (3-1 : ℕ) = {1,2} by decide]
  have : Fact p.Prime := ⟨hp⟩
  intro he
  have hz := val_c_dv p n (show 2 ≤ n by omega)
  rw [he,padicValRat.of_nat] at hz
  have hb : dv p (n-1) + dv p (n+1) = 0 := by omega
  rcases hm with rfl | rfl
  · have hpos := (balance p (n-1) hpodd true (by omega) hd (by omega)
        (by simp [other, show n-1+2=n+1 by omega]; exact hlarge)).2.2 hnp
    unfold bal at hpos
    rw [show other true (n-1) = n+1 by simp [other] <;> omega] at hpos
    omega
  · have hpos := (balance p (n+1) hpodd false (by omega) hd hlarge
        (by simp [other, show n+1-2=n-1 by omega]; omega)).2.2 hnp
    unfold bal at hpos
    rw [show other false (n+1) = n-1 by simp [other]] at hpos
    omega

end A277439Proof

theorem OMA.solution : OMA.R_oeis_a277439_R1.H1 := A277439Proof.main
