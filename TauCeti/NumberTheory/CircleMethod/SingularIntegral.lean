/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.CircleMethod.AdditiveCharacter
import TauCeti.Data.Finset.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The singular integral of the three-primes problem

Write `T(β) = ∑_{n=1}^N e(nβ)` for the geometric sum of `TauCeti.expTwoPiI`. Near a fraction `a/q`
of small denominator the exponential sum over primes is approximately `(μ(q) / φ(q)) T(β)`, with
`β = α - a/q`, so the major arcs around the fractions `a/q` with `gcd(a, q) = 1` together
contribute `μ(q) c_q(N) / φ(q)³` times the *singular integral* `∫_{|β| ≤ Q/N} T(β)³ e(-Nβ) dβ`
to the weighted count of representations of `N` as a sum of three primes. This file evaluates
that integral.

* `TauCeti.integral_sum_expTwoPiI_pow_three_mul`: over a full period,
  `∫₀¹ T(β)³ e(-Nβ) dβ = (N - 1)(N - 2) / 2` for `N ≥ 1`, the number of ordered triples of positive
  integers with sum `N` (`Finset.Nat.card_filter_Icc_triple`), by orthogonality
  (`TauCeti.integral_sum_mul_expTwoPiI_pow_three_mul`).
* `TauCeti.integral_norm_sum_expTwoPiI_pow_three_le`,
  `TauCeti.setIntegral_norm_sum_expTwoPiI_pow_three_le`: the tails are small. From
  `|T(β)| ≤ 1 / (2|β|)` on `[-1/2, 1/2]`, `∫_{c ≤ β ≤ 1/2} |T(β)|³ dβ ≤ 1 / (16 c²)` for
  `c > 0`, and `∫_{|β| ≤ 1/2, |β| > Q/N} |T(β)|³ dβ ≤ N² / (8 Q²)` for `Q > 0`.
* `TauCeti.norm_integral_sum_expTwoPiI_pow_three_mul_sub_le`: hence, by periodicity, for `0 < Q`
  and `2Q ≤ N`, `|∫_{|β| ≤ Q/N} T(β)³ e(-Nβ) dβ - (N - 1)(N - 2) / 2| ≤ N² / (8 Q²)`.
* `TauCeti.norm_integral_sum_expTwoPiI_pow_three_mul_sub_sq_div_two_le`: for `1 ≤ Q` and
  `2Q² ≤ N`, the truncated integral is within `N² / Q²` of `N² / 2`. With `Q = (log N)^B` this is
  the main term of the singular integral with an error `O(N² (log N)^(-2B))`.

## References

* H. Davenport, *Multiplicative Number Theory*, 3rd ed., GTM 74, Springer, 2000, Chapter 26.
* R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge Tracts in Mathematics 125,
  1997, Chapter 3.
-/

public section

noncomputable section

open Complex Finset
open scoped Real

namespace TauCeti

/-- **The singular integral over a period**: for `N ≥ 1`,
`∫₀¹ (∑_{n=1}^N e(nβ))³ e(-Nβ) dβ = (N - 1)(N - 2) / 2`, the number of ordered triples of positive
integers with sum `N`. -/
theorem integral_sum_expTwoPiI_pow_three_mul {N : ℕ} (hN : 1 ≤ N) :
    ∫ β in (0 : ℝ)..1, (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β)) =
      ((N : ℂ) - 1) * ((N : ℂ) - 2) / 2 := by
  have h := integral_sum_mul_expTwoPiI_pow_three_mul (Icc 1 N) (fun _ ↦ 1) N
  simp only [one_mul, mul_one, Finset.sum_const, Finset.Nat.card_filter_Icc_triple,
    nsmul_eq_mul] at h
  rw [h, Nat.cast_choose_two]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  push_cast
  ring

/-- The tail of the singular integral: for `c > 0`,
`∫_c^{1/2} |∑_{n=1}^N e(nβ)|³ dβ ≤ 1 / (16 c²)`, uniformly in `N`, from the bound
`|∑_{n=1}^N e(nβ)| ≤ 1 / (2|β|)` for `0 < |β| ≤ 1/2`. -/
theorem integral_norm_sum_expTwoPiI_pow_three_le (N : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ β in c..1 / 2, ‖∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ^ 3 ≤ 1 / (16 * c ^ 2) := by
  have hcont : Continuous fun β : ℝ ↦ ‖∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ^ 3 := by fun_prop
  rcases le_or_gt c (1 / 2) with hc2 | hc2
  · have h0 : (0 : ℝ) ∉ Set.uIcc c (1 / 2) := by
      rw [Set.uIcc_of_le hc2]
      exact fun h ↦ lt_irrefl _ (hc.trans_le h.1)
    calc ∫ β in c..1 / 2, ‖∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ^ 3
        ≤ ∫ β in c..1 / 2, β ^ (-3 : ℤ) / 8 := by
          refine intervalIntegral.integral_mono_on hc2 (hcont.intervalIntegrable _ _)
            ((intervalIntegral.intervalIntegrable_zpow (Or.inr h0)).div_const 8) fun β hβ ↦ ?_
          have hβ0 : 0 < β := hc.trans_le hβ.1
          have hd : distInt β = β := by
            rw [distInt_eq_abs_iff.2 (by rw [abs_of_pos hβ0]; exact hβ.2), abs_of_pos hβ0]
          have h := norm_sum_expTwoPiI_le_one_div N (by rw [hd]; exact hβ0.ne')
          rw [hd] at h
          calc _ ≤ (1 / (2 * β)) ^ 3 := by gcongr
            _ = β ^ (-3 : ℤ) / 8 := by
              rw [zpow_neg]
              field_simp
              norm_num
      _ = (c ^ (-2 : ℤ) - 4) / 16 := by
          rw [intervalIntegral.integral_div, integral_zpow (Or.inr ⟨by norm_num, h0⟩)]
          norm_num
          ring
      _ ≤ 1 / (16 * c ^ 2) := by
          rw [zpow_neg, zpow_two, ← sq]
          field_simp
          linarith [pow_pos hc 2]
  · rw [intervalIntegral.integral_symm]
    exact (neg_nonpos.2 (intervalIntegral.integral_nonneg hc2.le fun _ _ ↦ by positivity)).trans
      (by positivity)

private theorem two_tails_eq (N Q : ℝ) :
    1 / (16 * (Q / N) ^ 2) + 1 / (16 * (Q / N) ^ 2) = N ^ 2 / (8 * Q ^ 2) := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  field_simp
  ring

/-- The tails of the singular integral: for `Q > 0`, the integral of `|∑_{n=1}^N e(nβ)|³` over
the `β ∈ [-1/2, 1/2]` with `|β| > Q/N` is at most `N² / (8 Q²)`. -/
theorem setIntegral_norm_sum_expTwoPiI_pow_three_le (N : ℕ) {Q : ℝ} (hQ : 0 < Q) :
    ∫ β in {β : ℝ | |β| ≤ 1 / 2 ∧ Q / N < |β|}, ‖∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ^ 3 ≤
      N ^ 2 / (8 * Q ^ 2) := by
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  set c := Q / N
  have hc : 0 < c := by positivity
  have hcont : Continuous fun β : ℝ ↦ ‖∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ^ 3 := by fun_prop
  have hset : {β : ℝ | |β| ≤ 1 / 2 ∧ c < |β|} = Set.Ico (-(1 / 2)) (-c) ∪ Set.Ioc c (1 / 2) := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ico, Set.mem_Ioc, abs_le, lt_abs]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3 | h3⟩
      · exact Or.inr ⟨h3, h2⟩
      · exact Or.inl ⟨h1, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨⟨h1, by linarith⟩, Or.inr (by linarith)⟩
      · exact ⟨⟨by linarith, h2⟩, Or.inl h1⟩
  have hdisj : Disjoint (Set.Ico (-(1 / 2)) (-c)) (Set.Ioc c (1 / 2)) :=
    Set.disjoint_left.2 fun x h1 h2 ↦ by linarith [h1.2, h2.1]
  rw [hset, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc
    (hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self)
    (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)]
  rcases le_or_gt c (1 / 2) with hc2 | hc2
  · rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), ← intervalIntegral.integral_of_le hc2,
      ← intervalIntegral.integral_comp_neg, ← two_tails_eq]
    simp_rw [norm_sum_expTwoPiI_mul_neg]
    have := integral_norm_sum_expTwoPiI_pow_three_le N hc
    linarith
  · rw [Set.Ico_eq_empty (by linarith), Set.Ioc_eq_empty (by linarith)]
    simp only [MeasureTheory.Measure.restrict_empty, MeasureTheory.integral_zero_measure,
      add_zero]
    positivity

/-- **The truncated singular integral**: for `0 < Q` with `2Q ≤ N`,
`|∫_{-Q/N}^{Q/N} (∑_{n=1}^N e(nβ))³ e(-Nβ) dβ - (N - 1)(N - 2) / 2| ≤ N² / (8 Q²)`. -/
theorem norm_integral_sum_expTwoPiI_pow_three_mul_sub_le {N : ℕ} {Q : ℝ} (hQ : 0 < Q)
    (hQN : 2 * Q ≤ N) :
    ‖(∫ β in -(Q / N)..Q / N,
        (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))) -
      ((N : ℂ) - 1) * ((N : ℂ) - 2) / 2‖ ≤ N ^ 2 / (8 * Q ^ 2) := by
  have hN : (0 : ℝ) < N := by linarith
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by rintro rfl; simp at hN)
  set c := Q / N with hc_def
  have hc : 0 < c := by positivity
  have hc2 : c ≤ 1 / 2 := by
    rw [hc_def, div_le_iff₀ hN]
    linarith
  set g := fun β : ℝ ↦ (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))
    with hg_def
  have hg : Continuous g := by fun_prop
  have hper : Function.Periodic g 1 := fun β ↦ by
    simp only [hg_def, mul_add, mul_one, neg_add, ← Int.cast_natCast (R := ℝ),
      ← Int.cast_neg, expTwoPiI_add_intCast]
  have hfull : ∫ β in -(1 / 2)..1 / 2, g β = ((N : ℂ) - 1) * ((N : ℂ) - 2) / 2 := by
    rw [← integral_sum_expTwoPiI_pow_three_mul hN1]
    have := hper.intervalIntegral_add_eq (-(1 / 2)) 0
    norm_num at this
    exact this
  have hii (a b : ℝ) : IntervalIntegrable g MeasureTheory.volume a b := hg.intervalIntegrable a b
  have hnorm (β : ℝ) : ‖g β‖ = ‖∑ n ∈ Icc 1 N, expTwoPiI (n * β)‖ ^ 3 := by
    simp [hg_def, norm_expTwoPiI]
  have hright : ‖∫ β in c..1 / 2, g β‖ ≤ 1 / (16 * c ^ 2) := by
    refine (intervalIntegral.norm_integral_le_integral_norm hc2).trans ?_
    simp_rw [hnorm]
    exact integral_norm_sum_expTwoPiI_pow_three_le N hc
  have hleft : ‖∫ β in -(1 / 2)..-c, g β‖ ≤ 1 / (16 * c ^ 2) := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    rw [← intervalIntegral.integral_comp_neg]
    simp_rw [hnorm, norm_sum_expTwoPiI_mul_neg]
    exact integral_norm_sum_expTwoPiI_pow_three_le N hc
  have hsplit : ∫ β in -(1 / 2)..1 / 2, g β =
      (∫ β in -(1 / 2)..-c, g β) + (∫ β in -c..c, g β) + ∫ β in c..1 / 2, g β := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  rw [← hfull, hsplit]
  calc _ = ‖-(∫ β in -(1 / 2)..-c, g β) + -∫ β in c..1 / 2, g β‖ := by
        congr 1
        ring
    _ ≤ ‖∫ β in -(1 / 2)..-c, g β‖ + ‖∫ β in c..1 / 2, g β‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, norm_neg]
    _ ≤ _ := by linarith [two_tails_eq N Q]

/-- **The truncated singular integral with main term `N² / 2`**: for `1 ≤ Q` with `2Q² ≤ N`,
`|∫_{-Q/N}^{Q/N} (∑_{n=1}^N e(nβ))³ e(-Nβ) dβ - N² / 2| ≤ N² / Q²`. -/
theorem norm_integral_sum_expTwoPiI_pow_three_mul_sub_sq_div_two_le {N : ℕ} {Q : ℝ}
    (hQ : 1 ≤ Q) (hN : 2 * Q ^ 2 ≤ N) :
    ‖(∫ β in -(Q / N)..Q / N,
        (∑ n ∈ Icc 1 N, expTwoPiI (n * β)) ^ 3 * expTwoPiI (-(N * β))) - (N : ℂ) ^ 2 / 2‖ ≤
      N ^ 2 / Q ^ 2 := by
  have hQ1 : Q ≤ Q ^ 2 := le_self_pow₀ hQ two_ne_zero
  -- `(N - 1)(N - 2) / 2 - N² / 2 = -(3N - 2) / 2`, and `2 Q² ≤ N`.
  have hcount : ‖((N : ℂ) - 1) * ((N : ℂ) - 2) / 2 - (N : ℂ) ^ 2 / 2‖ ≤
      3 * N ^ 2 / (4 * Q ^ 2) := by
    rw [show ((N : ℂ) - 1) * ((N : ℂ) - 2) / 2 - (N : ℂ) ^ 2 / 2 = ((-(3 * N - 2) / 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h : 3 * (N : ℝ) / 2 ≤ 3 * N ^ 2 / (4 * Q ^ 2) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      nlinarith
    constructor <;> linarith
  calc _ ≤ (N : ℝ) ^ 2 / (8 * Q ^ 2) + 3 * N ^ 2 / (4 * Q ^ 2) :=
        (norm_sub_le_norm_sub_add_norm_sub _ (((N : ℂ) - 1) * ((N : ℂ) - 2) / 2) _).trans
          (add_le_add (norm_integral_sum_expTwoPiI_pow_three_mul_sub_le (by linarith)
            (by linarith)) hcount)
    _ = 7 / 8 * ((N : ℝ) ^ 2 / Q ^ 2) := by
        field_simp
        ring
    _ ≤ (N : ℝ) ^ 2 / Q ^ 2 := mul_le_of_le_one_left (by positivity) (by norm_num)

/-! ### Checks -/

/-- At `N = 5` the singular integral counts the `6` ordered triples of positive integers with
sum `5`. A geometric sum started at `n = 0` would count the `21` triples of nonnegative integers. -/
example : ∫ β in (0 : ℝ)..1,
    (∑ n ∈ Icc 1 5, expTwoPiI ((n : ℕ) * β)) ^ 3 * expTwoPiI (-((5 : ℕ) * β)) = 6 := by
  rw [integral_sum_expTwoPiI_pow_three_mul (by norm_num)]
  norm_num

end TauCeti
