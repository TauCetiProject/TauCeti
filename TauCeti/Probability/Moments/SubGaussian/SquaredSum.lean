/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Moments.SubGaussian.ExponentialMoments
public import TauCeti.Probability.Moments.SubExponential
import TauCeti.Probability.Distributions.ChiSquared.Tail
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.SquaredSum

/-!
# Concentration of sums of squared sub-Gaussian variables

Independent sub-Gaussian variables with common variance proxy `c` have a centered sum of
squares with a Bernstein tail at scales `c * sqrt (card ι)` and `c`. This is also the
fixed-direction estimate for the Gram matrix of independent sub-Gaussian rows.

The sum `S = ∑ i, X i ^ 2` also has an upper Chernoff bound with the rate function of `c` times
a chi-squared variable with `k = card ι` degrees of freedom:
`P(S ≥ β k c) ≤ exp (-k (β - 1 - log β) / 2)` for `c ≠ 0` and `β ≥ 1`: the Chernoff bound of
`c χ²ₖ`, with the exponential moment `E exp (s X ^ 2) ≤ (1 - 2cs) ^ (-1/2)` of a `c`-sub-Gaussian
variable in place of the exact moment generating function of `c χ²₁`.

The lower tail needs no sub-Gaussian hypothesis. It is in
`TauCeti.Probability.Moments.SquaredSum`, with the exponent `g(ε) = ε ^ 2 / 2 - ε ^ 3 / 3`.

## Main statements

* `ProbabilityTheory.iIndepFun.measureReal_abs_sum_sq_sub_integral_gt_le`: the Bernstein tail.
* `ProbabilityTheory.iIndepFun.measureReal_mul_card_le_sum_sq_le`: the upper Chernoff bound with
  the chi-squared rate function, for `c`-sub-Gaussian `X i` with `c ≠ 0`:
  `P(S ≥ β k c) ≤ exp (-k (β - 1 - log β) / 2)`.
* `ProbabilityTheory.iIndepFun.measureReal_one_add_mul_card_le_sum_sq_le`: for `c ≠ 0` and
  `ε ≥ 0`, `P(S ≥ (1 + ε) k c) ≤ exp (-k g(ε) / 2)`.
* `ProbabilityTheory.iIndepFun.measureReal_lt_abs_inv_card_mul_sum_sq_sub_one_le`: the two-sided
  Johnson-Lindenstrauss bound
  `P(|S / k - 1| > ε) ≤ 2 exp (-k g(ε) / 2)` for `1`-sub-Gaussian `X i` with
  `E X i ^ 2 = 1`, which implies `E X i ^ 4 ≤ 3`.

## References

* R. Vershynin, *High-Dimensional Probability* (2018), §§2.8 and 4.6.
* Dimitris Achlioptas, *Database-friendly random projections* (2001).
-/

public section

open MeasureTheory Real
open scoped NNReal

namespace ProbabilityTheory.iIndepFun

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  {P : Measure Ω} {X : ι → Ω → ℝ} {c : ℝ≥0}

/-- A centered sum of independent squared sub-Gaussian variables has a quadratic MGF bound
on the interval `c * |θ| ≤ 1 / 8`. -/
theorem mgf_sum_sq_sub_integral_le (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) c P) {θ : ℝ}
    (hθ : (c : ℝ) * |θ| ≤ 1 / 8) :
    Integrable (fun ω ↦ exp (θ * ∑ i, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P))) P ∧
      mgf (fun ω ↦ ∑ i, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P)) P θ ≤
        exp (384 * (c : ℝ) ^ 2 * Fintype.card ι * θ ^ 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y : ι → Ω → ℝ := fun i ω ↦ X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P
  have hY : iIndepFun Y P := hindep.comp
    (fun i x ↦ x ^ 2 - ∫ ω', X i ω' ^ 2 ∂P) (fun _ ↦ by fun_prop)
  have hYm (i : ι) : AEMeasurable (Y i) P :=
    ((hX i).aemeasurable.pow_const 2).sub_const _
  refine ⟨?_, ?_⟩
  · exact hY.integrable_exp_mul_fun_sum
      (s := Finset.univ) (fun i _ ↦ ((hX i).mgf_sq_sub_integral_le hθ).1)
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_left_comm, mul_assoc] using hY.mgf_sum_le_exp_sum
      (s := Finset.univ) (fun i _ ↦ hYm i) (fun i _ ↦ ((hX i).mgf_sq_sub_integral_le hθ).2)

/-- Bernstein concentration for a centered sum of independent squared sub-Gaussian
variables. Zero proxies and empty sums are allowed, with total real division. -/
theorem measureReal_abs_sum_sq_sub_integral_gt_le (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) c P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t < |∑ i, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P)|} ≤
      2 * exp (-(1 / 1536) *
        min (t ^ 2 / ((c : ℝ) ^ 2 * Fintype.card ι)) (t / c)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hconstant : min (1 / (4 * (384 : ℝ))) (1 / (2 * (8 : ℝ))) = 1 / 1536 := by
    norm_num
  simpa only [hconstant] using
    (TauCeti.measureReal_abs_gt_le_two_mul_exp_min_of_mgf_le
      (Y := fun ω ↦ ∑ i, (X i ω ^ 2 - ∫ ω', X i ω' ^ 2 ∂P))
      (C₁ := 384) (C₂ := 8) (F := (c : ℝ) ^ 2 * Fintype.card ι) (op := (c : ℝ))
      (by norm_num) (by norm_num) (by positivity) c.coe_nonneg
      (by
        intro θ hθ
        obtain ⟨hi, hb⟩ := hindep.mgf_sum_sq_sub_integral_le hX (θ := θ) (by linarith)
        exact ⟨hi, hb.trans_eq (by congr 1; ring)⟩) ht)


/-- For independent `c`-sub-Gaussian `X i`, `t ≥ 0` and `2tc < 1`, the sum `∑ i, X i ^ 2` has an
integrable exponential moment of order `t`, and its moment generating function at `t` is at most
`(1 - 2tc) ^ (-(k / 2))`, where `k` is the number of variables. -/
theorem mgf_sum_sq_le_rpow (hindep : iIndepFun X P) (hX : ∀ i, HasSubgaussianMGF (X i) c P)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : 2 * t * c < 1) :
    t ∈ integrableExpSet (fun ω ↦ ∑ i, X i ω ^ 2) P ∧
      mgf (fun ω ↦ ∑ i, X i ω ^ 2) P t ≤ (1 - 2 * t * c) ^ (-((Fintype.card ι : ℝ) / 2)) := by
  have hsq : iIndepFun (fun i ω ↦ X i ω ^ 2) P := hindep.comp (fun _ x ↦ x ^ 2) fun _ ↦ by fun_prop
  have hct : 2 * (c : ℝ) * t = 2 * t * c := by ring
  have hq : 0 < 1 - 2 * t * c := by linarith
  refine ⟨hsq.integrable_exp_mul_fun_sum (s := Finset.univ)
    fun i _ ↦ (hX i).integrable_exp_mul_sq (by linarith), ?_⟩
  -- Each factor of the moment generating function is at most `(1 - 2tc) ^ (-1/2)`.
  have hfactor (i : ι) :
      mgf (fun ω ↦ X i ω ^ 2) P t ≤ exp (log (1 - 2 * t * c) * (-1 / 2)) := by
    rw [← rpow_def_of_pos hq, ← hct]
    exact (hX i).integral_exp_mul_sq_le ht0 (by linarith)
  refine (hsq.mgf_sum_le_exp_sum (s := Finset.univ)
    (fun i _ ↦ (hX i).aemeasurable.pow_const 2) fun i _ ↦ hfactor i).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rpow_def_of_pos hq]
  congr 1
  ring

/-- **Chernoff bound with the chi-squared rate function for sums of squares of sub-Gaussian
variables.** If the `X i` are
independent and `c`-sub-Gaussian with `c ≠ 0`, then for `β ≥ 1`,
`P(∑ i, X i ^ 2 ≥ β k c) ≤ exp (-k (β - 1 - log β) / 2)`, where `k` is the number of
variables. -/
theorem measureReal_mul_card_le_sum_sq_le (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) c P) (hc : c ≠ 0) {β : ℝ} (hβ : 1 ≤ β) :
    P.real {ω | β * Fintype.card ι * c ≤ ∑ i, X i ω ^ 2} ≤
      exp (-(Fintype.card ι * (β - 1 - log β) / 2)) :=
  TauCeti.Probability.measureReal_ge_le_exp_of_mgf_le (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))
    (fun _ ht0 ht ↦ (hindep.mgf_sum_sq_le_rpow hX ht0 ht).1)
    (fun _ ht0 ht ↦ (hindep.mgf_sum_sq_le_rpow hX ht0 ht).2) hβ

/-- **Upper tail with the Johnson-Lindenstrauss exponent.** If the `X i` are independent and
`c`-sub-Gaussian with `c ≠ 0`, then for `ε ≥ 0`,
`P(∑ i, X i ^ 2 ≥ (1 + ε) k c) ≤ exp (-k (ε² / 2 - ε³ / 3) / 2)`, where `k` is the number of
variables. -/
theorem measureReal_one_add_mul_card_le_sum_sq_le (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) c P) (hc : c ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | (1 + ε) * Fintype.card ι * c ≤ ∑ i, X i ω ^ 2} ≤
      exp (-Fintype.card ι * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) :=
  TauCeti.Probability.measureReal_one_add_mul_ge_le_exp_of_mgf_le (Nat.cast_nonneg _)
    (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc))
    (fun _ ht0 ht ↦ (hindep.mgf_sum_sq_le_rpow hX ht0 ht).1)
    (fun _ ht0 ht ↦ (hindep.mgf_sum_sq_le_rpow hX ht0 ht).2) hε

/-- **Two-sided Johnson-Lindenstrauss bound for sums of squares of sub-Gaussian variables.** If
the `X i`
are independent and `1`-sub-Gaussian with `E X i ^ 2 = 1`, then for `ε ≥ 0`,
`P(|k⁻¹ ∑ i, X i ^ 2 - 1| > ε) ≤ 2 exp (-k (ε ^ 2 / 2 - ε ^ 3 / 3) / 2)`, where `k` is the number
of variables. -/
theorem measureReal_lt_abs_inv_card_mul_sum_sq_sub_one_le (hindep : iIndepFun X P)
    (hX : ∀ i, HasSubgaussianMGF (X i) 1 P) (h2 : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1) {ε : ℝ}
    (hε : 0 ≤ ε) :
    P.real {ω | ε < |(Fintype.card ι : ℝ)⁻¹ * ∑ i, X i ω ^ 2 - 1|} ≤
      2 * exp (-Fintype.card ι * (ε ^ 2 / 2 - ε ^ 3 / 3) / 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hk | hk
  · -- For `k = 0` the bound is `2`.
    rw [hk, Nat.cast_zero, neg_zero, zero_mul, zero_div, exp_zero, mul_one]
    exact measureReal_le_one.trans one_le_two
  have hk0 : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hk
  -- The event lies in the union of the upper and the lower tail.
  have hsub : {ω | ε < |(Fintype.card ι : ℝ)⁻¹ * ∑ i, X i ω ^ 2 - 1|} ⊆
      {ω | (1 + ε) * Fintype.card ι ≤ ∑ i, X i ω ^ 2} ∪
        {ω | ∑ i, X i ω ^ 2 < (1 - ε) * Fintype.card ι} := by
    intro ω hω
    have hkT : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ)⁻¹ * ∑ i, X i ω ^ 2) =
        ∑ i, X i ω ^ 2 := by field_simp
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    rcases lt_abs.1 hω with h | h
    · exact Or.inl (by nlinarith [mul_lt_mul_of_pos_left h hk0])
    · exact Or.inr (by nlinarith [mul_lt_mul_of_pos_left h hk0])
  calc _ ≤ _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := add_le_add
        ((measureReal_mono fun ω hω ↦ by simpa using hω).trans
          (hindep.measureReal_one_add_mul_card_le_sum_sq_le hX one_ne_zero hε))
        (hindep.measureReal_sum_sq_lt_one_sub_mul_card_le (fun i ↦ (hX i).memLp 4)
          (fun i ↦ (h2 i).ge)
          (fun i ↦ ((hX i).integral_pow_four_le_three_mul_sq (h2 i).ge).trans_eq (by norm_num)) hε)
    _ = _ := (two_mul _).symm

end ProbabilityTheory.iIndepFun
