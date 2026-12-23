/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import TauCeti.MeasureTheory.Measure.AtomMixture
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import TauCeti.Data.Nat.Factorial.DoubleFactorial
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The sparse sign distribution

The sparse sign law `TauCeti.Probability.sparseSignMeasure` is the probability measure on `ℝ`
with mass `1 / 6` at `√3`, mass `2 / 3` at `0` and mass `1 / 6` at `-√3`. It is the entry law of
the sparse random projections of Achlioptas: it is symmetric, its mean is `0`, its variance is
`1` and its fourth moment is `3`, the values of the standard Gaussian law.

## Main definitions

* `TauCeti.Probability.sparseSignMeasure`: the sparse sign law.

## Main statements

* `TauCeti.Probability.sparseSignMeasure_eq` and `TauCeti.Probability.sparseSignMeasure_apply`:
  the law is the weighted sum of three Dirac masses, and the mass of a set is the sum of the
  weights of the points that it contains.
* `TauCeti.Probability.integral_sparseSignMeasure`: integration against the sparse sign law is the
  weighted average `f (√3) / 6 + 2 f 0 / 3 + f (-√3) / 6`.
* `TauCeti.Probability.isNegInvariant_sparseSignMeasure`: the law is invariant under `x ↦ -x`.
* `TauCeti.Probability.integral_pow_two_mul_sparseSignMeasure`: the even moment `∫ x ^ (2 m)` is
  `3 ^ (m - 1)`, with natural subtraction, so the moment of order `0` is `1`.
* `TauCeti.Probability.integral_pow_sparseSignMeasure_of_odd`: the odd moments are `0`.
* `TauCeti.Probability.variance_id_sparseSignMeasure`: the variance is `1`.
* `TauCeti.Probability.mgf_id_sparseSignMeasure`: the moment generating function is
  `t ↦ 2 / 3 + cosh (√3 t) / 3`.
* `TauCeti.Probability.hasSubgaussianMGF_id_sparseSignMeasure`: the law is sub-Gaussian with
  variance proxy `1`, the variance of the standard Gaussian law: its moment generating function is
  at most `exp (t ^ 2 / 2)`.

## References

* Dimitris Achlioptas, *Database-friendly random projections* (2001).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Nat ENNReal

namespace TauCeti.Probability

/-- The sparse sign law: mass `1 / 6` at `√3`, mass `2 / 3` at `0` and mass `1 / 6` at `-√3`.
It is the mixture of an atom of weight `2 / 3` at `0` with the Rademacher law scaled by `√3`. -/
def sparseSignMeasure : Measure ℝ :=
  (rademacherMeasure.map (√3 * ·)).atomMixture 0 ⟨2 / 3, by norm_num, by norm_num⟩

/-- Multiplication by `√3` is a measurable embedding. -/
private theorem measurableEmbedding_sqrt_three_mul : MeasurableEmbedding (√3 * · : ℝ → ℝ) :=
  measurableEmbedding_mulLeft₀ (by positivity)

/-- The sparse sign law is the weighted sum of the Dirac masses at `√3`, `0` and `-√3`, with
weights `1 / 6`, `2 / 3` and `1 / 6`. -/
theorem sparseSignMeasure_eq :
    sparseSignMeasure = (6⁻¹ : ℝ≥0∞) • Measure.dirac √3 + (2 / 3 : ℝ≥0∞) • Measure.dirac 0 +
      (6⁻¹ : ℝ≥0∞) • Measure.dirac (-√3) := by
  have hw0 : ENNReal.ofReal (2 / 3) = 2 / 3 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have h3 : (1 - 2 / 3 : ℝ) = 3⁻¹ := by norm_num
  have hw1 : ENNReal.ofReal (1 - 2 / 3) * 2⁻¹ = 6⁻¹ := by
    rw [h3, ENNReal.ofReal_inv_of_pos (by norm_num),
      ENNReal.ofReal_ofNat, ← ENNReal.mul_inv (by simp) (by simp)]
    norm_num
  ext s hs
  rw [sparseSignMeasure, Measure.atomMixture_apply _ _ _ hs,
    Measure.map_apply measurableEmbedding_sqrt_three_mul.measurable hs, rademacherMeasure_apply]
  by_cases h₁ : √3 ∈ s <;> by_cases h₀ : (0 : ℝ) ∈ s <;> by_cases h₂ : -√3 ∈ s <;>
    simp [Measure.dirac_apply' _ hs, h₁, h₀, h₂, mul_add, hw0, hw1, add_comm, add_left_comm]

/-- The mass of a set is the sum of the masses of the points `√3`, `0` and `-√3` that it
contains. -/
@[simp low]
theorem sparseSignMeasure_apply (s : Set ℝ) :
    sparseSignMeasure s =
      6⁻¹ * s.indicator 1 √3 + 2 / 3 * s.indicator 1 0 + 6⁻¹ * s.indicator 1 (-√3) := by
  rw [sparseSignMeasure_eq]
  simp [Measure.dirac_apply]

/-- The sparse sign law is a probability measure. -/
instance : IsProbabilityMeasure sparseSignMeasure := by
  rw [sparseSignMeasure]
  infer_instance

/-- Every function is integrable with respect to the finitely supported sparse sign law. -/
@[simp]
theorem integrable_sparseSignMeasure {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f sparseSignMeasure :=
  _root_.Integrable.atomMixture (measurableEmbedding_sqrt_three_mul.integrable_map_iff.2
    (integrable_rademacherMeasure _)) _ _

/-- Integration against the sparse sign law is the weighted average of the values at `√3`, `0`
and `-√3`, with weights `1 / 6`, `2 / 3` and `1 / 6`. -/
theorem integral_sparseSignMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂sparseSignMeasure =
      (1 / 6 : ℝ) • f (√3) + (2 / 3 : ℝ) • f 0 + (1 / 6 : ℝ) • f (-√3) := by
  rw [sparseSignMeasure, Measure.integral_atomMixture _ _ _ _
    (measurableEmbedding_sqrt_three_mul.integrable_map_iff.2 (integrable_rademacherMeasure _)),
    measurableEmbedding_sqrt_three_mul.integral_map, integral_rademacherMeasure]
  simp only [mul_neg, mul_one, smul_add, smul_smul]
  module

/-- The sparse sign law is invariant under negation. -/
instance isNegInvariant_sparseSignMeasure : sparseSignMeasure.IsNegInvariant := by
  refine ⟨?_⟩
  have hcomm : (fun x : ℝ ↦ -x) ∘ (√3 * ·) = (√3 * ·) ∘ (fun x : ℝ ↦ -x) := by
    ext x
    simp
  rw [Measure.neg_def, sparseSignMeasure, Measure.map_atomMixture _ _ _ measurable_neg,
    Measure.map_map measurable_neg measurableEmbedding_sqrt_three_mul.measurable, hcomm,
    ← Measure.map_map measurableEmbedding_sqrt_three_mul.measurable measurable_neg,
    Measure.map_neg_eq_self, neg_zero]

/-- The odd moments of the sparse sign law are `0`. -/
theorem integral_pow_sparseSignMeasure_of_odd {n : ℕ} (hn : Odd n) :
    ∫ x : ℝ, x ^ n ∂sparseSignMeasure = 0 :=
  integral_eq_zero_of_odd (Filter.Eventually.of_forall fun x ↦ hn.neg_pow x)

/-- The even moment of order `2 m` of the sparse sign law is `3 ^ (m - 1)`. With natural
subtraction, the case `m = 0` reads `∫ 1 = 1`. -/
@[simp]
theorem integral_pow_two_mul_sparseSignMeasure (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m) ∂sparseSignMeasure = 3 ^ (m - 1) := by
  rcases m with _ | m
  · simp
  have h3 : √3 ^ (2 * (m + 1)) = 3 ^ (m + 1) := by
    rw [pow_mul, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [integral_sparseSignMeasure, (even_two_mul _).neg_pow, h3, zero_pow (by omega),
    Nat.succ_sub_one, pow_succ]
  simp only [smul_eq_mul]
  ring

/-- The sparse sign law is centered. -/
@[simp]
theorem integral_id_sparseSignMeasure : ∫ x, x ∂sparseSignMeasure = 0 := by
  simpa using integral_pow_sparseSignMeasure_of_odd odd_one

/-- The second moment of the sparse sign law is `1`. -/
@[simp]
theorem integral_sq_sparseSignMeasure : ∫ x : ℝ, x ^ 2 ∂sparseSignMeasure = 1 := by
  simpa using integral_pow_two_mul_sparseSignMeasure 1

/-- The fourth moment of the sparse sign law is `3`, the fourth moment of the standard Gaussian
law. -/
@[simp]
theorem integral_pow_four_sparseSignMeasure : ∫ x : ℝ, x ^ 4 ∂sparseSignMeasure = 3 := by
  simpa using integral_pow_two_mul_sparseSignMeasure 2

/-- The variance of the sparse sign law is `1`. -/
@[simp]
theorem variance_id_sparseSignMeasure : variance id sparseSignMeasure = 1 := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp

/-- The moment generating function of the sparse sign law is `t ↦ 2 / 3 + cosh (√3 t) / 3`. -/
@[simp]
theorem mgf_id_sparseSignMeasure (t : ℝ) :
    mgf id sparseSignMeasure t = 2 / 3 + cosh (√3 * t) / 3 := by
  rw [mgf, integral_sparseSignMeasure, cosh_eq]
  simp only [id_eq, smul_eq_mul, mul_zero, exp_zero]
  ring_nf

/-- The sparse sign law is sub-Gaussian with variance proxy `1`: its moment generating function
is at most `exp (t ^ 2 / 2)`, the moment generating function of the standard Gaussian law. -/
theorem hasSubgaussianMGF_id_sparseSignMeasure : HasSubgaussianMGF id 1 sparseSignMeasure := by
  -- The power series of the two sides are compared term by term:
  -- `3 ^ (n - 1) / (2n)! ≤ 1 / (2 ^ n n!)` since `3 ^ (n - 1) ≤ (2n - 1)‼`.
  refine ⟨fun _ ↦ integrable_sparseSignMeasure _, fun t ↦ ?_⟩
  rw [NNReal.coe_one, one_mul]
  have hcosh := ((hasSum_cosh (√3 * t)).div_const 3).add (hasSum_ite_eq 0 (2 / 3 : ℝ))
  have hexp := NormedSpace.expSeries_div_hasSum_exp (t ^ 2 / 2)
  rw [← exp_eq_exp_ℝ] at hexp
  rw [mgf_id_sparseSignMeasure, add_comm]
  refine hasSum_le (fun n ↦ ?_) hcosh hexp
  rcases n with _ | m
  · norm_num
  have hfact : (((2 * (m + 1))! : ℕ) : ℝ) = 2 ^ (m + 1) * (m + 1)! * (2 * (m + 1) - 1)‼ := by
    exact_mod_cast Nat.factorial_two_mul_eq_mul_doubleFactorial (m + 1)
  have h3 : (3 : ℝ) ^ m ≤ (2 * (m + 1) - 1)‼ := by
    exact_mod_cast Nat.three_pow_sub_one_le_doubleFactorial_two_mul_sub_one (m + 1)
  have hpow : (√3 * t) ^ (2 * (m + 1)) = 3 * 3 ^ m * (t ^ 2) ^ (m + 1) := by
    rw [pow_mul, mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_pow, pow_succ 3 m]
    ring
  have hT : 0 ≤ (t ^ 2) ^ (m + 1) := by positivity
  have hA : (0 : ℝ) < 2 ^ (m + 1) * (m + 1)! := by positivity
  rw [ite_eq_right (Nat.succ_ne_zero m), add_zero, hpow, hfact, div_pow]
  simp only [div_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h3 (mul_nonneg hT hA.le)]

end TauCeti.Probability
