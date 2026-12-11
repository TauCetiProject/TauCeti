/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# The sparse sign distribution

The sparse sign law `TauCeti.Probability.sparseSignMeasure` is the probability measure on `ℝ`
with mass `1 / 6` at `√3`, mass `2 / 3` at `0` and mass `1 / 6` at `-√3`. It is the entry law of
the sparse random projections of Achlioptas: it is symmetric, its mean is `0`, its variance is
`1` and its fourth moment is `3`, the values of the standard Gaussian law.

## Main definitions

* `TauCeti.Probability.sparseSignMeasure`: the sparse sign law.

## Main statements

* `TauCeti.Probability.integral_sparseSignMeasure`: integration against the sparse sign law is the
  weighted average `f (√3) / 6 + 2 f 0 / 3 + f (-√3) / 6`.
* `TauCeti.Probability.sparseSignMeasure_map_neg`: the law is invariant under `x ↦ -x`.
* `TauCeti.Probability.integral_pow_two_mul_sparseSignMeasure`: for `m ≠ 0`, the even moment
  `∫ x ^ (2 m)` is `3 ^ (m - 1)`.
* `TauCeti.Probability.integral_pow_sparseSignMeasure_of_odd`: the odd moments are `0`.
* `TauCeti.Probability.variance_id_sparseSignMeasure`: the variance is `1`.

## References

* D. Achlioptas, *Database-friendly random projections*, Proceedings of the twentieth ACM
  SIGMOD-SIGACT-SIGART symposium on Principles of database systems (PODS 2001), 274–281.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

/-- The sparse sign law: mass `1 / 6` at `√3`, mass `2 / 3` at `0` and mass `1 / 6` at `-√3`. -/
def sparseSignMeasure : Measure ℝ :=
  (1 / 6 : ENNReal) • Measure.dirac (√3) + (2 / 3 : ENNReal) • Measure.dirac 0 +
    (1 / 6 : ENNReal) • Measure.dirac (-√3)

/-- The sparse sign law is a probability measure. -/
instance : IsProbabilityMeasure sparseSignMeasure := by
  constructor
  simp only [sparseSignMeasure, _root_.add_apply, _root_.smul_apply, measure_univ, smul_eq_mul,
    mul_one]
  refine (ENNReal.toReal_eq_one_iff _).1 ?_
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

/-- Every function is integrable with respect to the finitely supported sparse sign law. -/
@[simp]
theorem integrable_sparseSignMeasure {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) :
    Integrable f sparseSignMeasure := by
  have hdirac (a : ℝ) : Integrable f (Measure.dirac a) := integrable_dirac eNorm_lt_top
  exact (((hdirac _).smul_measure (by norm_num)).add_measure
    ((hdirac _).smul_measure (by norm_num))).add_measure ((hdirac _).smul_measure (by norm_num))

/-- Integration against the sparse sign law is the weighted average of the values at `√3`, `0`
and `-√3`, with weights `1 / 6`, `2 / 3` and `1 / 6`. -/
theorem integral_sparseSignMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    ∫ x, f x ∂sparseSignMeasure =
      (1 / 6 : ℝ) • f (√3) + (2 / 3 : ℝ) • f 0 + (1 / 6 : ℝ) • f (-√3) := by
  have hdirac (a : ℝ) : Integrable f (Measure.dirac a) := integrable_dirac eNorm_lt_top
  rw [sparseSignMeasure, integral_add_measure, integral_add_measure, integral_smul_measure,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
  · norm_num
  all_goals
    first
    | exact (hdirac _).smul_measure (by norm_num)
    | exact ((hdirac _).smul_measure (by norm_num)).add_measure
        ((hdirac _).smul_measure (by norm_num))

/-- The sparse sign law is invariant under reflection in the origin. -/
theorem sparseSignMeasure_map_neg :
    sparseSignMeasure.map (fun x : ℝ ↦ -x) = sparseSignMeasure := by
  rw [sparseSignMeasure, Measure.map_add _ _ measurable_neg, Measure.map_add _ _ measurable_neg,
    Measure.map_smul, Measure.map_smul, Measure.map_smul, Measure.map_dirac' measurable_neg,
    Measure.map_dirac' measurable_neg, Measure.map_dirac' measurable_neg, neg_neg, neg_zero,
    add_comm _ ((1 / 6 : ENNReal) • Measure.dirac (√3)), add_comm _ ((2 / 3 : ENNReal) • _)]
  · exact (add_assoc _ _ _).symm
  all_goals exact measurable_neg.aemeasurable

/-- The sparse sign law is invariant under negation. -/
instance : sparseSignMeasure.IsNegInvariant :=
  ⟨by simpa [Measure.neg_def] using sparseSignMeasure_map_neg⟩

/-- The odd moments of the sparse sign law are `0`. -/
theorem integral_pow_sparseSignMeasure_of_odd {n : ℕ} (hn : Odd n) :
    ∫ x : ℝ, x ^ n ∂sparseSignMeasure = 0 := by
  rw [integral_sparseSignMeasure, hn.neg_pow, zero_pow hn.pos.ne']
  simp only [smul_eq_mul]
  ring

/-- For `m ≠ 0`, the even moment of order `2 m` of the sparse sign law is `3 ^ (m - 1)`. -/
theorem integral_pow_two_mul_sparseSignMeasure {m : ℕ} (hm : m ≠ 0) :
    ∫ x : ℝ, x ^ (2 * m) ∂sparseSignMeasure = 3 ^ (m - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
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
  simpa using integral_pow_two_mul_sparseSignMeasure one_ne_zero

/-- The fourth moment of the sparse sign law is `3`, the fourth moment of the standard Gaussian
law. -/
@[simp]
theorem integral_pow_four_sparseSignMeasure : ∫ x : ℝ, x ^ 4 ∂sparseSignMeasure = 3 := by
  simpa using integral_pow_two_mul_sparseSignMeasure two_ne_zero

/-- The variance of the sparse sign law is `1`. -/
@[simp]
theorem variance_id_sparseSignMeasure : variance id sparseSignMeasure = 1 := by
  rw [variance_eq_integral measurable_id.aemeasurable]
  simp

end TauCeti.Probability
