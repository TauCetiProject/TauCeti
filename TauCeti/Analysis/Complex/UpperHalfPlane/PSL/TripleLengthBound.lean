/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.TraceLength

import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo.TripleBound

/-!
# Translation length from six tests in `PSL(2, ℝ)`

An upper bound on translation length gives an absolute trace bound for every matrix
representative. For `X`, `Y`, `Z`, `X⁻¹ * Y`, `X⁻¹ * Z` and `Y⁻¹ * Z`, these bounds and the
Fricke relations give an explicit length bound on a hyperbolic product `X⁻¹ * Y * Z`.

## Main declarations

* `Matrix.ProjectiveSpecialLinearGroup.cosh_half_translationLength_mk_eq_abs_trace_div_two`
  expresses the absolute trace of a hyperbolic representative using half the translation length.
* `Matrix.ProjectiveSpecialLinearGroup.translationLength_mk_eq_two_mul_arcosh_abs_trace`
  recovers the translation length of a hyperbolic element from the absolute trace.
* `Matrix.ProjectiveSpecialLinearGroup.abs_trace_le_two_mul_cosh_of_translationLength_mk_le`
  bounds the absolute trace of any representative from a translation length bound.
* `Matrix.ProjectiveSpecialLinearGroup.translationLength_inv_mul_mul_le_of_translationLength_le`
  bounds the length of the hyperbolic word from the six tests.

## References

* The authors of lean-low-dimensional-topology prove the scalar half-length trace identity for
  their upper half-plane isometries.
  [Half-length trace identity](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Hyperbolic/Isometry/HyperbolicAxes.lean#L327-L357),
  [Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open Matrix.SpecialLinearGroup TauCeti UpperHalfPlane
open scoped MatrixGroups

namespace Matrix.ProjectiveSpecialLinearGroup

/-- For a hyperbolic element, the hyperbolic cosine of half the translation length is half the
absolute trace of a representative. -/
theorem cosh_half_translationLength_mk_eq_abs_trace_div_two {A : SL(2, ℝ)}
    (hA : 2 < |A.val.trace|) :
    Real.cosh (translationLength ℍ (A : PSL(2, ℝ)) / 2) = |A.val.trace| / 2 := by
  have hsq : (4 : ℝ) < A.val.trace ^ 2 := by
    simpa only [traceSq_mk] using (four_lt_traceSq_mk_iff A).2 hA
  have hcosh : Real.cosh (translationLength ℍ (A : PSL(2, ℝ))) = A.val.trace ^ 2 / 2 - 1 := by
    rw [translationLength_mk_eq_arcosh_trace_sq hA, Real.cosh_arcosh]
    linarith only [hsq]
  apply (sq_eq_sq₀ (Real.cosh_pos _).le (div_nonneg (abs_nonneg _) zero_le_two)).1
  have hdouble := Real.cosh_two_mul (translationLength ℍ (A : PSL(2, ℝ)) / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, Real.sinh_sq, hcosh] at hdouble
  rw [div_pow, sq_abs]
  linarith only [hdouble]

/-- The translation length of a hyperbolic element is twice the inverse hyperbolic cosine of
half the absolute trace of a representative. -/
theorem translationLength_mk_eq_two_mul_arcosh_abs_trace {A : SL(2, ℝ)}
    (hA : 2 < |A.val.trace|) :
    translationLength ℍ (A : PSL(2, ℝ)) = 2 * Real.arcosh (|A.val.trace| / 2) := by
  rw [← cosh_half_translationLength_mk_eq_abs_trace_div_two hA,
    Real.arcosh_cosh (div_nonneg (translationLength_nonneg ℍ _) zero_le_two),
    mul_div_cancel₀ _ two_ne_zero]

/-- A translation length bound controls the absolute trace of any matrix representative. -/
theorem abs_trace_le_two_mul_cosh_of_translationLength_mk_le {A : SL(2, ℝ)} {B : ℝ}
    (h : translationLength ℍ (A : PSL(2, ℝ)) ≤ B) : |A.val.trace| ≤ 2 * Real.cosh (B / 2) := by
  rcases le_or_gt |A.val.trace| 2 with hA | hA
  · exact hA.trans (by linarith only [Real.one_le_cosh (B / 2)])
  rw [mul_comm (2 : ℝ), ← div_le_iff₀ zero_lt_two,
    ← cosh_half_translationLength_mk_eq_abs_trace_div_two hA]
  have hlen := translationLength_nonneg ℍ (A : PSL(2, ℝ))
  exact Real.cosh_strictMonoOn.monotoneOn (div_nonneg hlen zero_le_two)
    (div_nonneg (hlen.trans h) zero_le_two) (div_le_div_of_nonneg_right h zero_le_two)

/-- The common length bound for `X`, `Y`, `Z`, `X⁻¹ * Y`, `X⁻¹ * Z` and `Y⁻¹ * Z` gives an
explicit upper bound on the translation length of the hyperbolic product `X⁻¹ * Y * Z`. The six
tests apply to arbitrary projective elements, including the identity. -/
theorem translationLength_inv_mul_mul_le_of_translationLength_le (X Y Z : PSL(2, ℝ)) {B : ℝ}
    (hX : translationLength ℍ X ≤ B) (hY : translationLength ℍ Y ≤ B)
    (hZ : translationLength ℍ Z ≤ B) (hXY : translationLength ℍ (X⁻¹ * Y) ≤ B)
    (hXZ : translationLength ℍ (X⁻¹ * Z) ≤ B) (hYZ : translationLength ℍ (Y⁻¹ * Z) ≤ B)
    (hW : 4 < traceSq (X⁻¹ * Y * Z)) :
    let T := 2 * Real.cosh (B / 2)
    let R := T ^ 2 + T
    translationLength ℍ (X⁻¹ * Y * Z) ≤ 2 * Real.arcosh ((6 * R ^ 2 + 4 * R ^ 3 + 4) / 2) := by
  intro T R
  induction X using QuotientGroup.induction_on with | H X => ?_
  induction Y using QuotientGroup.induction_on with | H Y => ?_
  induction Z using QuotientGroup.induction_on with | H Z => ?_
  simp only [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul] at hXY hXZ hYZ hW ⊢
  have hT : 0 ≤ T := mul_nonneg zero_le_two (Real.cosh_pos _).le
  have hTR : T ≤ R := le_add_of_nonneg_left (sq_nonneg T)
  have htrace (A : SL(2, ℝ)) (h : translationLength ℍ (A : PSL(2, ℝ)) ≤ B) :
      |A.val.trace| ≤ T := abs_trace_le_two_mul_cosh_of_translationLength_mk_le h
  have hYtrace := htrace Y hY
  have hZtrace := htrace Z hZ
  have hYZtrace : |(Y * Z).val.trace| ≤ R := calc
    _ = |Y.val.trace * Z.val.trace - (Y⁻¹ * Z).val.trace| := by
      rw [trace_inv_mul_fin_two, sub_sub_cancel]
    _ ≤ |Y.val.trace * Z.val.trace| + |(Y⁻¹ * Z).val.trace| := abs_sub ..
    _ ≤ R := by
      simp only [R, abs_mul, pow_two]
      exact add_le_add (mul_le_mul hYtrace hZtrace (abs_nonneg _) hT) (htrace _ hYZ)
  have hXtrace : |(X⁻¹).val.trace| ≤ R := by
    rw [trace_inv_fin_two]
    exact (htrace X hX).trans hTR
  have hWtrace := abs_trace_mul_mul_le_fin_two X⁻¹ Y Z hXtrace
    (hYtrace.trans hTR) (hZtrace.trans hTR) ((htrace _ hXY).trans hTR) hYZtrace
    ((htrace _ hXZ).trans hTR)
  have hWhyp := (four_lt_traceSq_mk_iff _).1 hW
  have hWpos := zero_lt_two.trans hWhyp
  rw [translationLength_mk_eq_two_mul_arcosh_abs_trace hWhyp]
  exact mul_le_mul_of_nonneg_left
    ((Real.arcosh_le_arcosh (div_pos hWpos zero_lt_two)
      (div_pos (hWpos.trans_le hWtrace) zero_lt_two)).2
      (div_le_div_of_nonneg_right hWtrace zero_le_two)) zero_le_two

end Matrix.ProjectiveSpecialLinearGroup
