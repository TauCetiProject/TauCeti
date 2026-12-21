/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Holder

/-!
# The Schwartz bilinear form of an `L²`-bounded operator

This file starts the necessity half of the David–Journé `T(1)` theorem by defining

* `ContinuousLinearMap.toSchwartzBilinear`: the continuous Schwartz bilinear form
  `(f, g) ↦ ∫ x, T (f.toLp 2 μ) x * g x ∂μ` as a continuous linear map
  `𝓢(V, ℂ) →L[ℂ] StrongDual ℂ 𝓢(V, ℂ)` induced by a bounded linear operator
  `T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ`, together with its evaluation formula
  `ContinuousLinearMap.toSchwartzBilinear_apply` and Cauchy–Schwarz bound
  `ContinuousLinearMap.norm_toSchwartzBilinear_le`.

## References

* G. David and J.-L. Journé, *A boundedness criterion for generalized Calderón–Zygmund operators*,
  Ann. of Math. **120** (1984), 371–397.
-/

public section

open MeasureTheory SchwartzMap
open scoped ENNReal

namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [OpensMeasurableSpace V]
  {μ : Measure V} [μ.HasTemperateGrowth]

/-- The continuous bilinear form `𝓢(V, ℂ) →L[ℂ] StrongDual ℂ 𝓢(V, ℂ)` induced by a bounded
linear operator `T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ`, given by
`T.toSchwartzBilinear f g = ∫ x, T (f.toLp 2 μ) x * g x ∂μ`. -/
noncomputable def toSchwartzBilinear (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :
    𝓢(V, ℂ) →L[ℂ] StrongDual ℂ 𝓢(V, ℂ) :=
  ((SchwartzMap.toLpCLM ℂ ℂ 2 μ).precomp ℂ).comp
    (((mul ℂ ℂ).lpPairing μ 2 2).comp
      (T.comp (SchwartzMap.toLpCLM ℂ ℂ 2 μ)))

/-- Evaluating `T.toSchwartzBilinear f g` as a Bochner integral. -/
@[simp]
theorem toSchwartzBilinear_apply (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (f g : 𝓢(V, ℂ)) :
    T.toSchwartzBilinear f g = ∫ x, T (f.toLp 2 μ) x * g x ∂μ := by
  simp only [toSchwartzBilinear, comp_apply, precomp_apply, toLpCLM_apply]
  rw [SchwartzMap.toLp_of_ne_zero g two_ne_zero]
  exact lpPairing_mul_toLp_right_eq_integral (T (f.toLp 2 μ)) (g.memLp 2 two_ne_zero μ)

/-- Cauchy–Schwarz bound for `T.toSchwartzBilinear`: the pairing of `f, g ∈ 𝓢(V, ℂ)` through a
bounded operator `T` on `L²(μ)` is controlled by `‖T‖ * ‖f.toLp 2 μ‖ * ‖g.toLp 2 μ‖`. -/
theorem norm_toSchwartzBilinear_le (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (f g : 𝓢(V, ℂ)) :
    ‖T.toSchwartzBilinear f g‖ ≤ ‖T‖ * ‖f.toLp 2 μ‖ * ‖g.toLp 2 μ‖ := by
  calc ‖T.toSchwartzBilinear f g‖
      = ‖(mul ℂ ℂ).lpPairing μ 2 2 (T (f.toLp 2 μ)) (g.toLp 2 μ)‖ := by
        simp only [toSchwartzBilinear, comp_apply, precomp_apply, toLpCLM_apply]
    _ ≤ ‖mul ℂ ℂ‖ * ‖T (f.toLp 2 μ)‖ * ‖g.toLp 2 μ‖ :=
        (mul ℂ ℂ).norm_lpPairing_apply_apply_le _ _
    _ ≤ 1 * (‖T‖ * ‖f.toLp 2 μ‖) * ‖g.toLp 2 μ‖ := by
        gcongr
        · exact opNorm_mul_le ℂ ℂ
        · exact T.le_opNorm _
    _ = ‖T‖ * ‖f.toLp 2 μ‖ * ‖g.toLp 2 μ‖ := by rw [one_mul]

end ContinuousLinearMap
