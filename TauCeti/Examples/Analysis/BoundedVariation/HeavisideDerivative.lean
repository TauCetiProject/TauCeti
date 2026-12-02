/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.VectorMeasure
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.VectorMeasure.Operations

/-!
# The derivative of the Heaviside function is the Dirac mass

A check of the sign convention of the derivative measure `Du`
(`TauCeti.derivativeMeasure`). On the real line, the indicator `χ` of `(0, ∞)` has
`∫ χ ψ' = ∫_0^∞ ψ' = -ψ(0)` for every test function `ψ`, so its derivative measure is the Dirac
mass at `0` (`derivativeMeasure_indicator_Ioi_zero`), and the indicator of `(-∞, 0)` has derivative
measure `-δ_0` (`derivativeMeasure_indicator_Iio_zero`). The opposite convention
`∫ u ψ' = +∫ ψ dDu` would reverse both signs.
-/

public section

open MeasureTheory Set TopologicalSpace Filter ContinuousLinearMap
open scoped Topology Distributions RealInnerProductSpace

namespace TauCeti.Examples.HeavisideDerivative

/-- The point `0` of the line, as a point of the open set `⊤`. -/
def origin : (⊤ : Opens ℝ) := ⟨0, by simp⟩

/-- A test function on the line integrates its derivative over `(0, ∞)` to `-ψ(0)`. -/
private theorem integral_Ioi_deriv (ψ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∫ x in Ioi 0, deriv ψ x = -ψ 0 := by
  have hψ : ContDiff ℝ 1 (ψ : ℝ → ℝ) := ψ.contDiff.of_le (by simp)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto ψ.continuous.continuousWithinAt
    (fun x _ => (hψ.differentiable one_ne_zero x).hasDerivAt)
    ((hψ.continuous_deriv le_rfl).integrable_of_hasCompactSupport
      ψ.hasCompactSupport.deriv).integrableOn
    (ψ.hasCompactSupport.is_zero_at_infty.mono_left atTop_le_cocompact), zero_sub]

/-- **The derivative of the Heaviside function.** The indicator of `(0, ∞)` has derivative
measure the Dirac mass at `0` on the line. -/
theorem derivativeMeasure_indicator_Ioi_zero :
    derivativeMeasure volume ⊤ ((Ioi (0 : ℝ)).indicator 1) = VectorMeasure.dirac origin 1 := by
  have hu : LocallyIntegrableOn ((Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ)) (⊤ : Opens ℝ) volume :=
    locallyIntegrableOn_indicator_const measurableSet_Ioi.nullMeasurableSet 1
  refine (eq_derivativeMeasure hu fun ψ w => ?_).symm
  -- The component `⟪w, δ_0⟫` is the Dirac mass at `0` with weight `w`.
  have hdirac : VectorMeasure.mapRangeL (innerSL ℝ w) (VectorMeasure.dirac origin (1 : ℝ)) =
      VectorMeasure.dirac origin w := by
    ext s hs
    by_cases h0 : origin ∈ s <;> simp [VectorMeasure.mapRangeL_apply, hs, h0]
  have hlineDeriv (x : ℝ) : lineDeriv ℝ (ψ : ℝ → ℝ) x w = w * deriv ψ x := by
    rw [((ψ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv, fderiv_eq_smul_deriv,
      smul_eq_mul]
  simp_rw [hdirac, VectorMeasure.integral_dirac, hlineDeriv, mul_apply', origin]
  simp_rw [mul_assoc, ← indicator_mul_right, Pi.one_apply, mul_one]
  rw [integral_const_mul, integral_indicator measurableSet_Ioi, integral_Ioi_deriv]
  ring

/-- The indicator of `(-∞, 0)` has derivative measure the negative of the Dirac mass at `0`. -/
theorem derivativeMeasure_indicator_Iio_zero :
    derivativeMeasure volume ⊤ ((Iio (0 : ℝ)).indicator 1) = -VectorMeasure.dirac origin 1 := by
  -- Off the null set `{0}`, `χ_{(-∞, 0)} = 1 - χ_{(0, ∞)}`.
  have h : (Iio (0 : ℝ)).indicator (1 : ℝ → ℝ) =ᵐ[volume.restrict (⊤ : Opens ℝ)]
      fun x => 1 - (Ioi (0 : ℝ)).indicator 1 x := by
    refine ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem.1 (measure_singleton 0)).mono
      fun x hx => ?_)
    rcases lt_or_gt_of_ne (show x ≠ 0 from hx) with hx | hx
    · simp [hx, hx.not_gt]
    · simp [hx, hx.not_gt]
  rw [derivativeMeasure_congr_ae h, derivativeMeasure_const_sub,
    derivativeMeasure_indicator_Ioi_zero]

end TauCeti.Examples.HeavisideDerivative
