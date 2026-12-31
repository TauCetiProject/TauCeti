/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IntervalIntegral.Rotation
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.FDeriv.Integrable.TaylorRemainder
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Comparing expectations along a quarter circle

`ContDiff.integral_sub_integral_eq_integral_fderiv_rotation` integrates
`ContDiff.sub_eq_integral_fderiv_rotation` for two square-integrable random vectors.
For a test function with Lipschitz derivative, the velocity and the derivative of
the test function along the path are both square-integrable. This allows the expectation
to be taken inside the angle integral, where integration by parts can compare the two laws.
-/

public section

open MeasureTheory Real
open scoped NNReal

/-- The difference of the expectations of a `C¹` function with Lipschitz derivative
at two square-integrable random vectors is the integral
of the expected directional derivative along the rotation from `X` to `Y`. The vectors
can have any joint law. -/
theorem ContDiff.integral_sub_integral_eq_integral_fderiv_rotation
    {Ω E F : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ 1 f) {L : ℝ≥0} (hL : LipschitzWith L (fderiv ℝ f))
    {X Y : Ω → E} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    (∫ ω, f (Y ω) ∂μ) - (∫ ω, f (X ω) ∂μ) =
      ∫ θ in (0)..(π / 2), ∫ ω, fderiv ℝ f (cos θ • X ω + sin θ • Y ω)
        (-sin θ • X ω + cos θ • Y ω) ∂μ := by
  by_cases hF : CompleteSpace F
  swap
  · simp [integral_of_not_completeSpace hF, intervalIntegral.integral_of_le (by positivity :
      (0 : ℝ) ≤ π / 2)]
  have hint {Z : Ω → E} (hZ : MemLp Z 2 μ) : Integrable (fun ω ↦ f (Z ω)) μ := by
    have hrem := hZ.integrable_add_sub_sub_fderiv (hf.differentiable one_ne_zero) hL 0
    have hlin := (fderiv ℝ f 0).integrable_comp (hZ.integrable one_le_two)
    simpa only [zero_add, sub_add_cancel] using (hrem.fun_add hlin).fun_add (integrable_const (f 0))
  rw [← integral_sub (hint hY) (hint hX)]
  have hrot (ω : Ω) := hf.sub_eq_integral_fderiv_rotation (X ω, Y ω)
  simp only [ContinuousLinearMap.rotation_apply] at hrot
  simp_rw [hrot]
  symm
  apply intervalIntegral_integral_swap
  let ν := volume.restrict (Set.uIoc (0 : ℝ) (π / 2))
  have : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  have hc : MemLp (fun z : ℝ × Ω ↦ cos z.1) ⊤ (ν.prod μ) :=
    memLp_top_of_bound (by fun_prop) 1 (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      exact abs_cos_le_one _)
  have hs : MemLp (fun z : ℝ × Ω ↦ sin z.1) ⊤ (ν.prod μ) :=
    memLp_top_of_bound (by fun_prop) 1 (.of_forall fun z ↦ by
      rw [Real.norm_eq_abs]
      exact abs_sin_le_one _)
  have hu : MemLp (fun z : ℝ × Ω ↦ cos z.1 • X z.2 + sin z.1 • Y z.2) 2 (ν.prod μ) :=
    (hc.smul (hX.comp_snd ν)).add (hs.smul (hY.comp_snd ν))
  have hv : MemLp (fun z : ℝ × Ω ↦ -sin z.1 • X z.2 + cos z.1 • Y z.2) 2 (ν.prod μ) :=
    (hs.neg.smul (hX.comp_snd ν)).add (hc.smul (hY.comp_snd ν))
  exact (hL.comp_memLp_of_isFiniteMeasure hu).integrable_apply hv
