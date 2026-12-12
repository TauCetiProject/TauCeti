/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Fréchet differentiability from directional ray derivatives

If `D : E → E →L[𝕜] X` is a continuous family of bounded `𝕜`-linear maps into a Banach space `X`
over `𝕜 = ℝ` or `ℂ`, and `f : E → X` has directional derivative `D (a + t • Y) Y` along every real
ray `s ↦ f (a + s • Y)` starting at `a`, then integrating along segments yields
`∫ᶜ Z in .segment a b, D Z = f b - f a`, and differentiating the segment curve integral gives
`HasFDerivAt f (D a) a`.

## Main results

* `HasFDerivAt.of_rays`: `𝕜`-Fréchet differentiability at `a` from continuous ray derivatives.

## Provenance

Adapted from `New.hasFDerivAt_of_rays` in
`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `ℂ` and basepoint `0` to any `[RCLike 𝕜]` and basepoint `a : E`.
-/

public section

open Filter

/-- If `D : E → E →L[𝕜] X` is continuous and every real ray `s ↦ f (a + s • Y)` has derivative
`D (a + t • Y) Y` at `t`, then `f` has `𝕜`-Fréchet derivative `D a` at `a`. -/
theorem HasFDerivAt.of_rays {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X] [CompleteSpace X]
    {f : E → X} {D : E → E →L[𝕜] X} {a : E} (hD_cont : Continuous D)
    (hray : ∀ (Y : E) (t : ℝ), HasDerivAt (fun s : ℝ ↦ f (a + s • Y)) (D (a + t • Y) Y) t) :
    HasFDerivAt f (D a) a := by
  have hftc (Y : E) :
      ∫ t in (0 : ℝ)..1, D (a + t • Y) Y = f (a + (1 : ℝ) • Y) - f (a + (0 : ℝ) • Y) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hray Y t)
      (((hD_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply
        continuous_const).intervalIntegrable 0 1)
  have hint (b : E) : ∫ᶜ Z in .segment a b, D Z = f b - f a := by
    rw [curveIntegral_segment]
    have hline (t : ℝ) : AffineMap.lineMap a b t = a + t • (b - a) := by
      rw [AffineMap.lineMap_apply_module']
      abel
    simp only [hline, hftc, one_smul, zero_smul, add_sub_cancel, add_zero]
  have h := (HasFDerivAt.curveIntegral_segment_source (a := a) hD_cont).congr_of_eventuallyEq
    (Eventually.of_forall fun b ↦ (hint b).symm)
  exact (h.add_const (f a)).congr_of_eventuallyEq
    (Eventually.of_forall fun b ↦ (sub_add_cancel (f b) (f a)).symm)
