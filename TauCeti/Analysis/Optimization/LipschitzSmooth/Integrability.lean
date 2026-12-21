/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import TauCeti.Analysis.Optimization.LipschitzSmooth
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Integrability of smooth functions of a random point

A `K`-smooth function grows at most quadratically, so over a finite measure its composition with
a square integrable function is integrable.

## Main statements

* `TauCeti.LipschitzSmoothWith.integrable_comp`: over a finite measure, `f ∘ X` is integrable for
  `K`-smooth `f` and square integrable `X`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace TauCeti

/-- Over a finite measure, a `K`-smooth function of a square integrable function is integrable. -/
theorem LipschitzSmoothWith.integrable_comp {𝕜 F G Ω : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {K : ℝ≥0} {f : F → G}
    (hf : LipschitzSmoothWith 𝕜 K f) {X : Ω → F} (hX : MemLp X 2 μ) :
    Integrable (fun ω ↦ f (X ω)) μ := by
  have hbound : Integrable (fun ω ↦ K / 2 * ‖X ω‖ ^ 2 + ‖fderiv 𝕜 f 0‖ * ‖X ω‖ + ‖f 0‖) μ :=
    (((hX.integrable_norm_pow two_ne_zero).const_mul _).add
      ((hX.integrable one_le_two).norm.const_mul _)).add (integrable_const _)
  refine hbound.mono' (hf.differentiable.continuous.comp_aestronglyMeasurable
    hX.aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
  have h := hf.fderiv_norm_le 0 (X ω)
  rw [sub_zero, dist_zero_left] at h
  calc ‖f (X ω)‖ = ‖f (X ω) - f 0 - fderiv 𝕜 f 0 (X ω) + fderiv 𝕜 f 0 (X ω) + f 0‖ := by
        rw [sub_add_cancel, sub_add_cancel]
    _ ≤ K / 2 * ‖X ω‖ ^ 2 + ‖fderiv 𝕜 f 0‖ * ‖X ω‖ + ‖f 0‖ :=
        norm_add₃_le.trans (by gcongr; exact (fderiv 𝕜 f 0).le_opNorm _)

end TauCeti
