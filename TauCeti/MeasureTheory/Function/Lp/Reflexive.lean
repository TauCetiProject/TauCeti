/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.OfCoercive
import TauCeti.MeasureTheory.Function.Lp.BilinearMap

/-!
# Reflexivity of square-integrable functions from a coercive form

A coercive continuous bilinear form on a real Banach space induces a coercive form on `L²`
by integrating the pointwise pairing. This implies reflexivity of `L²` for any measure.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

open TauCeti

/-- Square-integrable functions with values in a real Banach space admitting a coercive
continuous bilinear form constitute a reflexive Banach space, for any measure. -/
theorem surjective_inclusionInDoubleDual_of_coercive
    {X E : Type*} [MeasurableSpace X] (μ : Measure X)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (B : E →L[ℝ] E →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hB : ∀ x, c * ‖x‖ ^ 2 ≤ B x x) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp E 2 μ)) := by
  have hconst : MemLp (fun _ : X ↦ B) ∞ μ := memLp_top_const B
  refine (lpBilinearMap μ (hconst.toLp _)).surjective_inclusionInDoubleDual_of_coercive hc ?_
  intro w
  refine mul_norm_sq_le_lpBilinearMap (hconst.toLp _) ?_ w
  filter_upwards [MemLp.coeFn_toLp (E := E →L[ℝ] E →L[ℝ] ℝ) hconst] with x hx v
  rw [hx]
  exact hB v

end MeasureTheory.Lp
