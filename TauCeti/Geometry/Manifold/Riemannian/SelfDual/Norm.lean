/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic

/-!
# The self-dual and anti-self-dual parts of a sum of forms, in norm

On an oriented Riemannian manifold of dimension `k + k` the maps `α ↦ α⁺` and `α ↦ α⁻` do not
increase the pointwise norm `|α| = √⟨α, α⟩`, as `|α|² = |α⁺|² + |α⁻|²`. So a bounded change of a
middle-degree form changes the norms of its self-dual and anti-self-dual parts by at most the same
bound.

## Main results

* `TauCeti.SmoothForm.sqrt_alternatingFormInner_selfDualPart_add_le`: `|(α + β)⁺| ≤ |α⁺| + |β|`.
* `TauCeti.SmoothForm.sqrt_alternatingFormInner_antiSelfDualPart_add_le`:
  `|(α + β)⁻| ≤ |α⁻| + |β|`.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {k : ℕ}
  (o : Manifold.Orientation I M (Fin (k + k)))

/-- The self-dual part of a sum of forms satisfies `|(α + β)⁺| ≤ |α⁺| + |β|` at every point. -/
theorem sqrt_alternatingFormInner_selfDualPart_add_le (α β : SmoothForm I M ℝ k) (x : M) :
    √(alternatingFormInner (TangentSpace I x) k ((selfDualPart o (α + β)).val x)
        ((selfDualPart o (α + β)).val x)) ≤
      √(alternatingFormInner (TangentSpace I x) k ((selfDualPart o α).val x)
        ((selfDualPart o α).val x)) +
          √(alternatingFormInner (TangentSpace I x) k (β.val x) (β.val x)) := by
  have h : √(alternatingFormInner (TangentSpace I x) k ((selfDualPart o β).val x)
      ((selfDualPart o β).val x)) ≤ √(alternatingFormInner (TangentSpace I x) k (β.val x)
        (β.val x)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [RoughForm.alternatingFormInner_self_eq_add o β.val x, coe_selfDualPart]
    exact le_add_of_nonneg_right (by
      rw [ContinuousAlternatingMap.alternatingFormInner_self_eq_norm_sq]; positivity)
  refine le_trans ?_ (add_le_add_right h _)
  simp only [ContinuousAlternatingMap.sqrt_alternatingFormInner_self]
  rw [map_add, Submodule.coe_add, Pi.add_apply, map_add]
  exact norm_add_le (E := ⋀[ℝ]^k (TangentSpace I x)) _ _

/-- The anti-self-dual part of a sum of forms satisfies `|(α + β)⁻| ≤ |α⁻| + |β|` at every
point. -/
theorem sqrt_alternatingFormInner_antiSelfDualPart_add_le (α β : SmoothForm I M ℝ k) (x : M) :
    √(alternatingFormInner (TangentSpace I x) k ((antiSelfDualPart o (α + β)).val x)
        ((antiSelfDualPart o (α + β)).val x)) ≤
      √(alternatingFormInner (TangentSpace I x) k ((antiSelfDualPart o α).val x)
        ((antiSelfDualPart o α).val x)) +
          √(alternatingFormInner (TangentSpace I x) k (β.val x) (β.val x)) := by
  simpa only [selfDualPart_neg_orientation] using
    sqrt_alternatingFormInner_selfDualPart_add_le (-o) α β x

end TauCeti.SmoothForm
