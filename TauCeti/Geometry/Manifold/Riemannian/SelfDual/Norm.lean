/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.SelfDual.Basic

/-!
# The norms of the self-dual and anti-self-dual parts of a form

On an oriented Riemannian manifold of dimension `k + k` the maps `α ↦ α⁺` and `α ↦ α⁻` do not
increase the pointwise norm `|α| = √⟨α, α⟩`, as `|α|² = |α⁺|² + |α⁻|²`; this is pointwise and needs
no smoothness of `α`. So a bounded change of a middle-degree form changes the norms of its self-dual
and anti-self-dual parts by at most the same bound.

## Main results

* `TauCeti.RoughForm.sqrt_alternatingFormInner_selfDualPart_le`: `|α⁺| ≤ |α|`.
* `TauCeti.RoughForm.sqrt_alternatingFormInner_antiSelfDualPart_le`: `|α⁻| ≤ |α|`.
* `TauCeti.RoughForm.sqrt_alternatingFormInner_selfDualPart_add_le`: `|(α + β)⁺| ≤ |α⁺| + |β|`.
* `TauCeti.RoughForm.sqrt_alternatingFormInner_antiSelfDualPart_add_le`:
  `|(α + β)⁻| ≤ |α⁻| + |β|`.
* `TauCeti.SmoothForm.sqrt_alternatingFormInner_selfDualPart_add_le`,
  `TauCeti.SmoothForm.sqrt_alternatingFormInner_antiSelfDualPart_add_le`: the last two bounds for
  the self-dual and anti-self-dual parts of smooth forms.
-/

public section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {k : ℕ}

namespace RoughForm

variable [IsManifold I 1 M] (o : Manifold.Orientation I M (Fin (k + k)))

/-- **Taking the self-dual part does not increase the norm**: `|α⁺| ≤ |α|` at every point. -/
theorem sqrt_alternatingFormInner_selfDualPart_le (α : RoughForm I M ℝ k) (x : M) :
    √(alternatingFormInner (TangentSpace I x) k (selfDualPart o α x) (selfDualPart o α x)) ≤
      √(alternatingFormInner (TangentSpace I x) k (α x) (α x)) := by
  refine Real.sqrt_le_sqrt ?_
  rw [alternatingFormInner_self_eq_add o α x]
  exact le_add_of_nonneg_right (by
    rw [ContinuousAlternatingMap.alternatingFormInner_self_eq_norm_sq]; positivity)

/-- **Taking the anti-self-dual part does not increase the norm**: `|α⁻| ≤ |α|` at every point. -/
theorem sqrt_alternatingFormInner_antiSelfDualPart_le (α : RoughForm I M ℝ k) (x : M) :
    √(alternatingFormInner (TangentSpace I x) k (antiSelfDualPart o α x)
        (antiSelfDualPart o α x)) ≤
      √(alternatingFormInner (TangentSpace I x) k (α x) (α x)) := by
  simpa only [selfDualPart_neg_orientation] using
    sqrt_alternatingFormInner_selfDualPart_le (-o) α x

/-- The self-dual part of a sum of forms satisfies `|(α + β)⁺| ≤ |α⁺| + |β|` at every point. -/
theorem sqrt_alternatingFormInner_selfDualPart_add_le (α β : RoughForm I M ℝ k) (x : M) :
    √(alternatingFormInner (TangentSpace I x) k (selfDualPart o (α + β) x)
        (selfDualPart o (α + β) x)) ≤
      √(alternatingFormInner (TangentSpace I x) k (selfDualPart o α x) (selfDualPart o α x)) +
        √(alternatingFormInner (TangentSpace I x) k (β x) (β x)) := by
  refine le_trans ?_ (add_le_add_right (sqrt_alternatingFormInner_selfDualPart_le o β x) _)
  simp only [ContinuousAlternatingMap.sqrt_alternatingFormInner_self]
  rw [map_add, Pi.add_apply, map_add]
  exact norm_add_le (E := ⋀[ℝ]^k (TangentSpace I x)) _ _

/-- The anti-self-dual part of a sum of forms satisfies `|(α + β)⁻| ≤ |α⁻| + |β|` at every
point. -/
theorem sqrt_alternatingFormInner_antiSelfDualPart_add_le (α β : RoughForm I M ℝ k) (x : M) :
    √(alternatingFormInner (TangentSpace I x) k (antiSelfDualPart o (α + β) x)
        (antiSelfDualPart o (α + β) x)) ≤
      √(alternatingFormInner (TangentSpace I x) k (antiSelfDualPart o α x)
        (antiSelfDualPart o α x)) +
          √(alternatingFormInner (TangentSpace I x) k (β x) (β x)) := by
  simpa only [selfDualPart_neg_orientation] using
    sqrt_alternatingFormInner_selfDualPart_add_le (-o) α β x

end RoughForm

namespace SmoothForm

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  (o : Manifold.Orientation I M (Fin (k + k)))

/-- The self-dual part of a sum of smooth forms satisfies `|(α + β)⁺| ≤ |α⁺| + |β|` at every
point. -/
theorem sqrt_alternatingFormInner_selfDualPart_add_le (α β : SmoothForm I M ℝ k) (x : M) :
    √(alternatingFormInner (TangentSpace I x) k ((selfDualPart o (α + β)).val x)
        ((selfDualPart o (α + β)).val x)) ≤
      √(alternatingFormInner (TangentSpace I x) k ((selfDualPart o α).val x)
        ((selfDualPart o α).val x)) +
          √(alternatingFormInner (TangentSpace I x) k (β.val x) (β.val x)) := by
  simpa only [coe_selfDualPart, Submodule.coe_add] using
    RoughForm.sqrt_alternatingFormInner_selfDualPart_add_le o α.val β.val x

/-- The anti-self-dual part of a sum of smooth forms satisfies `|(α + β)⁻| ≤ |α⁻| + |β|` at every
point. -/
theorem sqrt_alternatingFormInner_antiSelfDualPart_add_le (α β : SmoothForm I M ℝ k) (x : M) :
    √(alternatingFormInner (TangentSpace I x) k ((antiSelfDualPart o (α + β)).val x)
        ((antiSelfDualPart o (α + β)).val x)) ≤
      √(alternatingFormInner (TangentSpace I x) k ((antiSelfDualPart o α).val x)
        ((antiSelfDualPart o α).val x)) +
          √(alternatingFormInner (TangentSpace I x) k (β.val x) (β.val x)) := by
  simpa only [coe_antiSelfDualPart, Submodule.coe_add] using
    RoughForm.sqrt_alternatingFormInner_antiSelfDualPart_add_le o α.val β.val x

end SmoothForm

end TauCeti
