/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Generating a semidirect product

Every element of `N ⋊[φ] G` is `inl n * inr g`, so the semidirect product is generated as a monoid
by the normal factor `N` together with the image of any monoid-generating set of `G`. This is the
semidirect-product analogue of Mathlib's `Monoid.Coprod.mclosure_range_inl_union_inr`.

## Main results

* `SemidirectProduct.mclosure_image_inr_union_range_inl`: if `s` generates `G` as a monoid, then
  `inr '' s` and the range of `inl` generate `N ⋊[φ] G` as a monoid.
-/

public section

namespace SemidirectProduct

variable {N G : Type*} [Group N] [Group G] {φ : G →* MulAut N}

/-- If `s` generates `G` as a monoid, then the image of `s` under `inr` together with the range of
`inl` generates the semidirect product `N ⋊[φ] G` as a monoid. -/
theorem mclosure_image_inr_union_range_inl {s : Set G} (hs : Submonoid.closure s = ⊤) :
    Submonoid.closure (inr '' s ∪ Set.range (inl : N →* N ⋊[φ] G)) = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ ?_
  rw [← inl_left_mul_inr_right g]
  refine mul_mem (Submonoid.subset_closure (Or.inr ⟨g.left, rfl⟩)) ?_
  have hg : inr g.right ∈ (Submonoid.closure s).map (inr : G →* N ⋊[φ] G) :=
    Submonoid.mem_map_of_mem _ (hs ▸ Submonoid.mem_top g.right)
  rw [MonoidHom.map_mclosure] at hg
  exact Submonoid.closure_mono Set.subset_union_left hg

end SemidirectProduct
