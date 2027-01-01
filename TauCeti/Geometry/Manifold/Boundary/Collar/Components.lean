/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
public import TauCeti.Geometry.Manifold.Boundary.Components

/-!
# Collars of manifold boundary components

Restricting a collar of the whole boundary gives a collar of each component along its ambient
subtype inclusion. The restricted collar meets the whole boundary in its component, and distinct
components have disjoint restrictions of the same collar. Brown's theorem supplies a collar for
any compact component of a Hausdorff manifold boundary.
-/

public noncomputable section

open Set Topology
open scoped Manifold

namespace TauCeti.IsCollar

section Restrict

variable {X N P : Type*} [TopologicalSpace X] [TopologicalSpace N]
  {f : N → X} {c : N × Ico (0 : ℝ) 1 → X} (h : IsCollar f c)

include h

/-- A collar restricted along a map of base spaces meets the original boundary in the image of
the restricted base. -/
theorem range_comp_prodMap_inter_range (e : P → N) :
    range (c ∘ Prod.map e id) ∩ range f = range (f ∘ e) := by
  rw [range_comp, range_prodMap, range_id, ← h.image_prod_singleton_zero,
    ← Set.image_inter h.isOpenEmbedding.injective, prod_inter_prod, inter_univ, univ_inter,
    prod_singleton, image_image, ← range_comp]
  exact congrArg range (funext fun x ↦ h.apply_zero (e x))

/-- Restrictions of the same collar along maps with disjoint base images have disjoint
images. -/
theorem disjoint_range_comp_prodMap {Q : Type*} {e : P → N} {e' : Q → N}
    (he : Disjoint (range e) (range e')) :
    Disjoint (range (c ∘ Prod.map e id)) (range (c ∘ Prod.map e' id)) := by
  simp only [range_comp, range_prodMap, range_id]
  exact (Set.disjoint_image_iff h.isOpenEmbedding.injective).mpr (disjoint_prod.mpr (Or.inl he))

end Restrict

end TauCeti.IsCollar

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

namespace TauCeti.IsCollar

variable {c : ((𝓡∂ (n + 1)).boundary M) × Ico (0 : ℝ) 1 → M}
  (hc : IsCollar (Subtype.val : ((𝓡∂ (n + 1)).boundary M) → M) c)

include hc

/-- Restricting a collar of the full boundary to one component gives a collar of its ambient
inclusion. -/
theorem boundaryComponent (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) :
    IsCollar (Subtype.val : C.carrierIn → M)
      (c ∘ Prod.map (Set.inclusion C.carrierIn_subset) id) := by
  simpa only [Set.val_comp_inclusion] using
    hc.comp_isOpenEmbedding C.isOpenEmbedding_inclusion_carrierIn

/-- The restricted collar meets the entire boundary exactly in its chosen component. -/
theorem range_boundaryComponent_inter_boundary
    (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) :
    range (c ∘ Prod.map (Set.inclusion C.carrierIn_subset) id) ∩ (𝓡∂ (n + 1)).boundary M =
      C.carrierIn := by
  simpa only [Set.val_comp_inclusion, Subtype.range_val] using
    hc.range_comp_prodMap_inter_range (Set.inclusion C.carrierIn_subset)

/-- Restricting one boundary collar to distinct components gives disjoint collar neighborhoods. -/
theorem disjoint_range_boundaryComponent
    {C D : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)} (hCD : C ≠ D) :
    Disjoint (range (c ∘ Prod.map (Set.inclusion C.carrierIn_subset) id))
      (range (c ∘ Prod.map (Set.inclusion D.carrierIn_subset) id)) := by
  apply hc.disjoint_range_comp_prodMap
  rw [range_inclusion, range_inclusion]
  exact Disjoint.preimage Subtype.val (ConnectedComponents.pairwise_disjoint_carrierIn hCD)

end TauCeti.IsCollar

namespace ConnectedComponents

open TauCeti

/-- The ambient inclusion of a compact boundary component of a Hausdorff half-space manifold is
collared. -/
theorem isCollared_boundaryComponent [T2Space M]
    (C : ConnectedComponents ((𝓡∂ (n + 1)).boundary M)) [CompactSpace C.carrierIn] :
    IsCollared (Subtype.val : C.carrierIn → M) := by
  have hc : IsLocallyCollared (Subtype.val : C.carrierIn → M) := by
    simpa only [Set.val_comp_inclusion] using
      isLocallyCollared_subtypeVal_boundary.comp_isOpenEmbedding
        C.isOpenEmbedding_inclusion_carrierIn
  exact hc.isCollared Subtype.val_injective

end ConnectedComponents
