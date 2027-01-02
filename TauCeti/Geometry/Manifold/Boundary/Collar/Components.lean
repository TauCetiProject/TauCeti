/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Topological
public import TauCeti.Geometry.Manifold.Boundary.Components

/-!
# Collars of connected components

Restricting a collar of a subspace to an open component gives a collar along the component's
ambient subtype inclusion. The restricted image meets the subspace in exactly that component,
and distinct components have disjoint restrictions of the same collar. Brown's theorem supplies
a collar for any compact component of a Hausdorff manifold boundary.
-/

public noncomputable section

open Set Topology
open scoped Manifold

namespace TauCeti.IsCollar

variable {M : Type*} [TopologicalSpace M] {s : Set M} {c : s × Ico (0 : ℝ) 1 → M}
  (hc : IsCollar (Subtype.val : s → M) c)

include hc

/-- When the component quotient is discrete, a collar of a subspace restricts to a collar of
each component's ambient inclusion. -/
theorem carrierIn [DiscreteTopology (ConnectedComponents s)] (C : ConnectedComponents s) :
    IsCollar (Subtype.val : C.carrierIn → M)
      (c ∘ Prod.map (Set.inclusion C.carrierIn_subset) id) := by
  simpa only [Set.val_comp_inclusion] using
    hc.comp_isOpenEmbedding C.isOpenEmbedding_inclusion_carrierIn

/-- The restricted collar image meets the original subspace exactly in its chosen component. -/
theorem range_carrierIn_inter (C : ConnectedComponents s) :
    range (c ∘ Prod.map (Set.inclusion C.carrierIn_subset) id) ∩ s = C.carrierIn := by
  simpa only [Set.val_comp_inclusion, Subtype.range_val] using
    hc.range_comp_prodMap_inter_range (Set.inclusion C.carrierIn_subset)

/-- Restricting one collar to distinct components gives disjoint images. -/
theorem disjoint_range_carrierIn {C D : ConnectedComponents s} (hCD : C ≠ D) :
    Disjoint (range (c ∘ Prod.map (Set.inclusion C.carrierIn_subset) id))
      (range (c ∘ Prod.map (Set.inclusion D.carrierIn_subset) id)) := by
  apply hc.disjoint_range_comp_prodMap
  rw [range_inclusion, range_inclusion]
  exact Disjoint.preimage Subtype.val (ConnectedComponents.pairwise_disjoint_carrierIn hCD)

end TauCeti.IsCollar

namespace ConnectedComponents

open TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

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
