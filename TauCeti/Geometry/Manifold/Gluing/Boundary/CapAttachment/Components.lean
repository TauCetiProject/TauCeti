/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Gluing.Boundary.CapAttachment

/-!
# Connected components after attaching caps

Attaching balls along nonempty connected spheres preserves the space of connected components.
The component of a cap is the component of any point of its attaching sphere in the retained
manifold. This labels the entire capped manifold, including the cap centres.
A retained component disjoint from the boundary maps onto a whole capped component even when
the attaching spheres are disconnected.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Proposition 15.3.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions).
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture).
-/

public noncomputable section

open Manifold Metric Set Topology
open scoped ContDiff Manifold

namespace TauCeti.CapAttachment

universe u

variable {n : ℕ} {k : ℕ∞ω} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = n + 1)] {ι M : Type u}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  (p : (Σ _ : ι, ↥(sphere (0 : E) 1)) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ ↥((𝓡∂ (n + 1)).boundary M))

/-- A retained component disjoint from the boundary is unchanged by cap attachment. -/
theorem image_retainedInclusion_connectedComponent_of_disjoint_boundary (x : M)
    (h : Disjoint (connectedComponent x) ((𝓡∂ (n + 1)).boundary M)) :
    retainedInclusion p '' connectedComponent x = connectedComponent (retainedInclusion p x) := by
  rw [retainedInclusion_eq_pushout_inl]
  exact BoundaryPushout.image_inl_connectedComponent_of_disjoint_boundary
    (boundaryIdentification p).toHomeomorph x h

private theorem continuous_boundaryPoint (i : ι) :
    Continuous fun v : sphere (0 : E) 1 ↦ (p ⟨i, v⟩).val :=
  continuous_subtypeVal.comp (p.continuous.comp continuous_sigmaMk)

variable [ConnectedSpace ↥(sphere (0 : E) 1)]

private def spherePoint : sphere (0 : E) 1 := Classical.choice inferInstance

private theorem boundary_component_eq (i : ι) (v w : sphere (0 : E) 1) :
    ConnectedComponents.mk (p ⟨i, v⟩).val = ConnectedComponents.mk (p ⟨i, w⟩).val := by
  exact TotallyDisconnectedSpace.eq_of_continuous _
    (ConnectedComponents.continuous_coe.comp (continuous_boundaryPoint p i)) v w

/-- The continuous map sending a retained point to its component in `M`, and every point of
a cap to the component of `M` containing that cap's attaching sphere. -/
def componentLabel : C(Capped p, ConnectedComponents M) :=
  desc p ⟨ConnectedComponents.mk, ConnectedComponents.continuous_coe⟩
    (fun i ↦ ContinuousMap.const _ (ConnectedComponents.mk (p ⟨i, spherePoint⟩).val))
    (fun i v ↦ boundary_component_eq p i v spherePoint)

/-- On the retained piece the component label is the usual quotient map. -/
@[simp↓] theorem componentLabel_retainedInclusion (x : M) :
    componentLabel p (retainedInclusion p x) = ConnectedComponents.mk x := by
  unfold componentLabel
  exact desc_retainedInclusion p _ _ _ x

/-- The label on a cap equals the label of any point on its attaching sphere. -/
theorem componentLabel_capInclusion (i : ι) (v : closedBall (0 : E) 1) (w : sphere (0 : E) 1) :
    componentLabel p (capInclusion p i v) = ConnectedComponents.mk (p ⟨i, w⟩).val := by
  unfold componentLabel
  exact (desc_capInclusion p _ _ _ i v).trans (boundary_component_eq p i spherePoint w)

omit [ConnectedSpace ↥(sphere (0 : E) 1)] in
private theorem cap_component_eq (i : ι) (v w : closedBall (0 : E) 1) :
    ConnectedComponents.mk (capInclusion p i v) = ConnectedComponents.mk (capInclusion p i w) := by
  let : ConnectedSpace ↥(closedBall (0 : E) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_closedBall (x := (0 : E)) zero_le_one)
  exact TotallyDisconnectedSpace.eq_of_continuous _
    (ConnectedComponents.continuous_coe.comp (isClosedEmbedding_capInclusion p i).continuous) v w

/-- The retained inclusion induces a homeomorphism of the spaces of connected components. -/
def connectedComponentsHomeomorph : ConnectedComponents M ≃ₜ ConnectedComponents (Capped p) where
  toFun := (isClosedEmbedding_retainedInclusion p).continuous.connectedComponentsMap
  invFun := (componentLabel p).continuous.connectedComponentsLift
  left_inv := ConnectedComponents.surjective_coe.forall.2 fun x ↦ by
    simp
  right_inv := ConnectedComponents.surjective_coe.forall.2 fun y ↦ by
    obtain ⟨x, rfl⟩ | ⟨i, v, rfl⟩ := exists_retainedInclusion_or_capInclusion p y
    · simp
    · let w : sphere (0 : E) 1 := spherePoint
      rw [Continuous.connectedComponentsLift_apply_coe, componentLabel_capInclusion p i v w,
        Continuous.connectedComponentsMap_mk, retainedInclusion_boundary_eq_capInclusion]
      exact cap_component_eq p i _ _
  continuous_toFun :=
    (isClosedEmbedding_retainedInclusion p).continuous.connectedComponentsMap_continuous
  continuous_invFun := (componentLabel p).continuous.connectedComponentsLift_continuous

/-- The component of a retained point maps to the component of its image in the capped space. -/
@[simp] theorem connectedComponentsHomeomorph_mk (x : M) :
    connectedComponentsHomeomorph p (ConnectedComponents.mk x) =
      ConnectedComponents.mk (retainedInclusion p x) := by
  unfold connectedComponentsHomeomorph
  exact Continuous.connectedComponentsMap_mk (isClosedEmbedding_retainedInclusion p).continuous x

/-- The inverse on the component of a capped point computes its retained label. -/
@[simp] theorem connectedComponentsHomeomorph_symm_mk (y : Capped p) :
    (connectedComponentsHomeomorph p).symm (ConnectedComponents.mk y) = componentLabel p y := by
  unfold connectedComponentsHomeomorph
  exact Continuous.connectedComponentsLift_apply_coe (componentLabel p).continuous y

/-- Retained points lie in the same capped component exactly when they lie in the same
component of the retained manifold. -/
@[simp↓] theorem retainedInclusion_mem_connectedComponent_iff (x y : M) :
    retainedInclusion p y ∈ connectedComponent (retainedInclusion p x) ↔
      y ∈ connectedComponent x := by
  rw [← ConnectedComponents.coe_eq_coe', ← ConnectedComponents.coe_eq_coe']
  rw [← connectedComponentsHomeomorph_mk, ← connectedComponentsHomeomorph_mk,
    (connectedComponentsHomeomorph p).injective.eq_iff]

/-- The points of the retained manifold in a capped component form the original component. -/
@[simp↓] theorem preimage_retainedInclusion_connectedComponent (x : M) :
    retainedInclusion p ⁻¹' connectedComponent (retainedInclusion p x) = connectedComponent x := by
  ext y
  exact retainedInclusion_mem_connectedComponent_iff p x y

/-- A cap belongs to the capped component of `x` exactly when its attaching sphere does. -/
theorem capInclusion_mem_connectedComponent_iff (x : M) (i : ι) (v : closedBall (0 : E) 1)
    (w : sphere (0 : E) 1) :
    capInclusion p i v ∈ connectedComponent (retainedInclusion p x) ↔
      (p ⟨i, w⟩).val ∈ connectedComponent x := by
  rw [← connectedComponents_preimage_singleton (x := retainedInclusion p x),
    ← connectedComponents_preimage_singleton (x := x)]
  simp only [mem_preimage, mem_singleton_iff,
    ← (connectedComponentsHomeomorph p).symm.injective.eq_iff (a := ConnectedComponents.mk
      (capInclusion p i v)) (b := ConnectedComponents.mk (retainedInclusion p x)),
    connectedComponentsHomeomorph_symm_mk, componentLabel_capInclusion p i v w,
    componentLabel_retainedInclusion]

/-- A capped component consists of its retained component and the caps attached to it. -/
theorem connectedComponent_retainedInclusion (x : M) :
    connectedComponent (retainedInclusion p x) =
      retainedInclusion p '' connectedComponent x ∪
        ⋃ (i : ι) (_ : ∃ w : sphere (0 : E) 1, (p ⟨i, w⟩).val ∈ connectedComponent x),
          range (capInclusion p i) := by
  ext y
  simp only [mem_union, mem_image, mem_iUnion, mem_range]
  constructor
  · intro hy
    obtain ⟨a, rfl⟩ | ⟨i, v, rfl⟩ := exists_retainedInclusion_or_capInclusion p y
    · exact Or.inl ⟨a, (retainedInclusion_mem_connectedComponent_iff p x a).1 hy, rfl⟩
    · let w : sphere (0 : E) 1 := spherePoint
      exact Or.inr ⟨i, ⟨w, (capInclusion_mem_connectedComponent_iff p x i v w).1 hy⟩, v, rfl⟩
  · rintro (⟨a, ha, rfl⟩ | ⟨i, ⟨w, hw⟩, v, rfl⟩)
    · exact (retainedInclusion_mem_connectedComponent_iff p x a).2 ha
    · exact (capInclusion_mem_connectedComponent_iff p x i v w).2 hw

end TauCeti.CapAttachment
