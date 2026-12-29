/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Topology.Category.TopCat.OpenEmbedding
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Topology.Category.TopCat.DisjointOpens
import TauCeti.Topology.Category.TopCat.Normal
import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Topology.Connected.Clopen

/-!
# Gluing two bordered manifolds along their boundaries

`TauCeti.BoundaryPushout e` is the topological pushout of two manifolds `M` and `N` modelled on
`EuclideanHalfSpace (n + 1)` along a homeomorphism `e : ∂M ≃ₜ ∂N` of their boundaries. The two
pieces meet exactly along the seam, the image of the identified boundaries, and each interior
embeds as an open subset disjoint from the other piece.

Each piece embeds as a closed subspace, because boundaries are closed. So the pushout is Hausdorff,
compact or second countable exactly when both pieces are, and it is connected when both pieces are
connected and the boundaries are nonempty: these are the properties a closed manifold glued from
two compact manifolds with boundary needs.

The pushout is symmetric and natural: exchanging the pieces identifies `M ∪_e N` with
`N ∪_{e⁻¹} M`, and homeomorphisms of the pieces compatible with the boundary identifications
induce a homeomorphism of the pushouts. These are the underlying maps of the corresponding
diffeomorphisms of glued smooth manifolds.

## Main definitions

* `TauCeti.BoundaryPushout.swap`: the homeomorphism `M ∪_e N ≃ N ∪_{e⁻¹} M` exchanging the pieces.
* `TauCeti.BoundaryPushout.congr`: the homeomorphism `M ∪_e N ≃ M' ∪_{e'} N'` induced by
  homeomorphisms `M ≃ M'` and `N ≃ N'` compatible with `e` and `e'`.

## Main results

* `TauCeti.BoundaryPushout.inl_boundary_eq_inr`: the two piece inclusions agree on identified
  boundary points.
* `TauCeti.BoundaryPushout.isOpenEmbedding_inl_interior` and
  `TauCeti.BoundaryPushout.isOpenEmbedding_inr_interior`: each interior is an open embedding.
* `TauCeti.BoundaryPushout.range_inl_inter_range_inr`: the two pieces meet along the seam.
* `TauCeti.BoundaryPushout.compl_seam_eq_union_interiors`: the complement of the seam is the
  union of the two open interiors.
* `TauCeti.BoundaryPushout.isClosedEmbedding_inl` and
  `TauCeti.BoundaryPushout.isClosedEmbedding_inr`: each piece is a closed embedding.
* `TauCeti.BoundaryPushout.image_inl_connectedComponent_of_disjoint_boundary` and
  `TauCeti.BoundaryPushout.image_inr_connectedComponent_of_disjoint_boundary`: a component
  disjoint from the boundary of its piece maps onto a component of the pushout.
* `TauCeti.BoundaryPushout.t2Space_iff`, `TauCeti.BoundaryPushout.compactSpace_iff` and
  `TauCeti.BoundaryPushout.secondCountableTopology_iff`: the pushout is Hausdorff, compact or
  second countable exactly when both pieces are; the corresponding instances are registered.
* `TauCeti.BoundaryPushout.range_inl_union_range_inr`, `TauCeti.BoundaryPushout.inl_eq_inr_iff`:
  the two pieces cover the pushout, and a point of one equals a point of the other exactly when
  they are identified along the seam.
* `TauCeti.BoundaryPushout.ind`: a property holds on the pushout when it holds on the two pieces.
* The `IsEmpty` instance: gluing empty pieces gives an empty space.
* The `ConnectedSpace` instance: gluing connected pieces along nonempty boundaries gives a
  connected space.
-/

public noncomputable section

open CategoryTheory Limits Set Topology
open scoped Manifold

namespace TauCeti

universe u

namespace BoundaryPushout

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]

/-- The first attaching map for a pushout of two bordered manifolds along their boundaries. -/
def seamInl (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] :
    TopCat.of ((𝓡∂ (n + 1)).boundary M) ⟶ TopCat.of M :=
  TopCat.ofHom (ContinuousMap.subtypeVal _)

/-- The second attaching map applies the prescribed seam identification before inclusion. -/
def seamInr (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N)) :
    TopCat.of ((𝓡∂ (n + 1)).boundary M) ⟶ TopCat.of N :=
  TopCat.ofHom ⟨Subtype.val ∘ e, continuous_subtypeVal.comp e.continuous⟩

/-- The continuous first attaching map is the boundary inclusion. -/
theorem coe_seamInl : ⇑(seamInl (n := n) M) = Subtype.val := (rfl)

/-- The continuous second attaching map is the boundary inclusion after the seam identification. -/
theorem coe_seamInr (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N)) :
    ⇑(seamInr e) = Subtype.val ∘ e := (rfl)

/-- The first attaching map includes a boundary point in its original piece. -/
@[simp] theorem seamInl_apply (x : (𝓡∂ (n + 1)).boundary M) :
    seamInl M x = (x : M) :=
  congrFun coe_seamInl x

/-- The second attaching map includes the identified boundary point in its original piece. -/
@[simp] theorem seamInr_apply (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N))
    (x : (𝓡∂ (n + 1)).boundary M) : seamInr e x = (e x : N) :=
  congrFun (coe_seamInr e) x

/-- The range of the first attaching map is the original first boundary. -/
theorem range_seamInl : range (seamInl (n := n) M) = (𝓡∂ (n + 1)).boundary M := by
  rw [coe_seamInl, Subtype.range_val]

/-- The range of the second attaching map is the entire original second boundary. -/
theorem range_seamInr (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N)) :
    range (seamInr e) = (𝓡∂ (n + 1)).boundary N := by
  rw [coe_seamInr, range_comp, e.surjective.range_eq, image_univ, Subtype.range_val]

end BoundaryPushout

/-- The topological pushout of two bordered manifolds along a prescribed boundary identification. -/
abbrev BoundaryPushout {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
    (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N)) : TopCat :=
  pushout (BoundaryPushout.seamInl (n := n) M) (BoundaryPushout.seamInr e)

namespace BoundaryPushout

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  (e : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary N))

/-- The two actual piece inclusions agree on boundary points identified by the seam map. -/
theorem inl_boundary_eq_inr (x : (𝓡∂ (n + 1)).boundary M) :
    pushout.inl (seamInl M) (seamInr e) (x : M) =
      pushout.inr (seamInl M) (seamInr e) (e x : N) := by
  calc
    _ = pushout.inl (seamInl M) (seamInr e) (seamInl M x) :=
      congrArg (pushout.inl (seamInl M) (seamInr e)) (seamInl_apply x).symm
    _ = pushout.inr (seamInl M) (seamInr e) (seamInr e x) :=
      (IsPushout.of_hasPushout (seamInl M) (seamInr e)).w_apply x
    _ = _ := congrArg (pushout.inr (seamInl M) (seamInr e)) (seamInr_apply e x)

/-- The complement of the first attaching range is the first interior. -/
theorem compl_range_seamInl :
    (range (seamInl (n := n) M))ᶜ = (𝓡∂ (n + 1)).interior M := by
  rw [range_seamInl, ModelWithCorners.compl_boundary]

/-- The complement of the second attaching range is the second interior. -/
theorem compl_range_seamInr :
    (range (seamInr e))ᶜ = (𝓡∂ (n + 1)).interior N := by
  rw [range_seamInr, ModelWithCorners.compl_boundary]

/-- The inclusion of the first interior is an open embedding into the boundary pushout. -/
theorem isOpenEmbedding_inl_interior :
    IsOpenEmbedding (((𝓡∂ (n + 1)).interior M).domRestrict
      (pushout.inl (seamInl M) (seamInr e))) := by
  have hc : IsClosed (range (seamInl (n := n) M)) := by
    rw [range_seamInl]
    exact (𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M
  rw [← compl_range_seamInl]
  exact TauCeti.TopCat.isOpenEmbedding_domRestrict_compl_range_of_isPushout
      (IsPushout.of_hasPushout (seamInl M) (seamInr e)).flip hc

/-- The inclusion of the second interior is an open embedding into the boundary pushout. -/
theorem isOpenEmbedding_inr_interior :
    IsOpenEmbedding (((𝓡∂ (n + 1)).interior N).domRestrict
      (pushout.inr (seamInl M) (seamInr e))) := by
  have hc : IsClosed (range (seamInr e)) := by
    rw [range_seamInr]
    exact (𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional N
  rw [← compl_range_seamInr e]
  exact TauCeti.TopCat.isOpenEmbedding_domRestrict_compl_range_of_isPushout
      (IsPushout.of_hasPushout (seamInl M) (seamInr e)) hc

/-- The first attaching map is the inclusion of the closed boundary, a closed embedding. -/
theorem isClosedEmbedding_seamInl : IsClosedEmbedding (seamInl (n := n) M) := by
  rw [coe_seamInl]
  exact ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M).isClosedEmbedding_subtypeVal

/-- The second attaching map is the seam identification followed by the inclusion of the closed
boundary, a closed embedding. -/
theorem isClosedEmbedding_seamInr : IsClosedEmbedding (seamInr e) := by
  rw [coe_seamInr]
  exact ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional N).isClosedEmbedding_subtypeVal.comp
    e.isClosedEmbedding

/-- The first piece embeds in the boundary pushout as a closed subspace. -/
theorem isClosedEmbedding_inl : IsClosedEmbedding (pushout.inl (seamInl M) (seamInr e)) :=
  TauCeti.TopCat.isClosedEmbedding_of_isPushout (IsPushout.of_hasPushout _ _)
    (isClosedEmbedding_seamInr e)

/-- The second piece embeds in the boundary pushout as a closed subspace. -/
theorem isClosedEmbedding_inr : IsClosedEmbedding (pushout.inr (seamInl M) (seamInr e)) :=
  TauCeti.TopCat.isClosedEmbedding_of_isPushout (IsPushout.of_hasPushout _ _).flip
    isClosedEmbedding_seamInl

/-- A component of the first piece disjoint from its boundary maps onto a whole component of
the boundary pushout. -/
theorem image_inl_connectedComponent_of_disjoint_boundary (x : M)
    (h : Disjoint (connectedComponent x) ((𝓡∂ (n + 1)).boundary M)) :
    pushout.inl (seamInl M) (seamInr e) '' connectedComponent x =
      connectedComponent (pushout.inl (seamInl M) (seamInr e) x) := by
  let := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (n + 1)) M
  have hi := isClosedEmbedding_inl e
  refine hi.isClosedMap.image_connectedComponent_of_subset hi.continuous
    (isOpenEmbedding_inl_interior e).isOpenMap x isOpen_connectedComponent ?_
  rw [← ModelWithCorners.compl_boundary]
  exact fun _ hx ↦ Set.disjoint_left.1 h hx

/-- A component of the second piece disjoint from its boundary maps onto a whole component of
the boundary pushout. -/
theorem image_inr_connectedComponent_of_disjoint_boundary (y : N)
    (h : Disjoint (connectedComponent y) ((𝓡∂ (n + 1)).boundary N)) :
    pushout.inr (seamInl M) (seamInr e) '' connectedComponent y =
      connectedComponent (pushout.inr (seamInl M) (seamInr e) y) := by
  let := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (n + 1)) N
  have hi := isClosedEmbedding_inr e
  refine hi.isClosedMap.image_connectedComponent_of_subset hi.continuous
    (isOpenEmbedding_inr_interior e).isOpenMap y isOpen_connectedComponent ?_
  rw [← ModelWithCorners.compl_boundary]
  exact fun _ hy ↦ Set.disjoint_left.1 h hy

/-- A boundary pushout is `T₁` because its charted pieces are locally Hausdorff. -/
instance : T1Space (BoundaryPushout e) := by
  let : T1Space M := (𝓡∂ (n + 1)).t1Space M
  let : T1Space N := (𝓡∂ (n + 1)).t1Space N
  exact TauCeti.TopCat.t1Space_of_isPushout (IsPushout.of_hasPushout _ _)
    (isClosedEmbedding_seamInr e)

/-- Gluing two Hausdorff manifolds along their boundaries gives a Hausdorff space. -/
instance [T2Space M] [T2Space N] : T2Space (BoundaryPushout e) :=
  TauCeti.TopCat.t2Space_of_isPushout_of_isClosedEmbedding (IsPushout.of_hasPushout _ _)
    isClosedEmbedding_seamInl (isClosedEmbedding_seamInr e)

/-- The boundary pushout is Hausdorff exactly when both pieces are. -/
theorem t2Space_iff : T2Space (BoundaryPushout e) ↔ T2Space M ∧ T2Space N :=
  ⟨fun _ ↦ ⟨(isClosedEmbedding_inl e).isEmbedding.t2Space,
    (isClosedEmbedding_inr e).isEmbedding.t2Space⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Gluing two compact manifolds along their boundaries gives a compact space. -/
instance [CompactSpace M] [CompactSpace N] : CompactSpace (BoundaryPushout e) :=
  TauCeti.TopCat.compactSpace_of_isPushout (IsPushout.of_hasPushout _ _)

/-- The boundary pushout is compact exactly when both pieces are. -/
theorem compactSpace_iff : CompactSpace (BoundaryPushout e) ↔ CompactSpace M ∧ CompactSpace N :=
  ⟨fun _ ↦ ⟨(isClosedEmbedding_inl e).compactSpace, (isClosedEmbedding_inr e).compactSpace⟩,
    fun ⟨_, _⟩ ↦ inferInstance⟩

/-- Gluing two second-countable manifolds along their boundaries gives a second-countable
space. -/
instance [SecondCountableTopology M] [SecondCountableTopology N] :
    SecondCountableTopology (BoundaryPushout e) :=
  TauCeti.TopCat.secondCountableTopology_of_isPushout (IsPushout.of_hasPushout _ _)
    isClosedEmbedding_seamInl (isClosedEmbedding_seamInr e)

/-- The boundary pushout is second countable exactly when both pieces are. -/
theorem secondCountableTopology_iff :
    SecondCountableTopology (BoundaryPushout e) ↔
      SecondCountableTopology M ∧ SecondCountableTopology N :=
  ⟨fun _ ↦ ⟨(isClosedEmbedding_inl e).isEmbedding.secondCountableTopology,
    (isClosedEmbedding_inr e).isEmbedding.secondCountableTopology⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

/-- The two pieces cover the boundary pushout. -/
theorem range_inl_union_range_inr :
    range (pushout.inl (seamInl M) (seamInr e)) ∪ range (pushout.inr (seamInl M) (seamInr e)) =
      univ :=
  TauCeti.TopCat.range_union_range_of_isPushout (IsPushout.of_hasPushout (seamInl M) (seamInr e))

/-- Every point of the boundary pushout comes from the first or from the second piece. -/
@[elab_as_elim, induction_eliminator]
theorem ind {P : BoundaryPushout e → Prop} (hl : ∀ x, P (pushout.inl (seamInl M) (seamInr e) x))
    (hr : ∀ y, P (pushout.inr (seamInl M) (seamInr e) y)) (z : BoundaryPushout e) : P z := by
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := (range_inl_union_range_inr e).symm ▸ mem_univ z
  exacts [hl x, hr y]

/-- A point of the first piece equals a point of the second piece exactly when the first point
lies on the boundary of `M` and the seam map `e` sends it to the second point. -/
theorem inl_eq_inr_iff {x : M} {y : N} :
    pushout.inl (seamInl M) (seamInr e) x = pushout.inr (seamInl M) (seamInr e) y ↔
      ∃ h : x ∈ (𝓡∂ (n + 1)).boundary M, (e ⟨x, h⟩ : N) = y := by
  rw [TauCeti.TopCat.inl_eq_inr_iff_of_isPushout (IsPushout.of_hasPushout (seamInl M) (seamInr e))
    isClosedEmbedding_seamInl.injective]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [seamInl_apply] at hz
    subst hz
    exact ⟨z.property, (seamInr_apply e z).symm⟩
  · rintro ⟨h, rfl⟩
    exact ⟨⟨x, h⟩, seamInl_apply _, seamInr_apply e _⟩

/-- Gluing two empty manifolds gives an empty space. -/
instance [IsEmpty M] [IsEmpty N] : IsEmpty (BoundaryPushout e) := by
  refine ⟨fun z ↦ ?_⟩
  induction z with
  | hl x => exact IsEmpty.false x
  | hr y => exact IsEmpty.false y

/-- Gluing two connected manifolds along nonempty boundaries gives a connected space. -/
instance [Nonempty ((𝓡∂ (n + 1)).boundary M)] [PreconnectedSpace M] [PreconnectedSpace N] :
    ConnectedSpace (BoundaryPushout e) :=
  TauCeti.TopCat.connectedSpace_of_isPushout (IsPushout.of_hasPushout (seamInl M) (seamInr e))

/-- The first interior is precisely the complement of the image of the entire second piece. -/
theorem image_inl_interior :
    pushout.inl (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior M =
      (range (pushout.inr (seamInl M) (seamInr e)))ᶜ := by
  rw [← compl_range_seamInl]
  exact TauCeti.TopCat.image_compl_range_of_isPushout
      (IsPushout.of_hasPushout (seamInl M) (seamInr e)).flip

/-- The second interior is precisely the complement of the image of the entire first piece. -/
theorem image_inr_interior :
    pushout.inr (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior N =
      (range (pushout.inl (seamInl M) (seamInr e)))ᶜ := by
  rw [← compl_range_seamInr e]
  exact TauCeti.TopCat.image_compl_range_of_isPushout
    (IsPushout.of_hasPushout (seamInl M) (seamInr e))

private theorem comp_inl_seamInl :
    ⇑(pushout.inl (seamInl M) (seamInr e)) ∘ seamInl M =
      (fun x : (𝓡∂ (n + 1)).boundary M ↦ pushout.inl (seamInl M) (seamInr e) (x : M)) := by
  funext x
  rw [Function.comp_apply, seamInl_apply]

/-- The two pieces meet exactly along the image of the identified boundaries. -/
theorem range_inl_inter_range_inr :
    range (pushout.inl (seamInl M) (seamInr e)) ∩ range (pushout.inr (seamInl M) (seamInr e)) =
      range (fun x : (𝓡∂ (n + 1)).boundary M ↦ pushout.inl (seamInl M) (seamInr e) (x : M)) := by
  rw [← comp_inl_seamInl e]
  exact TauCeti.TopCat.range_inter_range_of_isPushout
    (IsPushout.of_hasPushout (seamInl M) (seamInr e)).flip

/-- The two interior images are disjoint in the boundary pushout. -/
theorem disjoint_image_inl_interior_image_inr_interior :
    Disjoint
      (pushout.inl (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior M)
      (pushout.inr (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior N) := by
  rw [← compl_range_seamInl, ← compl_range_seamInr e]
  exact TauCeti.TopCat.disjoint_images_compl_ranges_of_isPushout
    (IsPushout.of_hasPushout (seamInl M) (seamInr e)).flip

/-- The complement of the seam is the union of the two open interiors. -/
theorem compl_seam_eq_union_interiors :
    (range (fun x : (𝓡∂ (n + 1)).boundary M ↦ pushout.inl (seamInl M) (seamInr e) (x : M)))ᶜ =
      (pushout.inl (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior M) ∪
        (pushout.inr (seamInl M) (seamInr e) '' (𝓡∂ (n + 1)).interior N) := by
  rw [← comp_inl_seamInl e, ← compl_range_seamInl, ← compl_range_seamInr e]
  exact TauCeti.TopCat.compl_range_comp_eq_union_image_compl_ranges_of_isPushout
    (IsPushout.of_hasPushout (seamInl M) (seamInr e)).flip

/-! ### Homeomorphisms between boundary pushouts -/

section Symmetry

variable {e' : ((𝓡∂ (n + 1)).boundary N) ≃ₜ ((𝓡∂ (n + 1)).boundary M)}

/-- Exchange the two pieces of a boundary pushout, as a map to the gluing along an inverse
identification: the symmetry of the pushout followed by the map of spans that applies `e` to the
common boundary. -/
private def swapHom (h : ∀ x, e' (e x) = x) : BoundaryPushout e ⟶ BoundaryPushout e' :=
  (pushoutSymmetry (seamInl M) (seamInr e)).hom ≫
    pushout.map (seamInr e) (seamInl M) (seamInl N) (seamInr e') (𝟙 _) (𝟙 _)
      (TopCat.isoOfHomeo e).hom (by ext; rfl) (by ext x; exact congrArg Subtype.val (h x))

private theorem swapHom_inl (h : ∀ x, e' (e x) = x) (x : M) :
    swapHom e h (pushout.inl (seamInl M) (seamInr e) x) =
      pushout.inr (seamInl N) (seamInr e') x := by
  rw [← ConcreteCategory.comp_apply]
  simp [swapHom]

private theorem swapHom_inr (h : ∀ x, e' (e x) = x) (y : N) :
    swapHom e h (pushout.inr (seamInl M) (seamInr e) y) =
      pushout.inl (seamInl N) (seamInr e') y := by
  rw [← ConcreteCategory.comp_apply]
  simp [swapHom]

private instance isIso_swapHom (h : ∀ x, e' (e x) = x) : IsIso (swapHom e h) := by
  unfold swapHom; infer_instance

/-- **Gluing along the boundary is symmetric.** Exchanging the two pieces identifies the gluing of
`M` to `N` along `e` with the gluing of `N` to `M` along the inverse `e'` of `e`. The inverse is
an argument equal to `e.symm`, so that it can be given in whichever form a smooth structure on the
gluing is stated for, such as `Diffeomorph.toHomeomorph` of an inverse diffeomorphism. -/
def swap (h : e' = e.symm) : BoundaryPushout e ≃ₜ BoundaryPushout e' :=
  TopCat.homeoOfIso (asIso (swapHom e (h ▸ e.symm_apply_apply)))

/-- Exchanging the pieces sends the first piece to the second piece. -/
@[simp]
theorem swap_inl (h : e' = e.symm) (x : M) :
    swap e h (pushout.inl (seamInl M) (seamInr e) x) = pushout.inr (seamInl N) (seamInr e') x :=
  swapHom_inl e (h ▸ e.symm_apply_apply) x

/-- Exchanging the pieces sends the second piece to the first piece. -/
@[simp]
theorem swap_inr (h : e' = e.symm) (y : N) :
    swap e h (pushout.inr (seamInl M) (seamInr e) y) = pushout.inl (seamInl N) (seamInr e') y :=
  swapHom_inr e (h ▸ e.symm_apply_apply) y

/-- Exchanging the pieces back is exchanging the pieces of the other gluing. -/
@[simp]
theorem swap_symm (h : e' = e.symm) :
    (swap e h).symm = swap e' (by rw [h, Homeomorph.symm_symm]) :=
  -- `(swap e h).symm` applies `inv (swapHom e _)` by definition of `TopCat.homeoOfIso` and `asIso`.
  Homeomorph.ext <| ConcreteCategory.congr_hom <|
    IsIso.inv_eq_of_hom_inv_id (g := swapHom e' (h ▸ e.apply_symm_apply)) <| by
      ext <;> simp [swapHom]

end Symmetry

section Congr

variable {M' N' : Type u} [TopologicalSpace M'] [TopologicalSpace N']
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) N']
  {e' : ((𝓡∂ (n + 1)).boundary M') ≃ₜ ((𝓡∂ (n + 1)).boundary N')}
  (φ : M ≃ₜ M') (ψ : N ≃ₜ N') (α : ((𝓡∂ (n + 1)).boundary M) ≃ₜ ((𝓡∂ (n + 1)).boundary M'))

/-- The map of boundary pushouts induced by maps of the pieces that are compatible with the
identifications of the boundaries. -/
private def congrHom (hα : ∀ x, (α x : M') = φ x) (he : ∀ x, (e' (α x) : N') = ψ (e x)) :
    BoundaryPushout e ⟶ BoundaryPushout e' :=
  pushout.map (seamInl M) (seamInr e) (seamInl M') (seamInr e') (TopCat.isoOfHomeo φ).hom
    (TopCat.isoOfHomeo ψ).hom (TopCat.isoOfHomeo α).hom (by ext x; exact hα x)
    (by ext x; exact he x)

private theorem congrHom_inl (hα : ∀ x, (α x : M') = φ x) (he : ∀ x, (e' (α x) : N') = ψ (e x))
    (x : M) :
    congrHom e φ ψ α hα he (pushout.inl (seamInl M) (seamInr e) x) =
      pushout.inl (seamInl M') (seamInr e') (φ x) := by
  simp [congrHom]

private theorem congrHom_inr (hα : ∀ x, (α x : M') = φ x) (he : ∀ x, (e' (α x) : N') = ψ (e x))
    (y : N) :
    congrHom e φ ψ α hα he (pushout.inr (seamInl M) (seamInr e) y) =
      pushout.inr (seamInl M') (seamInr e') (ψ y) := by
  simp [congrHom]

variable {φ α} in
/-- The inverse of a homeomorphism restricting to `α` on the boundary restricts to `α.symm`. -/
theorem symm_compat_left (hα : ∀ x, (α x : M') = φ x) (x : (𝓡∂ (n + 1)).boundary M') :
    (α.symm x : M) = φ.symm x := by
  rw [φ.eq_symm_apply, ← hα, Homeomorph.apply_symm_apply]

variable {e ψ α} in
/-- The inverses of homeomorphisms compatible with the identifications are compatible. -/
theorem symm_compat_right (he : ∀ x, (e' (α x) : N') = ψ (e x))
    (x : (𝓡∂ (n + 1)).boundary M') : (e (α.symm x) : N) = ψ.symm (e' x) := by
  rw [ψ.eq_symm_apply, ← he, Homeomorph.apply_symm_apply]

private instance isIso_congrHom (hα : ∀ x, (α x : M') = φ x)
    (he : ∀ x, (e' (α x) : N') = ψ (e x)) : IsIso (congrHom e φ ψ α hα he) := by
  unfold congrHom; infer_instance

/-- **Naturality of gluing along the boundary.** Homeomorphisms `φ : M ≃ M'` and `ψ : N ≃ N'`
that restrict on the boundaries to `α : ∂M ≃ ∂M'` and to `e' ∘ α ∘ e⁻¹ : ∂N ≃ ∂N'` induce a
homeomorphism `M ∪_e N ≃ M' ∪_e' N'`. -/
def congr (hα : ∀ x, (α x : M') = φ x) (he : ∀ x, (e' (α x) : N') = ψ (e x)) :
    BoundaryPushout e ≃ₜ BoundaryPushout e' :=
  TopCat.homeoOfIso (asIso (congrHom e φ ψ α hα he))

/-- The homeomorphism induced on boundary pushouts is `φ` on the first piece. -/
@[simp]
theorem congr_inl (hα : ∀ x, (α x : M') = φ x) (he : ∀ x, (e' (α x) : N') = ψ (e x)) (x : M) :
    congr e φ ψ α hα he (pushout.inl (seamInl M) (seamInr e) x) =
      pushout.inl (seamInl M') (seamInr e') (φ x) :=
  congrHom_inl e φ ψ α hα he x

/-- The homeomorphism induced on boundary pushouts is `ψ` on the second piece. -/
@[simp]
theorem congr_inr (hα : ∀ x, (α x : M') = φ x) (he : ∀ x, (e' (α x) : N') = ψ (e x)) (y : N) :
    congr e φ ψ α hα he (pushout.inr (seamInl M) (seamInr e) y) =
      pushout.inr (seamInl M') (seamInr e') (ψ y) :=
  congrHom_inr e φ ψ α hα he y

/-- The inverse of the homeomorphism induced on boundary pushouts is induced by the inverses. -/
@[simp]
theorem congr_symm (hα : ∀ x, (α x : M') = φ x) (he : ∀ x, (e' (α x) : N') = ψ (e x)) :
    (congr e φ ψ α hα he).symm =
      congr e' φ.symm ψ.symm α.symm (symm_compat_left hα) (symm_compat_right he) :=
  -- `(congr e φ ψ α hα he).symm` applies `inv (congrHom e φ ψ α hα he)` by definition.
  Homeomorph.ext <| ConcreteCategory.congr_hom <| IsIso.inv_eq_of_hom_inv_id
    (g := congrHom e' φ.symm ψ.symm α.symm (symm_compat_left hα) (symm_compat_right he)) <| by
      ext <;> simp [congrHom]

end Congr

end BoundaryPushout

end TauCeti
