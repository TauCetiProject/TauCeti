/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.Closeds
public import TauCeti.Geometry.Manifold.Boundary.Retain
public import TauCeti.Topology.Category.TopCat.Pushout
import TauCeti.Geometry.Manifold.Boundary.Invariance
import TauCeti.Topology.Category.TopCat.ClosedEmbedding
import TauCeti.Topology.Category.TopCat.DisjointOpens
import TauCeti.Topology.Category.TopCat.OpenEmbedding
import TauCeti.Topology.Sets.Clopens

/-!
# Gluing two manifolds along unions of boundary components

Let `M` and `N` be manifolds modelled on the half-space `𝓡∂ (n + 1)`, and let `A ⊆ ∂M` and
`B ⊆ ∂N` be clopen subsets of the boundaries, that is, unions of boundary components. For
a homeomorphism `e : A ≃ₜ B`, this file constructs the glued space `M ∪_e N`, the quotient of
`M ⊔ N` by `a ∼ e a` for `a ∈ A`, as a pushout in `TopCat`.

The case `A = ∂M`, `B = ∂N` is the space `TauCeti.BoundaryPushout`. The smooth structure on
`M ∪_e N` is constructed in `TauCeti.Geometry.Manifold.Gluing.Boundary.Components`.

## Main definitions

* `TauCeti.ComponentPushout`: the space `M ∪_e N`.
* `TauCeti.ComponentPushout.inl`, `TauCeti.ComponentPushout.inr`: the inclusions of the pieces.
* `TauCeti.ComponentPushout.attachInl`, `TauCeti.ComponentPushout.attachInr`: the attaching maps
  `A → M` and `A → N`.
* `TauCeti.ComponentPushout.desc`: the continuous map out of `M ∪_e N` given by compatible maps of
  the pieces.

## Main results

* `TauCeti.ComponentPushout.isPushout`: the inclusions of the pieces and the attaching maps form a
  pushout square in `TopCat`.
* `TauCeti.ComponentPushout.isClosedEmbedding_inl`,
  `TauCeti.ComponentPushout.isClosedEmbedding_inr`: the pieces are closed subspaces.
* `TauCeti.ComponentPushout.inl_eq_inr_iff`: the pieces meet exactly in the seam `A ≅ B`.
* `TauCeti.ComponentPushout.isOpenEmbedding_inl_retainBoundary_compl`,
  `TauCeti.ComponentPushout.isOpenEmbedding_inr_retainBoundary_compl`: the complements of `A` in `M`
  and of `B` in `N` are open subspaces.
* `TauCeti.ComponentPushout.hom_ext`: a continuous map out of `M ∪_e N` is determined by its
  restrictions to the pieces.
* `TauCeti.ComponentPushout.isOpen_iff`: a set is open exactly when its preimages in the
  pieces are open.
* `M ∪_e N` is Hausdorff, compact or second countable when both pieces are, and connected when both
  pieces are connected and `A` is nonempty.
-/

public noncomputable section

open CategoryTheory Limits Set Topology TopologicalSpace
open scoped Manifold

namespace TauCeti

universe u

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]

namespace ComponentPushout

variable {A : Clopens ((𝓡∂ (n + 1)).boundary M)} {B : Clopens ((𝓡∂ (n + 1)).boundary N)}

variable (A) in
/-- The first attaching map `A → M`: the inclusion of a part of the boundary. -/
def attachInl : TopCat.of A.toOpens ⟶ TopCat.of M :=
  TopCat.ofHom ⟨fun a ↦ ((a : (𝓡∂ (n + 1)).boundary M) : M),
    continuous_subtypeVal.comp continuous_subtypeVal⟩

/-- The second attaching map `A → N`: the identification `e : A ≃ₜ B` followed by the inclusion of
`B`. -/
def attachInr (e : A.toOpens ≃ₜ B.toOpens) : TopCat.of A.toOpens ⟶ TopCat.of N :=
  TopCat.ofHom ⟨fun a ↦ ((e a : (𝓡∂ (n + 1)).boundary N) : N),
    (continuous_subtypeVal.comp continuous_subtypeVal).comp e.continuous⟩

/-- The first attaching map includes a point of `A` in `M`. -/
@[simp]
theorem attachInl_apply (a : A.toOpens) :
    attachInl A a = ((a : (𝓡∂ (n + 1)).boundary M) : M) :=
  (rfl)

/-- The second attaching map includes the point of `B` identified with a point of `A` in `N`. -/
@[simp]
theorem attachInr_apply (e : A.toOpens ≃ₜ B.toOpens) (a : A.toOpens) :
    attachInr e a = ((e a : (𝓡∂ (n + 1)).boundary N) : N) :=
  (rfl)

private theorem isClosedEmbedding_attachInl : IsClosedEmbedding (attachInl A) :=
  ((𝓡∂ (n + 1)).isClosed_boundary_of_finiteDimensional M).isClosedEmbedding_subtypeVal.comp
    A.isClopen.isClosed.isClosedEmbedding_subtypeVal

private theorem isClosedEmbedding_attachInr (e : A.toOpens ≃ₜ B.toOpens) :
    IsClosedEmbedding (attachInr e) :=
  isClosedEmbedding_attachInl.comp e.isClosedEmbedding

private theorem compl_range_attachInl :
    (range (attachInl A))ᶜ = (retainBoundary Aᶜ.toOpens : Set M) := by
  ext x
  constructor
  · exact fun hx ↦ mem_retainBoundary_iff.2 fun h ↦ Clopens.mem_compl_toOpens_iff.2 fun hA ↦
      hx ⟨⟨⟨x, h⟩, Clopens.mem_toOpens_iff.2 hA⟩, attachInl_apply _⟩
  · rintro hx ⟨a, rfl⟩
    rw [attachInl_apply] at hx
    exact coe_notMem_retainBoundary_compl (Clopens.mem_toOpens_iff.1 a.property) hx

private theorem compl_range_attachInr (e : A.toOpens ≃ₜ B.toOpens) :
    (range (attachInr e))ᶜ = (retainBoundary Bᶜ.toOpens : Set N) := by
  have h : ⇑(attachInr e) = attachInl B ∘ e := funext fun a ↦ by
    rw [attachInr_apply, Function.comp_apply, attachInl_apply]
  rw [← compl_range_attachInl, h, e.surjective.range_comp]

end ComponentPushout

variable {A : Clopens ((𝓡∂ (n + 1)).boundary M)} {B : Clopens ((𝓡∂ (n + 1)).boundary N)}

/-- **Gluing along a part of the boundary.** The space `M ∪_e N` obtained from `M ⊔ N` by
identifying `a ∈ A` with `e a ∈ B`, for clopen subsets `A` of `∂M` and `B` of `∂N` and a
homeomorphism `e : A ≃ₜ B`. -/
def ComponentPushout (e : A.toOpens ≃ₜ B.toOpens) : Type u :=
  ↥(pushout (ComponentPushout.attachInl A) (ComponentPushout.attachInr e))

namespace ComponentPushout

variable (e : A.toOpens ≃ₜ B.toOpens)

instance instTopologicalSpace : TopologicalSpace (ComponentPushout e) :=
  inferInstanceAs (TopologicalSpace ↥(pushout (attachInl A) (attachInr e)))

/-- The inclusion of `M` into `M ∪_e N`. -/
def inl : M → ComponentPushout e :=
  pushout.inl (attachInl A) (attachInr e)

/-- The inclusion of `N` into `M ∪_e N`. -/
def inr : N → ComponentPushout e :=
  pushout.inr (attachInl A) (attachInr e)

/-- The inclusion of `M` into `M ∪_e N` is continuous. -/
theorem continuous_inl : Continuous (inl e) :=
  (pushout.inl (attachInl A) (attachInr e)).hom.continuous

/-- The inclusion of `N` into `M ∪_e N` is continuous. -/
theorem continuous_inr : Continuous (inr e) :=
  (pushout.inr (attachInl A) (attachInr e)).hom.continuous

/-- **The gluing square.** The space `M ∪_e N` is the pushout in `TopCat` of the attaching maps
`A → M` and `A → N`, with the inclusions of `M` and `N`. -/
theorem isPushout :
    IsPushout (attachInl A) (attachInr e)
      (TopCat.ofHom ⟨inl e, continuous_inl e⟩ : TopCat.of M ⟶ TopCat.of (ComponentPushout e))
      (TopCat.ofHom ⟨inr e, continuous_inr e⟩ : TopCat.of N ⟶ TopCat.of (ComponentPushout e)) :=
  .of_hasPushout _ _

/-- `M` is a closed subspace of `M ∪_e N`. -/
theorem isClosedEmbedding_inl : IsClosedEmbedding (inl e) :=
  TopCat.isClosedEmbedding_of_isPushout (isPushout e) (isClosedEmbedding_attachInr e)

/-- `N` is a closed subspace of `M ∪_e N`. -/
theorem isClosedEmbedding_inr : IsClosedEmbedding (inr e) :=
  TopCat.isClosedEmbedding_of_isPushout (isPushout e).flip isClosedEmbedding_attachInl

/-- The two pieces cover `M ∪_e N`. -/
theorem range_inl_union_range_inr : range (inl e) ∪ range (inr e) = univ :=
  TopCat.range_union_range_of_isPushout (isPushout e)

/-- Every point of `M ∪_e N` comes from `M` or from `N`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {P : ComponentPushout e → Prop} (hl : ∀ x, P (inl e x)) (hr : ∀ y, P (inr e y))
    (z : ComponentPushout e) : P z := by
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := (range_inl_union_range_inr e).symm ▸ mem_univ z
  exacts [hl x, hr y]

/-- A point of `M` equals a point of `N` in `M ∪_e N` exactly when it lies in `A` and `e` sends it
to that point. -/
theorem inl_eq_inr_iff {x : M} {y : N} :
    inl e x = inr e y ↔ ∃ a : A.toOpens, ((a : (𝓡∂ (n + 1)).boundary M) : M) = x ∧
      ((e a : (𝓡∂ (n + 1)).boundary N) : N) = y :=
  (TopCat.inl_eq_inr_iff_of_isPushout (isPushout e) isClosedEmbedding_attachInl.injective x y).trans
    <| exists_congr fun a ↦ by rw [attachInl_apply, attachInr_apply]

/-- Points identified by `e` are equal in `M ∪_e N`. -/
theorem inl_eq_inr (a : A.toOpens) :
    inl e ((a : (𝓡∂ (n + 1)).boundary M) : M) = inr e ((e a : (𝓡∂ (n + 1)).boundary N) : N) :=
  (inl_eq_inr_iff e).2 ⟨a, rfl, rfl⟩

/-- The two pieces of `M ∪_e N` meet exactly along the image of `A`. -/
theorem range_inl_inter_range_inr :
    range (inl e) ∩ range (inr e) =
      range fun a : A.toOpens ↦ inl e ((a : (𝓡∂ (n + 1)).boundary M) : M) :=
  (TopCat.range_inter_range_of_isPushout (isPushout e).flip).trans <|
    congrArg range <| funext fun a ↦ congrArg (inl e) (attachInl_apply a)

/-- A point of `M` retained with the complement of `A` is not a point of `N` in `M ∪_e N`. -/
theorem inl_ne_inr_of_mem_retainBoundary_compl {x : M} (hx : x ∈ retainBoundary Aᶜ.toOpens)
    (y : N) : inl e x ≠ inr e y := by
  intro h
  obtain ⟨a, rfl, -⟩ := (inl_eq_inr_iff e).1 h
  exact coe_notMem_retainBoundary_compl (Clopens.mem_toOpens_iff.1 a.property) hx

/-- A point of `N` retained with the complement of `B` is not a point of `M` in `M ∪_e N`. -/
theorem inr_ne_inl_of_mem_retainBoundary_compl {y : N} (hy : y ∈ retainBoundary Bᶜ.toOpens)
    (x : M) : inr e y ≠ inl e x := by
  intro h
  obtain ⟨a, -, rfl⟩ := (inl_eq_inr_iff e).1 h.symm
  exact coe_notMem_retainBoundary_compl (Clopens.mem_toOpens_iff.1 (e a).property) hy

/-- Away from `A`, the manifold `M` is an open subspace of `M ∪_e N`. -/
theorem isOpenEmbedding_inl_retainBoundary_compl :
    IsOpenEmbedding (inl e ∘ (Subtype.val : retainBoundary Aᶜ.toOpens → M)) :=
  (TopCat.isOpenEmbedding_domRestrict_compl_range_of_isPushout (isPushout e).flip
    isClosedEmbedding_attachInl.isClosed_range).comp
      (Homeomorph.setCongr compl_range_attachInl.symm).isOpenEmbedding

/-- Away from `B`, the manifold `N` is an open subspace of `M ∪_e N`. -/
theorem isOpenEmbedding_inr_retainBoundary_compl :
    IsOpenEmbedding (inr e ∘ (Subtype.val : retainBoundary Bᶜ.toOpens → N)) :=
  (TopCat.isOpenEmbedding_domRestrict_compl_range_of_isPushout (isPushout e)
    (isClosedEmbedding_attachInr e).isClosed_range).comp
      (Homeomorph.setCongr (compl_range_attachInr e).symm).isOpenEmbedding

/-- A subset of `M ∪_e N` is open exactly when its preimages in `M` and in `N` are open. -/
theorem isOpen_iff {s : Set (ComponentPushout e)} :
    IsOpen s ↔ IsOpen (inl e ⁻¹' s) ∧ IsOpen (inr e ⁻¹' s) := by
  simp only [← isClosed_compl_iff, ← preimage_compl]
  exact TopCat.isClosed_iff_of_isPushout (isPushout e) sᶜ

section Desc

variable {T : Type*} [TopologicalSpace T]

variable {e} in
/-- Continuous maps out of `M ∪_e N` which agree on `M` and on `N` are equal. -/
@[ext]
theorem hom_ext {F G : C(ComponentPushout e, T)} (hl : ∀ x, F (inl e x) = G (inl e x))
    (hr : ∀ y, F (inr e y) = G (inr e y)) : F = G :=
  (isPushout e).continuousMap_ext hl hr

variable (f : C(M, T)) (g : C(N, T))
  (h : ∀ a : A.toOpens, f ((a : (𝓡∂ (n + 1)).boundary M) : M) =
    g ((e a : (𝓡∂ (n + 1)).boundary N) : N))

/-- Continuous maps of `M` and `N` which agree on the points identified by `e` give a continuous map
out of `M ∪_e N`. -/
def desc : C(ComponentPushout e, T) :=
  (isPushout e).continuousMapDesc f g fun a ↦ by
    rw [attachInl_apply, attachInr_apply]
    exact h a

/-- The descended map is the given map on `M`. -/
@[simp]
theorem desc_inl (x : M) : desc e f g h (inl e x) = f x :=
  (isPushout e).continuousMapDesc_inl f g _ x

/-- The descended map is the given map on `N`. -/
@[simp]
theorem desc_inr (y : N) : desc e f g h (inr e y) = g y :=
  (isPushout e).continuousMapDesc_inr f g _ y

end Desc

/-- Gluing two Hausdorff manifolds along parts of their boundaries gives a Hausdorff space. -/
instance instT2Space [T2Space M] [T2Space N] : T2Space (ComponentPushout e) :=
  TopCat.t2Space_of_isPushout_of_isClosedEmbedding (isPushout e) isClosedEmbedding_attachInl
    (isClosedEmbedding_attachInr e)

/-- Gluing two compact manifolds along parts of their boundaries gives a compact space. -/
instance instCompactSpace [CompactSpace M] [CompactSpace N] : CompactSpace (ComponentPushout e) :=
  TopCat.compactSpace_of_isPushout (isPushout e)

/-- Gluing two second-countable manifolds along parts of their boundaries gives a second-countable
space. -/
instance instSecondCountableTopology [SecondCountableTopology M] [SecondCountableTopology N] :
    SecondCountableTopology (ComponentPushout e) :=
  TopCat.secondCountableTopology_of_isPushout (isPushout e) isClosedEmbedding_attachInl
    (isClosedEmbedding_attachInr e)

/-- Gluing two connected manifolds along nonempty parts of their boundaries gives a connected
space. -/
instance instConnectedSpace [Nonempty A.toOpens] [PreconnectedSpace M] [PreconnectedSpace N] :
    ConnectedSpace (ComponentPushout e) :=
  TopCat.connectedSpace_of_isPushout (isPushout e)

end ComponentPushout

end TauCeti
