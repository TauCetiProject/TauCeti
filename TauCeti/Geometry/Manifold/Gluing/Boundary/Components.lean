/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.ComponentPushout
public import TauCeti.Geometry.Manifold.Boundary.Components
public import TauCeti.Geometry.Manifold.Gluing.Boundary.Basic
import TauCeti.Geometry.Manifold.Gluing.Basic
import TauCeti.Geometry.Manifold.Gluing.Boundary.Diffeomorph
import TauCeti.Geometry.Manifold.Immersion.HalfSpace
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sum
import TauCeti.Geometry.Manifold.ModelTransport.HalfSpace

/-!
# Smooth gluing along some components of the boundary

Let `M` and `N` be `C^k` manifolds modelled on the half-space `𝓡∂ (n + 1)`, let `A ⊆ ∂M` and
`B ⊆ ∂N` be clopen, that is, unions of boundary components, and let `e : A ≃ B` be a `C^k`
diffeomorphism. This file gives the glued space `M ∪_e N` of
`TauCeti.Geometry.Manifold.Boundary.ComponentPushout` the structure of a `C^k` manifold with
boundary, in which `M` and `N` are smoothly embedded and whose boundary is the disjoint union
`(∂M ∖ A) ⊔ (∂N ∖ B)` of the unglued parts.

The construction is reduced to gluing along the whole boundary. The manifold
`TauCeti.retainBoundary A`, obtained from `M` by deleting the boundary points outside `A`, has
boundary `A`. Gluing it to `TauCeti.retainBoundary B` along `e` gives the boundaryless manifold
`TauCeti.BoundaryPushout`, which is an open neighbourhood of the seam in `M ∪_e N`. The atlas of
`M ∪_e N` is glued by `TauCeti.chartedSpaceOfIsOpenEmbedding` from the atlases of three open pieces:
this neighbourhood, with its charts read in the half-space through `TauCeti.HalfSpaceModel`, and the
complements of `A` in `M` and of `B` in `N`.

The smooth structure depends on collars `c` of `A` in `M` and `d` of `B` in `N`, given as smooth
collars of `retainBoundary A` and `retainBoundary B`. A collar of all of `∂M` restricts to one by
`TauCeti.SmoothCollar.retain`, in `TauCeti.Geometry.Manifold.Boundary.Collar.Retain`; it exists for
compact smooth `M` by `TauCeti.nonempty_smoothCollar`.

## Main definitions

* `TauCeti.ComponentPushout.chartedSpace`: the atlas of `M ∪_e N` in the half-space.
* `TauCeti.ComponentPushout.seamCollar`: the cylinder `A × (-1, 1) → M ∪_e N` around the seam.
* `TauCeti.ComponentPushout.boundaryDiffeomorph`: the diffeomorphism from `(∂M ∖ A) ⊔ (∂N ∖ B)` to
  the boundary of `M ∪_e N`.

## Main results

* `TauCeti.ComponentPushout.isManifold`: `M ∪_e N` is a `C^k` manifold with boundary.
* `TauCeti.ComponentPushout.isOpenEmbedding_seamCollar`,
  `TauCeti.ComponentPushout.isLocalDiffeomorph_seamCollar`: the seam has the open bicollar
  `A × (-1, 1)`, which restricts to the collars of `M` and `N`.
* `TauCeti.ComponentPushout.contMDiff_iff`: a map out of `M ∪_e N` is `C^k` exactly when its
  restrictions to `M ∖ A`, to `N ∖ B` and to the bicollar are.
* `TauCeti.ComponentPushout.isSmoothEmbedding_inl`,
  `TauCeti.ComponentPushout.isSmoothEmbedding_inr`: `M` and `N` are smoothly embedded, in dimension
  at least two.
* `TauCeti.ComponentPushout.isInvertible_mfderiv_inl`,
  `TauCeti.ComponentPushout.isInvertible_mfderiv_inr`: the differentials of the inclusions are
  invertible, in every dimension.
* `TauCeti.ComponentPushout.boundary_eq`: the boundary of `M ∪_e N` consists of the unglued parts.

## Implementation notes

The embedding theorems assume `n ≠ 0`, that is, dimension at least two. In dimension one the
inclusion of `M` is not an immersion in the sense of `Manifold.IsImmersion` at a glued point: this
asks for charts in the half-line in which the map is linear, a chart of `M` sends a boundary point
to `0`, and a chart of `M ∪_e N` does not send an interior point there. The inclusions are still
`C^k` closed embeddings with invertible differentials.

## References

* M. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 8, Theorem 2.1.
* J. M. Lee, *Introduction to Smooth Manifolds*, Springer GTM 218, 2nd ed. (2013), Theorem 9.29.
-/

public noncomputable section

open CategoryTheory Filter Limits Set Topology TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

universe u

namespace ComponentPushout

open BoundaryPushout (seamInl seamInr signedDepth depthPos depthNeg)

variable {n : ℕ} {k : ℕ∞ω} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  {A : Clopens ((𝓡∂ (n + 1)).boundary M)} {B : Clopens ((𝓡∂ (n + 1)).boundary N)}

/-! ### The open neighbourhood of the seam -/

section SeamMap

variable (e : A.toOpens ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ B.toOpens)

/-- The diffeomorphism `e : A ≃ B`, read between the boundaries of the open submanifolds of `M` and
`N` which retain only `A` and `B` of the boundary. -/
private def retainedDiffeomorph :
    (𝓡∂ (n + 1)).boundary (retainBoundary A.toOpens) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯
      (𝓡∂ (n + 1)).boundary (retainBoundary B.toOpens) :=
  (retainBoundaryDiffeomorph k A.toOpens).trans
    (e.trans (retainBoundaryDiffeomorph k B.toOpens).symm)

private theorem retainedDiffeomorph_symm_apply (a : A.toOpens) :
    retainedDiffeomorph e ((retainBoundaryDiffeomorph k A.toOpens).symm a) =
      (retainBoundaryDiffeomorph k B.toOpens).symm (e a) := by
  simp only [retainedDiffeomorph, Diffeomorph.coe_trans, Function.comp_apply,
    Diffeomorph.apply_symm_apply]

private theorem inl_eq_inr_retainedDiffeomorph
    (x : (𝓡∂ (n + 1)).boundary (retainBoundary A.toOpens)) :
    inl e.toHomeomorph ((x : retainBoundary A.toOpens) : M) =
      inr e.toHomeomorph ((retainedDiffeomorph e x : retainBoundary B.toOpens) : N) := by
  obtain ⟨a, rfl⟩ : ∃ a, (retainBoundaryDiffeomorph k A.toOpens).symm a = x :=
    ⟨_, Diffeomorph.symm_apply_apply _ x⟩
  rw [retainedDiffeomorph_symm_apply, coe_retainBoundaryDiffeomorph_symm_apply,
    coe_retainBoundaryDiffeomorph_symm_apply]
  exact inl_eq_inr e.toHomeomorph a

/-- The map into `M ∪_e N` of the space glued from the open submanifolds retaining only `A` and `B`
of the boundaries. It is an open embedding onto a neighbourhood of the seam. -/
private def seamMap :
    C(BoundaryPushout (retainedDiffeomorph e).toHomeomorph, ComponentPushout e.toHomeomorph) :=
  (IsPushout.of_hasPushout (seamInl (retainBoundary A.toOpens))
      (seamInr (retainedDiffeomorph e).toHomeomorph)).continuousMapDesc
    ⟨inl e.toHomeomorph ∘ Subtype.val,
      (isClosedEmbedding_inl _).continuous.comp continuous_subtypeVal⟩
    ⟨inr e.toHomeomorph ∘ Subtype.val,
      (isClosedEmbedding_inr _).continuous.comp continuous_subtypeVal⟩
    fun x ↦ by
      rw [BoundaryPushout.seamInl_apply, BoundaryPushout.seamInr_apply]
      exact inl_eq_inr_retainedDiffeomorph e x

private theorem seamMap_inl (x : retainBoundary A.toOpens) :
    seamMap e (pushout.inl (seamInl (retainBoundary A.toOpens))
      (seamInr (retainedDiffeomorph e).toHomeomorph) x) = inl e.toHomeomorph x :=
  IsPushout.continuousMapDesc_inl ..

private theorem seamMap_inr (y : retainBoundary B.toOpens) :
    seamMap e (pushout.inr (seamInl (retainBoundary A.toOpens))
      (seamInr (retainedDiffeomorph e).toHomeomorph) y) = inr e.toHomeomorph y :=
  IsPushout.continuousMapDesc_inr ..

private theorem seamMap_ind {P : BoundaryPushout (retainedDiffeomorph e).toHomeomorph → Prop}
    (hl : ∀ x, P (pushout.inl (seamInl (retainBoundary A.toOpens))
      (seamInr (retainedDiffeomorph e).toHomeomorph) x))
    (hr : ∀ y, P (pushout.inr (seamInl (retainBoundary A.toOpens))
      (seamInr (retainedDiffeomorph e).toHomeomorph) y)) (z) : P z := by
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ :=
    (BoundaryPushout.range_inl_union_range_inr (retainedDiffeomorph e).toHomeomorph).symm ▸
      mem_univ z
  exacts [hl x, hr y]

/-- Points of the two pieces near the seam which agree in `M ∪_e N` agree near the seam. -/
private theorem inl_eq_inr_of_inl_eq_inr {x : retainBoundary A.toOpens}
    {y : retainBoundary B.toOpens} (h : inl e.toHomeomorph (x : M) = inr e.toHomeomorph (y : N)) :
    pushout.inl (seamInl (retainBoundary A.toOpens))
        (seamInr (retainedDiffeomorph e).toHomeomorph) x =
      pushout.inr (seamInl (retainBoundary A.toOpens))
        (seamInr (retainedDiffeomorph e).toHomeomorph) y := by
  obtain ⟨a, ha, hb⟩ := (inl_eq_inr_iff _).1 h
  have hx : (retainBoundaryDiffeomorph k A.toOpens).symm a = x :=
    Subtype.ext ((coe_retainBoundaryDiffeomorph_symm_apply a).trans ha)
  refine (BoundaryPushout.inl_eq_inr_iff _).2 ⟨hx ▸ Subtype.property _, Subtype.ext ?_⟩
  have hx' : (⟨x, hx ▸ Subtype.property _⟩ :
      (𝓡∂ (n + 1)).boundary (retainBoundary A.toOpens)) =
        (retainBoundaryDiffeomorph k A.toOpens).symm a := Subtype.ext hx.symm
  rw [Diffeomorph.coe_toHomeomorph, hx', retainedDiffeomorph_symm_apply,
    coe_retainBoundaryDiffeomorph_symm_apply]
  exact hb

private theorem injective_seamMap : Function.Injective (seamMap e) := by
  intro p q h
  induction p using seamMap_ind with
  | hl x =>
    induction q using seamMap_ind with
    | hl x' =>
      rw [seamMap_inl, seamMap_inl] at h
      rw [Subtype.ext ((isClosedEmbedding_inl _).injective h)]
    | hr y =>
      rw [seamMap_inl, seamMap_inr] at h
      exact inl_eq_inr_of_inl_eq_inr e h
  | hr y =>
    induction q using seamMap_ind with
    | hl x =>
      rw [seamMap_inl, seamMap_inr] at h
      exact (inl_eq_inr_of_inl_eq_inr e h.symm).symm
    | hr y' =>
      rw [seamMap_inr, seamMap_inr] at h
      rw [Subtype.ext ((isClosedEmbedding_inr _).injective h)]

/-- A point of `M` in the image of the neighbourhood of the seam is retained with `A`. -/
private theorem mem_retainBoundary_of_seamMap_eq_inl {p} {x : M}
    (h : seamMap e p = inl e.toHomeomorph x) : x ∈ retainBoundary A.toOpens := by
  induction p using seamMap_ind with
  | hl x' =>
    rw [seamMap_inl] at h
    exact (isClosedEmbedding_inl _).injective h ▸ x'.property
  | hr y =>
    rw [seamMap_inr] at h
    obtain ⟨a, rfl, -⟩ := (inl_eq_inr_iff _).1 h.symm
    exact coe_mem_retainBoundary_iff.2 a.property

/-- A point of `N` in the image of the neighbourhood of the seam is retained with `B`. -/
private theorem mem_retainBoundary_of_seamMap_eq_inr {p} {y : N}
    (h : seamMap e p = inr e.toHomeomorph y) : y ∈ retainBoundary B.toOpens := by
  induction p using seamMap_ind with
  | hl x =>
    rw [seamMap_inl] at h
    obtain ⟨a, -, rfl⟩ := (inl_eq_inr_iff _).1 h
    exact coe_mem_retainBoundary_iff.2 (e a).property
  | hr y' =>
    rw [seamMap_inr] at h
    exact (isClosedEmbedding_inr _).injective h ▸ y'.property

private theorem inl_comp_subtypeVal :
    inl e.toHomeomorph ∘ (Subtype.val : retainBoundary A.toOpens → M) =
      seamMap e ∘ pushout.inl (seamInl (retainBoundary A.toOpens))
        (seamInr (retainedDiffeomorph e).toHomeomorph) :=
  funext fun x ↦ (seamMap_inl e x).symm

private theorem inr_comp_subtypeVal :
    inr e.toHomeomorph ∘ (Subtype.val : retainBoundary B.toOpens → N) =
      seamMap e ∘ pushout.inr (seamInl (retainBoundary A.toOpens))
        (seamInr (retainedDiffeomorph e).toHomeomorph) :=
  funext fun y ↦ (seamMap_inr e y).symm

section OneSide

variable {X : Type*} {U : Set X}

/-- A point of a piece in the image of the neighbourhood of the seam comes from the same point
there. Here `φ` is the inclusion of the piece `X`, and `ι` is the inclusion of the part `U` of `X`
near the seam. -/
private theorem exists_of_seamMap_eq
    {φ : X → ComponentPushout e.toHomeomorph}
    {ι : U → BoundaryPushout (retainedDiffeomorph e).toHomeomorph}
    (h : φ ∘ (Subtype.val : U → X) = seamMap e ∘ ι)
    (hU : ∀ {p x}, seamMap e p = φ x → x ∈ U) {p} {x : X} (hp : seamMap e p = φ x) :
    ∃ hx : x ∈ U, p = ι ⟨x, hx⟩ :=
  ⟨hU hp, injective_seamMap e (hp.trans (congrFun h ⟨x, hU hp⟩))⟩

/-- The image of the neighbourhood of the seam meets a piece in the trace on that piece. -/
private theorem preimage_image_seamMap
    {φ : X → ComponentPushout e.toHomeomorph}
    {ι : U → BoundaryPushout (retainedDiffeomorph e).toHomeomorph}
    (h : φ ∘ (Subtype.val : U → X) = seamMap e ∘ ι)
    (hU : ∀ {p x}, seamMap e p = φ x → x ∈ U)
    (W : Set (BoundaryPushout (retainedDiffeomorph e).toHomeomorph)) :
    φ ⁻¹' (seamMap e '' W) = Subtype.val '' (ι ⁻¹' W) := by
  ext x
  constructor
  · rintro ⟨p, hp, hpx⟩
    obtain ⟨hx, rfl⟩ := exists_of_seamMap_eq e h hU hpx
    exact ⟨⟨x, hx⟩, hp, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, hx, (congrFun h x).symm⟩

end OneSide

private theorem isOpenEmbedding_seamMap : IsOpenEmbedding (seamMap e) := by
  refine .of_continuous_injective_isOpenMap (seamMap e).continuous (injective_seamMap e)
    fun W hW ↦ ?_
  rw [isOpen_iff, preimage_image_seamMap e (inl_comp_subtypeVal e)
    (mem_retainBoundary_of_seamMap_eq_inl e), preimage_image_seamMap e (inr_comp_subtypeVal e)
    (mem_retainBoundary_of_seamMap_eq_inr e)]
  exact ⟨(retainBoundary A.toOpens).isOpen.isOpenMap_subtypeVal _
      (hW.preimage (BoundaryPushout.isClosedEmbedding_inl _).continuous),
    (retainBoundary B.toOpens).isOpen.isOpenMap_subtypeVal _
      (hW.preimage (BoundaryPushout.isClosedEmbedding_inr _).continuous)⟩

end SeamMap

/-! ### The seam collar -/

variable (c : SmoothCollar n k (retainBoundary A.toOpens))
  (d : SmoothCollar n k (retainBoundary B.toOpens)) (e : A.toOpens ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ B.toOpens)

/-- The cylinder `A × (-1, 1)` around the seam of `M ∪_e N`, given by collars of `A` in `M` and of
`B` in `N`: the point `(a, t)` is the point of depth `t` over `a` in `M` for `t ≥ 0`, and the point
of depth `-t` over `e a` in `N` for `t ≤ 0`. -/
def seamCollar (p : A.toOpens × signedDepth) : ComponentPushout e.toHomeomorph :=
  seamMap e (BoundaryPushout.seamCollar c d (retainedDiffeomorph e)
    ((retainBoundaryDiffeomorph k A.toOpens).symm p.1, p.2))

/-- At nonnegative depth, the seam collar is the collar of `A` in `M`. -/
theorem seamCollar_eq_inl_depthPos {p : A.toOpens × signedDepth} (hp : 0 ≤ (p.2 : ℝ)) :
    seamCollar c d e p = inl e.toHomeomorph
      (c ((retainBoundaryDiffeomorph k A.toOpens).symm p.1, depthPos p.2) : M) := by
  rw [seamCollar, BoundaryPushout.seamCollar_eq_inl_depthPos c d (retainedDiffeomorph e)
    (p := ((retainBoundaryDiffeomorph k A.toOpens).symm p.1, p.2)) hp, seamMap_inl]

/-- At nonpositive depth, the seam collar is the collar of `B` in `N`, over the point identified by
`e`. -/
theorem seamCollar_eq_inr_depthNeg {p : A.toOpens × signedDepth} (hp : (p.2 : ℝ) ≤ 0) :
    seamCollar c d e p = inr e.toHomeomorph
      (d ((retainBoundaryDiffeomorph k B.toOpens).symm (e p.1), depthNeg p.2) : N) := by
  rw [seamCollar, BoundaryPushout.seamCollar_eq_inr_depthNeg c d (retainedDiffeomorph e)
    (p := ((retainBoundaryDiffeomorph k A.toOpens).symm p.1, p.2)) hp, seamMap_inr,
    retainedDiffeomorph_symm_apply]

/-- At depth zero, the seam collar is the inclusion of the seam. -/
@[simp]
theorem seamCollar_depthOfNormal_zero (a : A.toOpens) :
    seamCollar c d e (a, BoundaryPushout.depthOfNormal (normalIioOpensZero one_pos)) =
      inl e.toHomeomorph ((a : (𝓡∂ (n + 1)).boundary M) : M) := by
  rw [seamCollar, BoundaryPushout.seamCollar_depthOfNormal_zero, seamMap_inl,
    coe_retainBoundaryDiffeomorph_symm_apply]

/-- The seam collar is an open embedding. -/
theorem isOpenEmbedding_seamCollar : IsOpenEmbedding (seamCollar c d e) :=
  (isOpenEmbedding_seamMap e).comp <|
    (BoundaryPushout.isOpenEmbedding_seamCollar c d (retainedDiffeomorph e)).comp <|
      (retainBoundaryDiffeomorph k A.toOpens).symm.toHomeomorph.isOpenEmbedding.prodMap
        IsOpenEmbedding.id

/-! ### The three pieces -/

/-- The three open pieces covering `M ∪_e N`: the complements of `A` in `M` and of `B` in `N`, and
the neighbourhood of the seam. -/
private inductive Piece
  | left
  | right
  | seam

/-- The underlying space of a piece. The neighbourhood of the seam carries its atlas in the
half-space, although it has no boundary. -/
private def Piece.carrier (e : A.toOpens ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ B.toOpens) : Piece → Type u
  | .left => retainBoundary Aᶜ.toOpens
  | .right => retainBoundary Bᶜ.toOpens
  | .seam => HalfSpaceModel n (BoundaryPushout (retainedDiffeomorph e).toHomeomorph)

private instance Piece.instTopologicalSpace (j : Piece) : TopologicalSpace (Piece.carrier e j) :=
  match j with
  | .left => inferInstanceAs (TopologicalSpace (retainBoundary Aᶜ.toOpens))
  | .right => inferInstanceAs (TopologicalSpace (retainBoundary Bᶜ.toOpens))
  | .seam => inferInstanceAs (TopologicalSpace
      (HalfSpaceModel n (BoundaryPushout (retainedDiffeomorph e).toHomeomorph)))

/-- The atlas of a piece in the half-space `𝓡∂ (n + 1)`. -/
@[instance_reducible]
private def Piece.chartedSpace (j : Piece) :
    ChartedSpace (EuclideanHalfSpace (n + 1)) (Piece.carrier e j) :=
  letI := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
  match j with
  | .left => inferInstanceAs (ChartedSpace _ (retainBoundary Aᶜ.toOpens))
  | .right => inferInstanceAs (ChartedSpace _ (retainBoundary Bᶜ.toOpens))
  | .seam => inferInstanceAs (ChartedSpace _
      (HalfSpaceModel n (BoundaryPushout (retainedDiffeomorph e).toHomeomorph)))

private theorem Piece.isManifold [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N]
    (j : Piece) :
    letI := Piece.chartedSpace c d e
    IsManifold (𝓡∂ (n + 1)) k (Piece.carrier e j) := by
  let := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
  have := BoundaryPushout.isManifold c d (retainedDiffeomorph e)
  match j with
  | .left => exact inferInstanceAs (IsManifold _ k (retainBoundary Aᶜ.toOpens))
  | .right => exact inferInstanceAs (IsManifold _ k (retainBoundary Bᶜ.toOpens))
  | .seam => exact inferInstanceAs (IsManifold _ k
      (HalfSpaceModel n (BoundaryPushout (retainedDiffeomorph e).toHomeomorph)))

/-- The open embeddings of the pieces into `M ∪_e N`. -/
private def pieceMap : (j : Piece) → Piece.carrier e j → ComponentPushout e.toHomeomorph
  | .left => inl e.toHomeomorph ∘ (Subtype.val : retainBoundary Aᶜ.toOpens → M)
  | .right => inr e.toHomeomorph ∘ (Subtype.val : retainBoundary Bᶜ.toOpens → N)
  | .seam => seamMap e ∘ (HalfSpaceModel.homeomorph n _).symm

private theorem isOpenEmbedding_pieceMap : ∀ j, IsOpenEmbedding (pieceMap e j)
  | .left => isOpenEmbedding_inl_retainBoundary_compl _
  | .right => isOpenEmbedding_inr_retainBoundary_compl _
  | .seam => (isOpenEmbedding_seamMap e).comp (Homeomorph.isOpenEmbedding _)

private theorem pieceMap_seam_homeomorph
    (p : BoundaryPushout (retainedDiffeomorph e).toHomeomorph) :
    pieceMap e .seam (HalfSpaceModel.homeomorph n _ p) = seamMap e p :=
  congrArg (seamMap e) (Homeomorph.symm_apply_apply _ p)

private theorem exists_pieceMap_eq (z : ComponentPushout e.toHomeomorph) :
    ∃ j y, pieceMap e j y = z := by
  induction z with
  | hl x =>
    obtain hx | hx := mem_retainBoundary_or_mem_retainBoundary_compl A x
    · exact ⟨.seam, _, (pieceMap_seam_homeomorph e _).trans (seamMap_inl e ⟨x, hx⟩)⟩
    · exact ⟨.left, ⟨x, hx⟩, rfl⟩
  | hr y =>
    obtain hy | hy := mem_retainBoundary_or_mem_retainBoundary_compl B y
    · exact ⟨.seam, _, (pieceMap_seam_homeomorph e _).trans (seamMap_inr e ⟨y, hy⟩)⟩
    · exact ⟨.right, ⟨y, hy⟩, rfl⟩

/-! ### The glued atlas -/

/-- **The atlas of `M ∪_e N`**, modelled on the half-space `𝓡∂ (n + 1)`: the charts of `M ∖ A`, of
`N ∖ B` and of a neighbourhood of the seam, carried along their open embeddings into `M ∪_e N`. The
neighbourhood of the seam is glued with the collars `c` of `A` in `M` and `d` of `B` in `N`. -/
@[instance_reducible]
def chartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1)) (ComponentPushout e.toHomeomorph) :=
  letI := Piece.chartedSpace c d e
  chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_pieceMap e) (exists_pieceMap_eq e)

section Interior

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  [IsManifold (𝓡∂ (n + 1)) k X] (C : Clopens ((𝓡∂ (n + 1)).boundary X))

/-- The interior of the manifold retaining `C`, included in the manifold retaining the complement
of `C`. -/
private def interiorInclusion (x : (𝓡∂ (n + 1)).interior (retainBoundary C.toOpens)) :
    retainBoundary Cᶜ.toOpens :=
  ⟨x.val, mem_retainBoundary_of_mem_interior <|
    (𝓡∂ (n + 1)).isInteriorPoint_iff_isInteriorPoint_val.1 x.property⟩

private theorem isLocalDiffeomorph_interiorInclusion :
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡∂ (n + 1)) k (interiorInclusion C) := by
  intro x
  refine IsLocalDiffeomorphAt.of_comp_left (f := Subtype.val) ?_
    (isLocalDiffeomorph_subtype_val _)
    (((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).continuousAt)
  exact ((𝓡∂ (n + 1)).isLocalDiffeomorph_subtypeVal_interior x).comp
    (hg := isLocalDiffeomorph_subtype_val _)

omit [IsManifold (𝓡∂ (n + 1)) k X] in
variable {C} in
/-- A point retained both with `C` and with its complement is an interior point. -/
private theorem exists_interiorInclusion_eq {x : retainBoundary Cᶜ.toOpens}
    (hx : (x : X) ∈ retainBoundary C.toOpens) :
    ∃ z : (𝓡∂ (n + 1)).interior (retainBoundary C.toOpens), z.val = ⟨x, hx⟩ ∧
      interiorInclusion C z = x :=
  ⟨⟨⟨x, hx⟩, (𝓡∂ (n + 1)).isInteriorPoint_iff_isInteriorPoint_val.2 <|
    mem_interior_of_mem_retainBoundary_of_mem_retainBoundary_compl hx x.property⟩, rfl, rfl⟩

/-- The transitions between the neighbourhood of the seam and the complement of the glued part `C`
of the boundary of one side `X`, both read through the interior of `X`. Here `φ` is the inclusion of
that complement and `ι` is the inclusion of the manifold retaining `C`. -/
private theorem transitions_of_comp_eq
    {φ : retainBoundary Cᶜ.toOpens → ComponentPushout e.toHomeomorph}
    {ι : retainBoundary C.toOpens → BoundaryPushout (retainedDiffeomorph e).toHomeomorph}
    (hι : letI := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
      IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡 (n + 1)) k
        (((𝓡∂ (n + 1)).interior (retainBoundary C.toOpens)).domRestrict ι))
    (h : ∀ w, φ (interiorInclusion C w) = seamMap e (ι w)) {x : retainBoundary Cᶜ.toOpens}
    {p : HalfSpaceModel n (BoundaryPushout (retainedDiffeomorph e).toHomeomorph)}
    (hx : (x : X) ∈ retainBoundary C.toOpens)
    (hp : (HalfSpaceModel.homeomorph n _).symm p = ι ⟨x, hx⟩) :
    letI := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
    (∃ T : retainBoundary Cᶜ.toOpens →
          HalfSpaceModel n (BoundaryPushout (retainedDiffeomorph e).toHomeomorph),
        ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k T x ∧
          (seamMap e ∘ (HalfSpaceModel.homeomorph n _).symm) ∘ T =ᶠ[𝓝 x] φ) ∧
      ∃ T : HalfSpaceModel n (BoundaryPushout (retainedDiffeomorph e).toHomeomorph) →
          retainBoundary Cᶜ.toOpens,
        ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k T p ∧
          φ ∘ T =ᶠ[𝓝 p] seamMap e ∘ (HalfSpaceModel.homeomorph n _).symm := by
  let := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
  obtain rfl := (Homeomorph.symm_apply_eq _).1 hp
  obtain ⟨z, hz, rfl⟩ := exists_interiorInclusion_eq hx
  have h₁ := isLocalDiffeomorph_interiorInclusion (k := k) C z
  have h₂ := (hι z).comp (hg := (HalfSpaceModel.diffeomorph n _ k).isLocalDiffeomorph _)
  rw [HalfSpaceModel.coe_diffeomorph] at h₂
  have hc : φ ∘ interiorInclusion C = (seamMap e ∘ (HalfSpaceModel.homeomorph n _).symm) ∘
      HalfSpaceModel.homeomorph n _ ∘
        ((𝓡∂ (n + 1)).interior (retainBoundary C.toOpens)).domRestrict ι := by
    funext w
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply, domRestrict_apply, h]
  have h₃ := exists_contMDiffAt_transition_of_comp_eventuallyEq h₂ h₁.contMDiffAt
    hc.symm.eventuallyEq
  rw [Function.comp_apply, domRestrict_apply, hz] at h₃
  exact ⟨exists_contMDiffAt_transition_of_comp_eventuallyEq h₁ h₂.contMDiffAt hc.eventuallyEq, h₃⟩

end Interior

variable [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N]

/-- The transitions between the complement of `A` in `M` and the neighbourhood of the seam. -/
private theorem transitions_left (x : Piece.carrier e .left) (p : Piece.carrier e .seam)
    (h : pieceMap e .left x = pieceMap e .seam p) :
    letI := Piece.chartedSpace c d e
    (∃ T : Piece.carrier e .left → Piece.carrier e .seam,
        ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k T x ∧
          pieceMap e .seam ∘ T =ᶠ[𝓝 x] pieceMap e .left) ∧
      ∃ T : Piece.carrier e .seam → Piece.carrier e .left,
        ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k T p ∧
          pieceMap e .left ∘ T =ᶠ[𝓝 p] pieceMap e .seam := by
  obtain ⟨hx, hp⟩ := exists_of_seamMap_eq e (inl_comp_subtypeVal e)
    (mem_retainBoundary_of_seamMap_eq_inl e) h.symm
  exact transitions_of_comp_eq c d e A (φ := pieceMap e .left)
    (BoundaryPushout.isLocalDiffeomorph_inl_interior c d (retainedDiffeomorph e))
    (fun w ↦ (seamMap_inl e w.val).symm) hx hp

/-- The transitions between the complement of `B` in `N` and the neighbourhood of the seam. -/
private theorem transitions_right (y : Piece.carrier e .right) (p : Piece.carrier e .seam)
    (h : pieceMap e .right y = pieceMap e .seam p) :
    letI := Piece.chartedSpace c d e
    (∃ T : Piece.carrier e .right → Piece.carrier e .seam,
        ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k T y ∧
          pieceMap e .seam ∘ T =ᶠ[𝓝 y] pieceMap e .right) ∧
      ∃ T : Piece.carrier e .seam → Piece.carrier e .right,
        ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k T p ∧
          pieceMap e .right ∘ T =ᶠ[𝓝 p] pieceMap e .seam := by
  obtain ⟨hy, hp⟩ := exists_of_seamMap_eq e (inr_comp_subtypeVal e)
    (mem_retainBoundary_of_seamMap_eq_inr e) h.symm
  exact transitions_of_comp_eq c d e B (φ := pieceMap e .right)
    (BoundaryPushout.isLocalDiffeomorph_inr_interior c d (retainedDiffeomorph e))
    (fun w ↦ (seamMap_inr e w.val).symm) hy hp

omit [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N] in
/-- The complements of `A` in `M` and of `B` in `N` do not meet in `M ∪_e N`. -/
private theorem pieceMap_left_ne_right (x : Piece.carrier e .left) (y : Piece.carrier e .right) :
    pieceMap e .left x ≠ pieceMap e .right y :=
  inl_ne_inr_of_mem_retainBoundary_compl _ (Subtype.property x) _

/-- The pieces of `M ∪_e N` are glued along `C^k` maps. -/
private theorem exists_transition (j j' : Piece) (x : Piece.carrier e j) (y : Piece.carrier e j')
    (hxy : pieceMap e j x = pieceMap e j' y) :
    letI := Piece.chartedSpace c d e
    ∃ T : Piece.carrier e j → Piece.carrier e j',
      ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k T x ∧ pieceMap e j' ∘ T =ᶠ[𝓝 x] pieceMap e j := by
  let := Piece.chartedSpace c d e
  cases j <;> cases j'
  case left.left | right.right | seam.seam => exact ⟨id, contMDiffAt_id, .rfl⟩
  case left.right => exact (pieceMap_left_ne_right e x y hxy).elim
  case right.left => exact (pieceMap_left_ne_right e y x hxy.symm).elim
  case left.seam => exact (transitions_left c d e x y hxy).1
  case right.seam => exact (transitions_right c d e x y hxy).1
  case seam.left => exact (transitions_left c d e y x hxy.symm).2
  case seam.right => exact (transitions_right c d e y x hxy.symm).2

/-- **Two manifolds with boundary glued along parts of their boundaries form a manifold with
boundary.** For `C^k` collars of `A` in `M` and of `B` in `N` and a `C^k` diffeomorphism
`e : A ≃ B`, the glued space `M ∪_e N` is a `C^k` manifold modelled on the half-space for the atlas
`ComponentPushout.chartedSpace`. -/
theorem isManifold :
    letI := chartedSpace c d e
    IsManifold (𝓡∂ (n + 1)) k (ComponentPushout e.toHomeomorph) :=
  letI := Piece.chartedSpace c d e
  haveI := Piece.isManifold c d e
  isManifold_chartedSpaceOfIsOpenEmbedding _ _ (exists_transition c d e)

/-- Away from `A`, the manifold `M` is included in `M ∪_e N` by a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_inl_retainBoundary_compl :
    letI := chartedSpace c d e
    IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      (inl e.toHomeomorph ∘ (Subtype.val : retainBoundary Aᶜ.toOpens → M)) :=
  letI := Piece.chartedSpace c d e
  haveI := Piece.isManifold c d e
  isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding _ _ (exists_transition c d e) Piece.left

/-- Away from `B`, the manifold `N` is included in `M ∪_e N` by a `C^k` local diffeomorphism. -/
theorem isLocalDiffeomorph_inr_retainBoundary_compl :
    letI := chartedSpace c d e
    IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      (inr e.toHomeomorph ∘ (Subtype.val : retainBoundary Bᶜ.toOpens → N)) :=
  letI := Piece.chartedSpace c d e
  haveI := Piece.isManifold c d e
  isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding _ _ (exists_transition c d e) Piece.right

private theorem isLocalDiffeomorph_pieceMap_seam :
    letI := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
    letI := chartedSpace c d e
    IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      (seamMap e ∘ (HalfSpaceModel.homeomorph n _).symm) :=
  letI := Piece.chartedSpace c d e
  haveI := Piece.isManifold c d e
  isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding _ _ (exists_transition c d e) Piece.seam

private theorem isLocalDiffeomorph_seamMap :
    letI := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
    letI := chartedSpace c d e
    IsLocalDiffeomorph (𝓡 (n + 1)) (𝓡∂ (n + 1)) k (seamMap e) := by
  let := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
  let := chartedSpace c d e
  intro p
  refine (((HalfSpaceModel.diffeomorph n _ k).isLocalDiffeomorph p).comp
    (hg := isLocalDiffeomorph_pieceMap_seam c d e _)).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, HalfSpaceModel.coe_diffeomorph,
    Homeomorph.symm_apply_apply]

/-- **The seam collar is a local diffeomorphism.** The cylinder `A × (-1, 1)`, a product manifold,
is mapped onto a neighbourhood of the seam of `M ∪_e N` by the seam collar, a `C^k` local
diffeomorphism. -/
theorem isLocalDiffeomorph_seamCollar :
    letI := chartedSpace c d e
    IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡∂ (n + 1)) k (seamCollar c d e) := by
  let := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
  let := chartedSpace c d e
  intro p
  exact ((((retainBoundaryDiffeomorph k A.toOpens).symm.isLocalDiffeomorph p.1).prodMap
    ((Diffeomorph.refl 𝓘(ℝ) signedDepth k).isLocalDiffeomorph p.2)).comp
      (hg := BoundaryPushout.isLocalDiffeomorph_seamCollar c d (retainedDiffeomorph e) _)).comp
        (hg := isLocalDiffeomorph_seamMap c d e _)

/-! ### Smooth maps out of `M ∪_e N` -/

omit [IsManifold (𝓡∂ (n + 1)) k M] [IsManifold (𝓡∂ (n + 1)) k N] in
/-- Every point of `M ∪_e N` is a point of `M` outside `A`, a point of `N` outside `B`, or a point
of the cylinder around the seam. -/
theorem exists_eq_or_exists_seamCollar_eq (z : ComponentPushout e.toHomeomorph) :
    (∃ x : retainBoundary Aᶜ.toOpens, inl e.toHomeomorph x = z) ∨
      (∃ y : retainBoundary Bᶜ.toOpens, inr e.toHomeomorph y = z) ∨
        ∃ p, seamCollar c d e p = z := by
  induction z with
  | hl x =>
    by_cases hx : x ∈ retainBoundary Aᶜ.toOpens
    · exact .inl ⟨⟨x, hx⟩, rfl⟩
    · simp only [mem_retainBoundary_iff, not_forall] at hx
      obtain ⟨h, hx⟩ := hx
      exact .inr <| .inr ⟨_, seamCollar_depthOfNormal_zero c d e ⟨⟨x, h⟩, not_not.1 hx⟩⟩
  | hr y =>
    by_cases hy : y ∈ retainBoundary Bᶜ.toOpens
    · exact .inr <| .inl ⟨⟨y, hy⟩, rfl⟩
    · simp only [mem_retainBoundary_iff, not_forall] at hy
      obtain ⟨h, hy⟩ := hy
      refine .inr <| .inr ⟨_, (seamCollar_depthOfNormal_zero c d e
        (e.symm ⟨⟨y, h⟩, not_not.1 hy⟩)).trans ?_⟩
      refine (inl_eq_inr _ _).trans ?_
      rw [Diffeomorph.coe_toHomeomorph, Diffeomorph.apply_symm_apply]

/-- **Smooth maps out of `M ∪_e N`.** A map out of the glued manifold is `C^k` exactly when its
restrictions to the complements of `A` in `M` and of `B` in `N` and its composite with the seam
collar, on the product manifold `A × (-1, 1)`, are `C^k`. -/
theorem contMDiff_iff {E' H' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X]
    {F : ComponentPushout e.toHomeomorph → X} :
    letI := chartedSpace c d e
    ContMDiff (𝓡∂ (n + 1)) I' k F ↔
      ContMDiff (𝓡∂ (n + 1)) I' k
          (F ∘ inl e.toHomeomorph ∘ (Subtype.val : retainBoundary Aᶜ.toOpens → M)) ∧
        ContMDiff (𝓡∂ (n + 1)) I' k
          (F ∘ inr e.toHomeomorph ∘ (Subtype.val : retainBoundary Bᶜ.toOpens → N)) ∧
        ContMDiff ((𝓡 n).prod 𝓘(ℝ)) I' k (F ∘ seamCollar c d e) := by
  let := chartedSpace c d e
  have hl := isLocalDiffeomorph_inl_retainBoundary_compl c d e
  have hr := isLocalDiffeomorph_inr_retainBoundary_compl c d e
  have hs := isLocalDiffeomorph_seamCollar c d e
  refine ⟨fun h ↦ ⟨h.comp hl.contMDiff, h.comp hr.contMDiff, h.comp hs.contMDiff⟩,
    fun ⟨h₁, h₂, h₃⟩ z ↦ ?_⟩
  obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨p, rfl⟩ := exists_eq_or_exists_seamCollar_eq c d e z
  · exact ((hl x).contMDiffAt_comp_iff le_rfl).1 (h₁ x)
  · exact ((hr y).contMDiffAt_comp_iff le_rfl).1 (h₂ y)
  · exact ((hs p).contMDiffAt_comp_iff le_rfl).1 (h₃ p)

/-! ### The inclusions of `M` and `N` -/

section OneSide

/-! The two pieces are treated alike. In this section `X` is one of them, `C` is the glued part of
its boundary, `φ` is its inclusion into `M ∪_e N`, and `ι` is the inclusion of the manifold
retaining `C` into the neighbourhood of the seam. -/

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (n + 1)) X]
  {C : Clopens ((𝓡∂ (n + 1)).boundary X)}

private theorem contMDiff_of_comp_eq
    {φ : X → ComponentPushout e.toHomeomorph}
    {ι : retainBoundary C.toOpens → BoundaryPushout (retainedDiffeomorph e).toHomeomorph}
    (h : φ ∘ (Subtype.val : retainBoundary C.toOpens → X) = seamMap e ∘ ι)
    (hι : letI := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
      ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) k ι)
    (hφ : letI := chartedSpace c d e
      IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
        (φ ∘ (Subtype.val : retainBoundary Cᶜ.toOpens → X))) :
    letI := chartedSpace c d e
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k φ := by
  let := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
  let := chartedSpace c d e
  intro x
  obtain hx | hx := mem_retainBoundary_or_mem_retainBoundary_compl C x
  · refine ((isLocalDiffeomorph_subtype_val (U := retainBoundary C.toOpens)
      ⟨x, hx⟩).contMDiffAt_comp_iff le_rfl).1 ?_
    rw [h]
    exact ((isLocalDiffeomorph_seamMap c d e).contMDiff.comp hι).contMDiffAt
  · exact ((isLocalDiffeomorph_subtype_val (U := retainBoundary Cᶜ.toOpens)
      ⟨x, hx⟩).contMDiffAt_comp_iff le_rfl).1 (hφ _).contMDiffAt

private theorem isImmersion_of_comp_eq [IsManifold (𝓡∂ (n + 1)) k X] (hn : n ≠ 0)
    {φ : X → ComponentPushout e.toHomeomorph}
    {ι : retainBoundary C.toOpens → BoundaryPushout (retainedDiffeomorph e).toHomeomorph}
    (h : φ ∘ (Subtype.val : retainBoundary C.toOpens → X) = seamMap e ∘ ι)
    (hι : letI := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
      Manifold.IsImmersion (𝓡∂ (n + 1)) (𝓡 (n + 1)) k ι)
    (hφ : letI := chartedSpace c d e
      IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
        (φ ∘ (Subtype.val : retainBoundary Cᶜ.toOpens → X))) :
    letI := chartedSpace c d e
    Manifold.IsImmersion (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k φ := by
  let := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
  let := chartedSpace c d e
  have := isManifold c d e
  refine isImmersion_iff_forall_isImmersionAt.2 fun x ↦ ?_
  obtain hx | hx := mem_retainBoundary_or_mem_retainBoundary_compl C x
  · refine (isImmersionAt_comp_subtypeVal_iff (x := ⟨x, hx⟩)).1 ?_
    rw [h]
    exact isImmersionAt_isLocalDiffeomorphAt_comp_of_halfSpace hn
      (isLocalDiffeomorph_seamMap c d e _) (hι.isImmersionAt _)
  · exact (isImmersionAt_comp_subtypeVal_iff (x := ⟨x, hx⟩)).1
      (isImmersionAt_isLocalDiffeomorphAt_comp (f := id) (hφ _)
        (Manifold.IsImmersion.id.isImmersionAt _))

private theorem isInvertible_mfderiv_of_comp_eq (hk : k ≠ 0)
    {φ : X → ComponentPushout e.toHomeomorph}
    {ι : retainBoundary C.toOpens → BoundaryPushout (retainedDiffeomorph e).toHomeomorph}
    (h : φ ∘ (Subtype.val : retainBoundary C.toOpens → X) = seamMap e ∘ ι)
    (hι : letI := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
      ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) k ι)
    (hι' : letI := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
      ∀ x, (mfderiv (𝓡∂ (n + 1)) (𝓡 (n + 1)) ι x).IsInvertible)
    (hφ : letI := chartedSpace c d e
      IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
        (φ ∘ (Subtype.val : retainBoundary Cᶜ.toOpens → X))) (x : X) :
    letI := chartedSpace c d e
    (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) φ x).IsInvertible := by
  let := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
  let := chartedSpace c d e
  obtain hx | hx := mem_retainBoundary_or_mem_retainBoundary_compl C x
  · refine ((isLocalDiffeomorph_subtype_val (U := retainBoundary C.toOpens) (n := k)
      ⟨x, hx⟩).isInvertible_mfderiv_comp_iff hk).1 ?_
    have hs := isLocalDiffeomorph_seamMap c d e
    rw [h, mfderiv_comp _ (hs.mdifferentiable hk _) (hι.mdifferentiable hk _)]
    exact ((hs _).isInvertible_mfderiv hk).comp (hι' _)
  · exact ((isLocalDiffeomorph_subtype_val (U := retainBoundary Cᶜ.toOpens) (n := k)
      ⟨x, hx⟩).isInvertible_mfderiv_comp_iff hk).1 ((hφ _).isInvertible_mfderiv hk)

/-- The neighbourhood of the seam consists of interior points. -/
private theorem seamMap_notMem_boundary
    (p : BoundaryPushout (retainedDiffeomorph e).toHomeomorph) :
    letI := chartedSpace c d e
    seamMap e p ∉ (𝓡∂ (n + 1)).boundary (ComponentPushout e.toHomeomorph) := by
  let := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
  let := chartedSpace c d e
  have h := (isLocalDiffeomorph_pieceMap_seam c d e
    (HalfSpaceModel.homeomorph n _ p)).mem_boundary_iff
  rw [Function.comp_apply, Homeomorph.symm_apply_apply] at h
  exact fun hp ↦ eq_empty_iff_forall_notMem.1
    ModelWithCorners.Boundaryless.boundary_eq_empty _ (h.1 hp)

private theorem mem_boundary_iff_of_comp_eq
    {φ : X → ComponentPushout e.toHomeomorph}
    {ι : retainBoundary C.toOpens → BoundaryPushout (retainedDiffeomorph e).toHomeomorph}
    (h : φ ∘ (Subtype.val : retainBoundary C.toOpens → X) = seamMap e ∘ ι)
    (hφ : letI := chartedSpace c d e
      IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
        (φ ∘ (Subtype.val : retainBoundary Cᶜ.toOpens → X))) {x : X} :
    letI := chartedSpace c d e
    φ x ∈ (𝓡∂ (n + 1)).boundary (ComponentPushout e.toHomeomorph) ↔
      ∃ h : x ∈ (𝓡∂ (n + 1)).boundary X, ⟨x, h⟩ ∉ C := by
  let := chartedSpace c d e
  obtain hx | hx := mem_retainBoundary_or_mem_retainBoundary_compl C x
  · refine iff_of_false ?_ fun ⟨hb, hb'⟩ ↦ hb' (mem_retainBoundary_iff.1 hx hb)
    have hφx : φ x = seamMap e (ι ⟨x, hx⟩) := congrFun h ⟨x, hx⟩
    rw [hφx]
    exact seamMap_notMem_boundary c d e _
  · have hb := (hφ ⟨x, hx⟩).mem_boundary_iff
    rw [ModelWithCorners.boundary_open] at hb
    exact hb.trans ⟨fun hb ↦ ⟨hb, mem_retainBoundary_iff.1 hx hb⟩, fun ⟨hb, _⟩ ↦ hb⟩

end OneSide

/-- **The inclusion of `M` into `M ∪_e N` is `C^k`.** -/
theorem contMDiff_inl :
    letI := chartedSpace c d e
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k (inl e.toHomeomorph) :=
  contMDiff_of_comp_eq c d e (inl_comp_subtypeVal e)
    (BoundaryPushout.contMDiff_inl c d (retainedDiffeomorph e))
    (isLocalDiffeomorph_inl_retainBoundary_compl c d e)

/-- **The inclusion of `N` into `M ∪_e N` is `C^k`.** -/
theorem contMDiff_inr :
    letI := chartedSpace c d e
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k (inr e.toHomeomorph) :=
  contMDiff_of_comp_eq c d e (inr_comp_subtypeVal e)
    (BoundaryPushout.contMDiff_inr c d (retainedDiffeomorph e))
    (isLocalDiffeomorph_inr_retainBoundary_compl c d e)

/-- **The inclusion of `M` into `M ∪_e N` is a smooth embedding**, for `1 ≤ k` and `M` of
dimension at least two. See `isInvertible_mfderiv_inl` for a statement in every dimension. -/
theorem isSmoothEmbedding_inl (hn : n ≠ 0) (hk : 1 ≤ k) :
    letI := chartedSpace c d e
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k (inl e.toHomeomorph) :=
  letI := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
  letI := chartedSpace c d e
  ⟨isImmersion_of_comp_eq c d e hn (inl_comp_subtypeVal e)
      (BoundaryPushout.isSmoothEmbedding_inl c d (retainedDiffeomorph e) hk).isImmersion
      (isLocalDiffeomorph_inl_retainBoundary_compl c d e),
    (isClosedEmbedding_inl e.toHomeomorph).isEmbedding⟩

/-- The differential of the inclusion of `M` into `M ∪_e N` is invertible at every point, also on
the boundary, for `1 ≤ k`. -/
theorem isInvertible_mfderiv_inl (hk : 1 ≤ k) (x : M) :
    letI := chartedSpace c d e
    (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (inl e.toHomeomorph) x).IsInvertible :=
  isInvertible_mfderiv_of_comp_eq c d e (zero_lt_one.trans_le hk).ne' (inl_comp_subtypeVal e)
    (BoundaryPushout.contMDiff_inl c d (retainedDiffeomorph e))
    (BoundaryPushout.isInvertible_mfderiv_inl c d (retainedDiffeomorph e) hk)
    (isLocalDiffeomorph_inl_retainBoundary_compl c d e) x

/-- **The inclusion of `N` into `M ∪_e N` is a smooth embedding**, for `1 ≤ k` and `N` of
dimension at least two. See `isInvertible_mfderiv_inr` for a statement in every dimension. -/
theorem isSmoothEmbedding_inr (hn : n ≠ 0) (hk : 1 ≤ k) :
    letI := chartedSpace c d e
    Manifold.IsSmoothEmbedding (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k (inr e.toHomeomorph) :=
  letI := BoundaryPushout.chartedSpace c d (retainedDiffeomorph e)
  letI := chartedSpace c d e
  ⟨isImmersion_of_comp_eq c d e hn (inr_comp_subtypeVal e)
      (BoundaryPushout.isSmoothEmbedding_inr c d (retainedDiffeomorph e) hk).isImmersion
      (isLocalDiffeomorph_inr_retainBoundary_compl c d e),
    (isClosedEmbedding_inr e.toHomeomorph).isEmbedding⟩

/-- The differential of the inclusion of `N` into `M ∪_e N` is invertible at every point, also on
the boundary, for `1 ≤ k`. -/
theorem isInvertible_mfderiv_inr (hk : 1 ≤ k) (y : N) :
    letI := chartedSpace c d e
    (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (inr e.toHomeomorph) y).IsInvertible :=
  isInvertible_mfderiv_of_comp_eq c d e (zero_lt_one.trans_le hk).ne' (inr_comp_subtypeVal e)
    (BoundaryPushout.contMDiff_inr c d (retainedDiffeomorph e))
    (BoundaryPushout.isInvertible_mfderiv_inr c d (retainedDiffeomorph e) hk)
    (isLocalDiffeomorph_inr_retainBoundary_compl c d e) y

/-! ### The boundary of `M ∪_e N` -/

/-- A point of `M` lies on the boundary of `M ∪_e N` exactly when it is a boundary point of `M`
outside `A`. -/
theorem inl_mem_boundary_iff {x : M} :
    letI := chartedSpace c d e
    inl e.toHomeomorph x ∈ (𝓡∂ (n + 1)).boundary (ComponentPushout e.toHomeomorph) ↔
      ∃ h : x ∈ (𝓡∂ (n + 1)).boundary M, ⟨x, h⟩ ∉ A :=
  mem_boundary_iff_of_comp_eq c d e (inl_comp_subtypeVal e)
    (isLocalDiffeomorph_inl_retainBoundary_compl c d e)

/-- A point of `N` lies on the boundary of `M ∪_e N` exactly when it is a boundary point of `N`
outside `B`. -/
theorem inr_mem_boundary_iff {y : N} :
    letI := chartedSpace c d e
    inr e.toHomeomorph y ∈ (𝓡∂ (n + 1)).boundary (ComponentPushout e.toHomeomorph) ↔
      ∃ h : y ∈ (𝓡∂ (n + 1)).boundary N, ⟨y, h⟩ ∉ B :=
  mem_boundary_iff_of_comp_eq c d e (inr_comp_subtypeVal e)
    (isLocalDiffeomorph_inr_retainBoundary_compl c d e)

/-- **The boundary of `M ∪_e N`** consists of the boundary points of `M` outside `A` and those of
`N` outside `B`. -/
theorem boundary_eq :
    letI := chartedSpace c d e
    (𝓡∂ (n + 1)).boundary (ComponentPushout e.toHomeomorph) =
      inl e.toHomeomorph '' (Subtype.val '' (A : Set ((𝓡∂ (n + 1)).boundary M))ᶜ) ∪
        inr e.toHomeomorph '' (Subtype.val '' (B : Set ((𝓡∂ (n + 1)).boundary N))ᶜ) := by
  let := chartedSpace c d e
  ext z
  constructor
  · intro hz
    induction z with
    | hl x =>
      obtain ⟨h, hx⟩ := (inl_mem_boundary_iff c d e).1 hz
      exact .inl ⟨x, ⟨⟨x, h⟩, hx, rfl⟩, rfl⟩
    | hr y =>
      obtain ⟨h, hy⟩ := (inr_mem_boundary_iff c d e).1 hz
      exact .inr ⟨y, ⟨⟨y, h⟩, hy, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨x, hx, rfl⟩, rfl⟩ | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · exact (inl_mem_boundary_iff c d e).2 ⟨x.property, hx⟩
    · exact (inr_mem_boundary_iff c d e).2 ⟨y.property, hy⟩

/-- The inclusion of the unglued parts of the boundaries into the boundary of `M ∪_e N`. -/
private def boundaryMap :
    letI := chartedSpace c d e
    Aᶜ.toOpens ⊕ Bᶜ.toOpens → (𝓡∂ (n + 1)).boundary (ComponentPushout e.toHomeomorph) :=
  letI := chartedSpace c d e
  Sum.elim
    ((isLocalDiffeomorph_inl_retainBoundary_compl c d e).restrictBoundary ∘
      (retainBoundaryDiffeomorph k Aᶜ.toOpens).symm)
    ((isLocalDiffeomorph_inr_retainBoundary_compl c d e).restrictBoundary ∘
      (retainBoundaryDiffeomorph k Bᶜ.toOpens).symm)

private theorem coe_boundaryMap_inl (a : Aᶜ.toOpens) :
    letI := chartedSpace c d e
    (boundaryMap c d e (.inl a) : ComponentPushout e.toHomeomorph) =
      inl e.toHomeomorph ((a : (𝓡∂ (n + 1)).boundary M) : M) := by
  let := chartedSpace c d e
  rw [boundaryMap, Sum.elim_inl, Function.comp_apply,
    IsLocalDiffeomorph.coe_restrictBoundary_apply, Function.comp_apply,
    coe_retainBoundaryDiffeomorph_symm_apply]

private theorem coe_boundaryMap_inr (b : Bᶜ.toOpens) :
    letI := chartedSpace c d e
    (boundaryMap c d e (.inr b) : ComponentPushout e.toHomeomorph) =
      inr e.toHomeomorph ((b : (𝓡∂ (n + 1)).boundary N) : N) := by
  let := chartedSpace c d e
  rw [boundaryMap, Sum.elim_inr, Function.comp_apply,
    IsLocalDiffeomorph.coe_restrictBoundary_apply, Function.comp_apply,
    coe_retainBoundaryDiffeomorph_symm_apply]

private theorem isLocalDiffeomorph_boundaryMap :
    letI := chartedSpace c d e
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) k (boundaryMap c d e) := by
  let := chartedSpace c d e
  rintro (a | b)
  · exact (isLocalDiffeomorph_sumInl a).comp_iff_right.1
      (((retainBoundaryDiffeomorph k Aᶜ.toOpens).symm.isLocalDiffeomorph a).comp
        (hg := (isLocalDiffeomorph_inl_retainBoundary_compl c d
          e).isLocalDiffeomorph_restrictBoundary _))
  · exact (isLocalDiffeomorph_sumInr b).comp_iff_right.1
      (((retainBoundaryDiffeomorph k Bᶜ.toOpens).symm.isLocalDiffeomorph b).comp
        (hg := (isLocalDiffeomorph_inr_retainBoundary_compl c d
          e).isLocalDiffeomorph_restrictBoundary _))

private theorem bijective_boundaryMap :
    letI := chartedSpace c d e
    Function.Bijective (boundaryMap c d e) := by
  let := chartedSpace c d e
  constructor
  · have hne (a : Aᶜ.toOpens) (b : Bᶜ.toOpens) :
        boundaryMap c d e (.inl a) ≠ boundaryMap c d e (.inr b) := by
      intro h
      have h := congrArg Subtype.val h
      rw [coe_boundaryMap_inl, coe_boundaryMap_inr] at h
      exact inl_ne_inr_of_mem_retainBoundary_compl _ (coe_mem_retainBoundary_iff.2 a.property) _ h
    rintro (a | b) (a' | b') h
    · have h := congrArg Subtype.val h
      rw [coe_boundaryMap_inl, coe_boundaryMap_inl] at h
      exact congrArg _ (Subtype.ext (Subtype.ext ((isClosedEmbedding_inl _).injective h)))
    · exact (hne a b' h).elim
    · exact (hne a' b h.symm).elim
    · have h := congrArg Subtype.val h
      rw [coe_boundaryMap_inr, coe_boundaryMap_inr] at h
      exact congrArg _ (Subtype.ext (Subtype.ext ((isClosedEmbedding_inr _).injective h)))
  · rintro ⟨z, hz⟩
    induction z with
    | hl x =>
      obtain ⟨h, hx⟩ := (inl_mem_boundary_iff c d e).1 hz
      exact ⟨.inl ⟨⟨x, h⟩, hx⟩, Subtype.ext (coe_boundaryMap_inl c d e _)⟩
    | hr y =>
      obtain ⟨h, hy⟩ := (inr_mem_boundary_iff c d e).1 hz
      exact ⟨.inr ⟨⟨y, h⟩, hy⟩, Subtype.ext (coe_boundaryMap_inr c d e _)⟩

/-- **The boundary of `M ∪_e N` is the disjoint union of the unglued components**: the inclusions of
`M` and `N` give a `C^k` diffeomorphism from `(∂M ∖ A) ⊔ (∂N ∖ B)` onto the boundary of
`M ∪_e N`. -/
def boundaryDiffeomorph :
    letI := chartedSpace c d e
    (Aᶜ.toOpens ⊕ Bᶜ.toOpens) ≃ₘ^k⟮𝓡 n, 𝓡 n⟯
      (𝓡∂ (n + 1)).boundary (ComponentPushout e.toHomeomorph) :=
  letI := chartedSpace c d e
  (isLocalDiffeomorph_boundaryMap c d e).diffeomorphOfBijective (bijective_boundaryMap c d e)

/-- On `∂M ∖ A`, the diffeomorphism onto the boundary of `M ∪_e N` is the inclusion of `M`. -/
@[simp]
theorem coe_boundaryDiffeomorph_inl (a : Aᶜ.toOpens) :
    letI := chartedSpace c d e
    (boundaryDiffeomorph c d e (.inl a) : ComponentPushout e.toHomeomorph) =
      inl e.toHomeomorph ((a : (𝓡∂ (n + 1)).boundary M) : M) := by
  let := chartedSpace c d e
  rw [boundaryDiffeomorph, IsLocalDiffeomorph.coe_diffeomorphOfBijective]
  exact coe_boundaryMap_inl c d e a

/-- On `∂N ∖ B`, the diffeomorphism onto the boundary of `M ∪_e N` is the inclusion of `N`. -/
@[simp]
theorem coe_boundaryDiffeomorph_inr (b : Bᶜ.toOpens) :
    letI := chartedSpace c d e
    (boundaryDiffeomorph c d e (.inr b) : ComponentPushout e.toHomeomorph) =
      inr e.toHomeomorph ((b : (𝓡∂ (n + 1)).boundary N) : N) := by
  let := chartedSpace c d e
  rw [boundaryDiffeomorph, IsLocalDiffeomorph.coe_diffeomorphOfBijective]
  exact coe_boundaryMap_inr c d e b

end ComponentPushout

end TauCeti
