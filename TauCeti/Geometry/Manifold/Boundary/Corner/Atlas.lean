/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Corner.Smooth
public import TauCeti.Geometry.Manifold.Boundary.Collar.Smooth
public import TauCeti.Geometry.Manifold.Instances.EuclideanProd.HalfSpace
public import TauCeti.Geometry.Manifold.Gluing.Basic
public import TauCeti.Geometry.Manifold.Corners.Depth
public import TauCeti.Geometry.Manifold.Boundary.SmoothMap
public import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Geometry.Manifold.Boundary.TangentSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions

/-!
# Rounding the corner of a product of manifolds with boundary

Let `M` and `N` be `C^k` manifolds modelled on the half-spaces `H^(p+1)` and `H^(q+1)`, with
smooth collars `c` of `M` and `d` of `N`. The product `M × N` is a manifold with corners for the
product model `H^(p+1) × H^(q+1)`; its corner is `∂M × ∂N`. This file makes `M × N` a `C^k`
manifold with boundary modelled on the single half-space `H^(p+q+2)`, by rounding the corner.

The atlas is `TauCeti.chartedSpaceOfIsOpenEmbedding` for the cover of `M × N` by three open pieces,
following the construction of the atlas of a manifold glued along its boundary,
`TauCeti.BoundaryPushout.chartedSpace` in `TauCeti.Geometry.Manifold.Gluing.Boundary.Basic`:

* `M° × N` and `M × N°`, charted on `H^(p+q+2)` by `TauCeti.prodHalfSpaceChartedSpace` and
  `TauCeti.halfSpaceProdChartedSpace`, which only rearrange coordinates;
* the corner piece `∂M × ∂N × R`, embedded by `(x, y, z) ↦ (c (x, s), d (y, t))`, where the pair of
  collar depths `(s, t) ∈ [0, 1)²` is read from the point `z` of the rounded square `R`.

The rounded square `TauCeti.roundedSquare` of `TauCeti.Geometry.Manifold.Boundary.Corner.Basic` is
the image of the square `[0, 1)²` of collar depths under complex squaring, the homeomorphism of the
closed quadrant onto the closed half-plane
`TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph`. It is an open subset of the
half-plane `H²`, so the corner piece is charted on `H^(p+q+2)` like a product of the boundaries with
a half-space. Squaring is smooth, and a local diffeomorphism away from the corner `s = t = 0`
(`TauCeti.isLocalDiffeomorphAt_roundedSquareHomeomorph`). Two different pieces only meet away
from `∂M × ∂N`, where each piece is included by a local diffeomorphism into the product manifold,
so the transitions are `C^k` and the rounded atlas is a `C^k` manifold
(`TauCeti.isManifold_roundedChartedSpace`). Whether a point is an interior point does not depend
on the atlas, so the boundary of the rounded product is `∂M × N ∪ M × ∂N`
(`TauCeti.boundary_roundedChartedSpace`). The identity of `M × N` from the product atlas to the
rounded atlas is `C^k` (`TauCeti.contMDiff_id_roundedChartedSpace`). The identity in the other
direction, from the rounded atlas to the product atlas, is a local diffeomorphism away from the
corner (`TauCeti.isLocalDiffeomorphAt_id_roundedChartedSpace`). For `1 ≤ k` it is not
differentiable at the corner, since squaring has zero derivative at the origin
(`TauCeti.hasFDerivAt_quadrantSq_zero`).

## Main definitions

* `TauCeti.roundedChartedSpace c d`: the rounded atlas of `M × N`, modelled on `H^(p+q+2)`.
* `TauCeti.roundedCorner c d`: the corner chart `(∂M × ∂N) × R → M × N`.

## Main results

* `TauCeti.isManifold_roundedChartedSpace`: the rounded atlas of `M × N` is a `C^k` manifold.
* `TauCeti.interior_roundedChartedSpace`, `TauCeti.boundary_roundedChartedSpace`: its interior is
  `M° × N°` and its boundary is `∂M × N ∪ M × ∂N`.
* `TauCeti.contMDiff_id_roundedChartedSpace`: the identity of `M × N` from the product atlas to the
  rounded atlas is `C^k`.
* `TauCeti.roundedBoundaryInl`, `TauCeti.roundedBoundaryInr`: the faces `∂M × N°` and `M° × ∂N`
  of the boundary of the rounded product, as `C^k` maps into it
  (`TauCeti.contMDiff_roundedBoundaryInl`, `TauCeti.contMDiff_roundedBoundaryInr`). Off the
  corner, every boundary point lies on one of them
  (`TauCeti.mem_range_roundedBoundaryInl_or_mem_range_roundedBoundaryInr`). They are open
  embeddings (`TauCeti.isOpenEmbedding_roundedBoundaryInl`,
  `TauCeti.isOpenEmbedding_roundedBoundaryInr`) and `C^k` local diffeomorphisms for every `k`
  (`TauCeti.isLocalDiffeomorph_roundedBoundaryInl`,
  `TauCeti.isLocalDiffeomorph_roundedBoundaryInr`).
* `TauCeti.isLocalDiffeomorphAt_id_roundedChartedSpace`: off `∂M × ∂N`, the identity of `M × N`
  from the rounded atlas to the product atlas is a `C^k` local diffeomorphism.
* `TauCeti.isLocalDiffeomorph_roundedCorner`: the corner chart is a `C^k` local diffeomorphism
  into the rounded product.
* `TauCeti.mdifferentiableAt_id_roundedChartedSpace_iff`: the identity from the rounded atlas to
  the product atlas is differentiable exactly off `∂M × ∂N`
  (`TauCeti.not_mdifferentiableAt_id_roundedChartedSpace` at the corner), that is, off the points
  of depth `2` of the product (`TauCeti.mdifferentiableAt_id_roundedChartedSpace_iff_depth_ne_two`).
* `TauCeti.contMDiff_roundedChartedSpace_of_eventuallyEq`: a map between products that is `C^k`
  for the product atlases is `C^k` for the rounded atlases, if near the corner it reads as a `C^k`
  map in the corner charts.
* `TauCeti.roundedDiffeomorph`: a diffeomorphism for the product atlases that reads as `C^k` maps
  in the corner charts near the corner, in both directions, is a diffeomorphism for the rounded
  atlases.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964).
-/

public noncomputable section

open Set Function Filter TopologicalSpace Topology
open scoped Manifold ContDiff

open TauCeti.EuclideanHalfSpace

namespace TauCeti

/-! ### The pieces of the rounded atlas -/

variable {p q : ℕ} {k : WithTop ℕ∞} {M N : Type*}
  [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (p + 1)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace (q + 1)) N]
  (c : SmoothCollar p k M) (d : SmoothCollar q k N)

namespace RoundedProd

/-- The three open pieces covering `M × N`. -/
private inductive Piece
  | left
  | right
  | corner

variable (p q M N) in
/-- The underlying space of a piece: the interior of `M` times `N`, `M` times the interior of `N`,
and the product of the boundaries times the rounded square of collar depths. -/
private def Piece.carrier : Piece → Type _
  | .left => (𝓡∂ (p + 1)).interior M × N
  | .right => M × (𝓡∂ (q + 1)).interior N
  | .corner => ↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare)

private instance Piece.instTopologicalSpace (j : Piece) :
    TopologicalSpace (Piece.carrier p q M N j) :=
  match j with
  | .left => inferInstanceAs (TopologicalSpace ((𝓡∂ (p + 1)).interior M × N))
  | .right => inferInstanceAs (TopologicalSpace (M × (𝓡∂ (q + 1)).interior N))
  | .corner => inferInstanceAs (TopologicalSpace
      (↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare)))

/-- The charts of the left piece: those of `prodHalfSpaceChartedSpace`, on `H^(p+1+q+1)`, moved to
`H^(p+q+1+1)`. -/
@[instance_reducible]
private def leftChartedSpace :
    ChartedSpace (EuclideanHalfSpace (p + q + 1 + 1)) ((𝓡∂ (p + 1)).interior M × N) :=
  letI := prodHalfSpaceChartedSpace (p := p + 1) (q := q) (M := (𝓡∂ (p + 1)).interior M) (N := N)
  (EuclideanHalfSpace.congrHomeomorph (m := p + 1 + q + 1) (n := p + q + 1 + 1)
    (by omega)).chartedSpaceComp _

/-- The charts of the corner piece. -/
@[instance_reducible]
private def cornerChartedSpace :
    ChartedSpace (EuclideanHalfSpace (p + q + 1 + 1))
      (↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare)) :=
  letI := prodHalfSpaceChartedSpace (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
    (N := roundedSquare)
  prodHalfSpaceChartedSpace (p := p) (q := q + 1)

private instance Piece.instChartedSpace (j : Piece) :
    ChartedSpace (EuclideanHalfSpace (p + q + 1 + 1)) (Piece.carrier p q M N j) :=
  match j with
  | .left => leftChartedSpace
  | .right => halfSpaceProdChartedSpace (p := p) (q := q + 1)
  | .corner => cornerChartedSpace

section IsManifold

variable [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N]

private instance Piece.instIsManifold (j : Piece) :
    IsManifold (𝓡∂ (p + q + 1 + 1)) k (Piece.carrier p q M N j) :=
  match j with
  | .left =>
    letI := prodHalfSpaceChartedSpace (p := p + 1) (q := q) (M := (𝓡∂ (p + 1)).interior M) (N := N)
    haveI := isManifold_prodHalfSpaceChartedSpace (p := p + 1) (q := q)
      (M := (𝓡∂ (p + 1)).interior M) (N := N) k
    (EuclideanHalfSpace.congrDiffeomorph k (m := p + 1 + q + 1) (n := p + q + 1 + 1)
      (by omega)).isManifold_chartedSpaceComp ((𝓡∂ (p + 1)).interior M × N)
  | .right => isManifold_halfSpaceProdChartedSpace (p := p) (q := q + 1) k
  | .corner =>
    haveI := isManifold_boundary (n := p) (k := k) M
    haveI := isManifold_boundary (n := q) (k := k) N
    letI := prodHalfSpaceChartedSpace (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
      (N := roundedSquare)
    haveI := isManifold_prodHalfSpaceChartedSpace (p := q) (q := 1)
      (M := ↥((𝓡∂ (q + 1)).boundary N)) (N := roundedSquare) k
    isManifold_prodHalfSpaceChartedSpace (p := p) (q := q + 1) k

end IsManifold

/-- The collar depths of a point of the rounded square. -/
private def depths (z : roundedSquare) : normalIioOpens 1 × normalIioOpens 1 :=
  roundedSquareHomeomorph.symm z

/-- The open embeddings of the pieces into `M × N`. -/
private def pieceMap : (j : Piece) → Piece.carrier p q M N j → M × N
  | .left => fun x ↦ (x.1.val, x.2)
  | .right => fun x ↦ (x.1, x.2.val)
  | .corner => fun x ↦ (c (x.1, (depths x.2.2).1), d (x.2.1, (depths x.2.2).2))

/-- The corner piece is homeomorphic to the product of the domains of the two collars. -/
private def cornerHomeomorph :
    ↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare) ≃ₜ
      (↥((𝓡∂ (p + 1)).boundary M) × normalIioOpens 1) ×
        (↥((𝓡∂ (q + 1)).boundary N) × normalIioOpens 1) :=
  ((Homeomorph.refl _).prodCongr ((Homeomorph.refl _).prodCongr roundedSquareHomeomorph.symm)).trans
    ((Homeomorph.prodAssoc _ _ _).symm.trans (Homeomorph.prodProdProdComm _ _ _ _))

private theorem pieceMap_left_eq : pieceMap c d .left = Prod.map Subtype.val id :=
  rfl

private theorem pieceMap_right_eq : pieceMap c d .right = Prod.map id Subtype.val :=
  rfl

private theorem pieceMap_corner_eq :
    pieceMap c d .corner = Prod.map c d ∘ cornerHomeomorph := by
  funext x
  rfl

private theorem isOpenEmbedding_pieceMap : ∀ j, IsOpenEmbedding (pieceMap c d j)
  | .left =>
    (((𝓡∂ (p + 1)).isOpen_interior_of_finiteDimensional M).isOpenEmbedding_subtypeVal).prodMap
      IsOpenEmbedding.id
  | .right => IsOpenEmbedding.id.prodMap
      (((𝓡∂ (q + 1)).isOpen_interior_of_finiteDimensional N).isOpenEmbedding_subtypeVal)
  | .corner => by
    rw [pieceMap_corner_eq]
    exact (c.isOpenEmbedding.prodMap d.isOpenEmbedding).comp cornerHomeomorph.isOpenEmbedding

private theorem exists_pieceMap_eq (z : M × N) : ∃ j y, pieceMap c d j y = z := by
  by_cases hm : z.1 ∈ (𝓡∂ (p + 1)).interior M
  · exact ⟨.left, (⟨z.1, hm⟩, z.2), rfl⟩
  by_cases hn : z.2 ∈ (𝓡∂ (q + 1)).interior N
  · exact ⟨.right, (z.1, ⟨z.2, hn⟩), rfl⟩
  rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hm hn
  refine ⟨.corner, (⟨z.1, hm⟩, (⟨z.2, hn⟩,
    roundedSquareHomeomorph (normalIioOpensZero one_pos, normalIioOpensZero one_pos))), ?_⟩
  simp only [pieceMap, depths, Homeomorph.symm_apply_apply, SmoothCollar.apply_zero]

/-- The images of the left and right pieces avoid the product of the boundaries. -/
private theorem pieceMap_notMem_boundary_prod_of_ne_corner {j : Piece} (hj : j ≠ .corner)
    (x : Piece.carrier p q M N j) :
    pieceMap c d j x ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) := by
  rintro ⟨h₁, h₂⟩
  match j, hj with
  | .left, _ => exact (𝓡∂ (p + 1)).disjoint_interior_boundary.notMem_of_mem_left x.1.property h₁
  | .right, _ => exact (𝓡∂ (q + 1)).disjoint_interior_boundary.notMem_of_mem_left x.2.property h₂

private theorem cornerHomeomorph_apply
    (x : ↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare)) :
    cornerHomeomorph x = ((x.1, (depths x.2.2).1), (x.2.1, (depths x.2.2).2)) :=
  rfl

variable (p q k M N) in
/-- The charts of the corner piece, compared with the product charts of its three factors: the
identity, as a diffeomorphism. -/
private def cornerChartDiffeo :
    letI := cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
    (↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare)) ≃ₘ^k⟮
      𝓡∂ (p + q + 1 + 1), (𝓡 p).prod ((𝓡 q).prod (𝓡∂ (1 + 1)))⟯
      (↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare)) :=
  letI := prodHalfSpaceChartedSpace (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
    (N := roundedSquare)
  letI := prodHalfSpaceChartedSpace (p := p) (q := q + 1) (M := ↥((𝓡∂ (p + 1)).boundary M))
    (N := ↥((𝓡∂ (q + 1)).boundary N) × roundedSquare)
  (prodHalfSpaceDiffeomorph (p := p) (q := q + 1) (M := ↥((𝓡∂ (p + 1)).boundary M))
    (N := ↥((𝓡∂ (q + 1)).boundary N) × roundedSquare) k).trans
    (Diffeomorph.prodCongrOfModels (Diffeomorph.refl (𝓡 p) ↥((𝓡∂ (p + 1)).boundary M) k)
      (prodHalfSpaceDiffeomorph (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
        (N := roundedSquare) k))

private theorem coe_cornerChartDiffeo : ⇑(cornerChartDiffeo p q k M N) = id := by
  funext x
  simp only [cornerChartDiffeo, Diffeomorph.coe_trans, comp_apply,
    Diffeomorph.coe_prodCongrOfModels, coe_prodHalfSpaceDiffeomorph, Diffeomorph.coe_refl,
    Prod.map_id, id_eq]

private theorem coe_cornerChartDiffeo_symm :
    letI := cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
    ⇑(cornerChartDiffeo p q k M N).symm = id := by
  let _ := cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
  funext x
  simp only [cornerChartDiffeo, Diffeomorph.symm_trans', Diffeomorph.coe_trans, comp_apply,
    Diffeomorph.prodCongrOfModels_symm, Diffeomorph.coe_prodCongrOfModels,
    coe_prodHalfSpaceDiffeomorph_symm, Diffeomorph.symm_refl, Diffeomorph.coe_refl, Prod.map_id,
    id_eq]

variable (p q k M N) in
/-- Regrouping the factors of the corner piece, with its depths unrounded, as
`(∂M × [0, 1)) × (∂N × [0, 1))`. -/
private def cornerRegroup :
    (↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) ×
      (normalIioOpens 1 × normalIioOpens 1))) ≃ₘ^k⟮
      (𝓡 p).prod ((𝓡 q).prod ((𝓡∂ 1).prod (𝓡∂ 1))), ((𝓡 p).prod (𝓡∂ 1)).prod ((𝓡 q).prod (𝓡∂ 1))⟯
      ((↥((𝓡∂ (p + 1)).boundary M) × normalIioOpens 1) ×
        (↥((𝓡∂ (q + 1)).boundary N) × normalIioOpens 1)) :=
  (Diffeomorph.prodAssocOfModels (𝓡 p) (𝓡 q) ((𝓡∂ 1).prod (𝓡∂ 1))
    ↥((𝓡∂ (p + 1)).boundary M) ↥((𝓡∂ (q + 1)).boundary N)
    (normalIioOpens 1 × normalIioOpens 1) k).symm.trans
    (Diffeomorph.prodProdProdComm (𝓡 p) (𝓡 q) (𝓡∂ 1) (𝓡∂ 1) ↥((𝓡∂ (p + 1)).boundary M)
      ↥((𝓡∂ (q + 1)).boundary N) (normalIioOpens 1) (normalIioOpens 1) k)

private theorem cornerRegroup_apply
    (y : ↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) ×
      (normalIioOpens 1 × normalIioOpens 1))) :
    cornerRegroup p q k M N y = ((y.1, y.2.2.1), (y.2.1, y.2.2.2)) := by
  simp only [cornerRegroup, Diffeomorph.coe_trans, comp_apply,
    Diffeomorph.prodAssocOfModels_symm_apply, Diffeomorph.coe_prodProdProdComm,
    Equiv.prodProdProdComm_apply]

/-- The identification of the corner piece with the product of the domains of the collars, read
in charts: compare with the product charts, unround the depths, and regroup the factors. -/
private theorem coe_cornerHomeomorph :
    ⇑(cornerHomeomorph (p := p) (q := q) (M := M) (N := N)) =
      cornerRegroup p q k M N ∘ Prod.map id (Prod.map id roundedSquareHomeomorph.symm) ∘
        cornerChartDiffeo p q k M N := by
  funext x
  simp only [comp_apply, coe_cornerChartDiffeo, id_eq, Prod.map_fst, Prod.map_snd,
    cornerRegroup_apply, cornerHomeomorph_apply, depths]

private theorem coe_cornerHomeomorph_symm :
    letI := cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
    ⇑(cornerHomeomorph (p := p) (q := q) (M := M) (N := N)).symm =
      (cornerChartDiffeo p q k M N).symm ∘ Prod.map id (Prod.map id roundedSquareHomeomorph) ∘
        (cornerRegroup p q k M N).symm := by
  let _ := cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
  funext w
  rw [Homeomorph.symm_apply_eq, coe_cornerHomeomorph (k := k)]
  obtain ⟨⟨a, b, z⟩, rfl⟩ : ∃ y, cornerRegroup p q k M N y = w :=
    ⟨_, (cornerRegroup p q k M N).apply_symm_apply w⟩
  simp only [comp_apply, Diffeomorph.apply_symm_apply, Diffeomorph.symm_apply_apply,
    Prod.map_apply, id_eq, Homeomorph.symm_apply_apply]

section IsManifold

variable [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N]

omit [IsManifold (𝓡∂ (q + 1)) k N] in
/-- The left piece is included by a `C^k` local diffeomorphism into the product manifold. -/
private theorem isLocalDiffeomorph_pieceMap_left :
    IsLocalDiffeomorph (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) k
      (pieceMap c d .left) := by
  let _ := prodHalfSpaceChartedSpace (p := p + 1) (q := q) (M := (𝓡∂ (p + 1)).interior M) (N := N)
  let D₁ := (EuclideanHalfSpace.congrDiffeomorph k (m := p + 1 + q + 1) (n := p + q + 1 + 1)
    (by omega)).chartedSpaceCompDiffeomorph ((𝓡∂ (p + 1)).interior M × N)
  let D₂ := prodHalfSpaceDiffeomorph (p := p + 1) (q := q) (M := (𝓡∂ (p + 1)).interior M)
    (N := N) k
  have hV : IsLocalDiffeomorph ((𝓡 (p + 1)).prod (𝓡∂ (q + 1)))
      ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) k
      (Prod.map (Subtype.val : (𝓡∂ (p + 1)).interior M → M) (id : N → N)) :=
    (𝓡∂ (p + 1)).isLocalDiffeomorph_subtypeVal_interior.prodMap
      (Diffeomorph.refl (𝓡∂ (q + 1)) N k).isLocalDiffeomorph
  have h : (Prod.map (Subtype.val : (𝓡∂ (p + 1)).interior M → M) (id : N → N) ∘ D₂) ∘ D₁ =
      Prod.map Subtype.val id := by
    simp only [D₁, D₂, coe_prodHalfSpaceDiffeomorph, Diffeomorph.coe_chartedSpaceCompDiffeomorph,
      comp_id]
  let _ := leftChartedSpace (p := p) (q := q) (M := M) (N := N)
  intro x
  have := (D₁.isLocalDiffeomorph x).comp _ _ ((D₂.isLocalDiffeomorph _).comp _ _ (hV _))
  rw [h] at this
  rw [pieceMap_left_eq]
  exact this

omit [IsManifold (𝓡∂ (p + 1)) k M] in
/-- The right piece is included by a `C^k` local diffeomorphism into the product manifold. -/
private theorem isLocalDiffeomorph_pieceMap_right :
    IsLocalDiffeomorph (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) k
      (pieceMap c d .right) := by
  let _ := halfSpaceProdChartedSpace (p := p) (q := q + 1) (M := M) (N := (𝓡∂ (q + 1)).interior N)
  let D := halfSpaceProdDiffeomorph (p := p) (q := q + 1) (M := M)
    (N := (𝓡∂ (q + 1)).interior N) k
  have hV : IsLocalDiffeomorph ((𝓡∂ (p + 1)).prod (𝓡 (q + 1)))
      ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) k
      (Prod.map (id : M → M) (Subtype.val : (𝓡∂ (q + 1)).interior N → N)) :=
    (Diffeomorph.refl (𝓡∂ (p + 1)) M k).isLocalDiffeomorph.prodMap
      (𝓡∂ (q + 1)).isLocalDiffeomorph_subtypeVal_interior
  have h : Prod.map (id : M → M) (Subtype.val : (𝓡∂ (q + 1)).interior N → N) ∘ D =
      Prod.map id Subtype.val := by
    simp only [D, coe_halfSpaceProdDiffeomorph, comp_id]
  intro x
  have := (D.isLocalDiffeomorph x).comp _ _ (hV _)
  rw [h] at this
  rw [pieceMap_right_eq]
  exact this

omit [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N] in
/-- Off the corner of the square of collar depths, the corner piece is included by a `C^k` local
diffeomorphism into the product manifold. -/
private theorem isLocalDiffeomorphAt_pieceMap_corner {x : Piece.carrier p q M N .corner}
    (hx : ((depths x.2.2).1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨
      ((depths x.2.2).2 : EuclideanHalfSpace 1).val 0 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) k
      (pieceMap c d .corner) x := by
  let _ := cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
  -- Unrounding the corner, off the corner.
  have h₃ : IsLocalDiffeomorphAt ((𝓡 p).prod ((𝓡 q).prod (𝓡∂ (1 + 1))))
      ((𝓡 p).prod ((𝓡 q).prod ((𝓡∂ 1).prod (𝓡∂ 1)))) k
      (Prod.map id (Prod.map id roundedSquareHomeomorph.symm)) (cornerChartDiffeo p q k M N x) := by
    rw [coe_cornerChartDiffeo]
    exact ((Diffeomorph.refl (𝓡 p) _ k).isLocalDiffeomorph _).prodMap
      (((Diffeomorph.refl (𝓡 q) _ k).isLocalDiffeomorph _).prodMap
        (isLocalDiffeomorphAt_roundedSquareHomeomorph_symm hx))
  have := ((cornerChartDiffeo p q k M N).isLocalDiffeomorph x).comp _ _ (h₃.comp _ _
    (((cornerRegroup p q k M N).isLocalDiffeomorph _).comp _ _
      ((c.isLocalDiffeomorph.prodMap d.isLocalDiffeomorph) _)))
  rw [pieceMap_corner_eq, coe_cornerHomeomorph (k := k)]
  exact this

omit [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N] in
/-- Out of the product of the domains of the two collars, the inverse of the identification with
the corner piece is `C^k`: it rounds the collar depths. -/
private theorem contMDiff_cornerHomeomorph_symm :
    letI := cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
    ContMDiff (((𝓡 p).prod (𝓡∂ 1)).prod ((𝓡 q).prod (𝓡∂ 1))) (𝓡∂ (p + q + 1 + 1)) k
      (cornerHomeomorph (p := p) (q := q) (M := M) (N := N)).symm := by
  let _ := cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
  rw [coe_cornerHomeomorph_symm (k := k)]
  exact (cornerChartDiffeo p q k M N).symm.contMDiff.comp
    ((contMDiff_id.prodMap (contMDiff_id.prodMap contMDiff_roundedSquareHomeomorph)).comp
      (cornerRegroup p q k M N).symm.contMDiff)

/-- Away from the product of the boundaries, every piece is included by a `C^k` local
diffeomorphism into the product manifold `M × N`. -/
private theorem isLocalDiffeomorphAt_pieceMap {j : Piece} {x : Piece.carrier p q M N j}
    (hx : pieceMap c d j x ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)) :
    IsLocalDiffeomorphAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) k
      (pieceMap c d j) x := by
  match j with
  | .left => exact isLocalDiffeomorph_pieceMap_left c d x
  | .right => exact isLocalDiffeomorph_pieceMap_right c d x
  | .corner =>
    exact isLocalDiffeomorphAt_pieceMap_corner c d
      ((c.prodMk_notMem_boundary_prod_iff d (x.1, _) (x.2.1, _)).1 hx)

/-- The transitions between the pieces are `C^k`. -/
private theorem exists_transition (j j' : Piece) (x : Piece.carrier p q M N j)
    (y : Piece.carrier p q M N j') (hxy : pieceMap c d j x = pieceMap c d j' y) :
    ∃ T : Piece.carrier p q M N j → Piece.carrier p q M N j',
      ContMDiffAt (𝓡∂ (p + q + 1 + 1)) (𝓡∂ (p + q + 1 + 1)) k T x ∧
        pieceMap c d j' ∘ T =ᶠ[𝓝 x] pieceMap c d j := by
  by_cases hjj : j = j'
  · subst hjj
    obtain rfl := (isOpenEmbedding_pieceMap c d j).injective hxy
    exact ⟨id, contMDiffAt_id, Eventually.of_forall fun _ ↦ rfl⟩
  -- Two different pieces meet away from the product of the boundaries.
  have hx : pieceMap c d j x ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) := by
    by_cases hj : j = .corner
    · subst hj
      rw [hxy]
      exact pieceMap_notMem_boundary_prod_of_ne_corner c d (Ne.symm hjj) y
    · exact pieceMap_notMem_boundary_prod_of_ne_corner c d hj x
  have hy : pieceMap c d j' y ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) := by
    rwa [← hxy]
  have hx' := isLocalDiffeomorphAt_pieceMap c d hx
  have hy' := isLocalDiffeomorphAt_pieceMap c d hy
  refine ⟨hy'.localInverse ∘ pieceMap c d j, ?_, ?_⟩
  · exact (hxy ▸ hy'.contMDiffAt_localInverse).comp x hx'.contMDiffAt
  · exact (hxy ▸ hy'.localInverse_eventuallyEq_right).comp_tendsto hx'.contMDiffAt.continuousAt

end IsManifold

end RoundedProd

open RoundedProd in
/-- **The rounded atlas of `M × N`**, modelled on the half-space `H^(p+q+2)`. -/
@[instance_reducible]
def roundedChartedSpace : ChartedSpace (EuclideanHalfSpace (p + q + 1 + 1)) (M × N) :=
  chartedSpaceOfIsOpenEmbedding (isOpenEmbedding_pieceMap c d) (exists_pieceMap_eq c d)

/-- **The interior of the rounded product** is the product of the interiors: whether a point is an
interior point does not depend on the atlas, by invariance of domain. -/
theorem interior_roundedChartedSpace :
    letI := roundedChartedSpace c d
    (𝓡∂ (p + q + 1 + 1)).interior (M × N) =
      (𝓡∂ (p + 1)).interior M ×ˢ (𝓡∂ (q + 1)).interior N := by
  let _ := roundedChartedSpace c d
  rw [← ModelWithCorners.interior_prod]
  ext z
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin (p + q + 1 + 1))) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (p + 1)) × EuclideanSpace ℝ (Fin (q + 1))) := by
    simp only [Module.finrank_prod, finrank_euclideanSpace_fin]
    omega
  exact (Homeomorph.refl (M × N)).toOpenPartialHomeomorph.isInteriorPoint_iff
    (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) hdim (mem_univ z)

/-- **The boundary of the rounded product** is `∂M × N ∪ M × ∂N`. -/
theorem boundary_roundedChartedSpace :
    letI := roundedChartedSpace c d
    (𝓡∂ (p + q + 1 + 1)).boundary (M × N) =
      (𝓡∂ (p + 1)).boundary M ×ˢ univ ∪ univ ×ˢ (𝓡∂ (q + 1)).boundary N := by
  let _ := roundedChartedSpace c d
  rw [← ModelWithCorners.compl_interior, interior_roundedChartedSpace,
    ← ModelWithCorners.compl_interior, ← ModelWithCorners.compl_interior, compl_prod_eq_union]

/-- **The rounded product of two `C^k` manifolds with boundary is a `C^k` manifold** modelled on
the half-space `H^(p+q+2)`. -/
theorem isManifold_roundedChartedSpace [IsManifold (𝓡∂ (p + 1)) k M]
    [IsManifold (𝓡∂ (q + 1)) k N] :
    letI := roundedChartedSpace c d
    IsManifold (𝓡∂ (p + q + 1 + 1)) k (M × N) :=
  isManifold_chartedSpaceOfIsOpenEmbedding _ _ (RoundedProd.exists_transition c d)

/-- **Away from the corner `∂M × ∂N`, the rounded atlas is the product atlas**: the identity of
`M × N`, from the rounded charts to the product charts, is a `C^k` local diffeomorphism at every
point outside `∂M × ∂N`. -/
theorem isLocalDiffeomorphAt_id_roundedChartedSpace [IsManifold (𝓡∂ (p + 1)) k M]
    [IsManifold (𝓡∂ (q + 1)) k N] {z : M × N}
    (hz : z ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)) :
    letI := roundedChartedSpace c d
    IsLocalDiffeomorphAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) k id z := by
  let _ := roundedChartedSpace c d
  obtain ⟨j, y, rfl⟩ := RoundedProd.exists_pieceMap_eq c d z
  have hR := isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (n := k)
    (I := 𝓡∂ (p + q + 1 + 1)) (RoundedProd.isOpenEmbedding_pieceMap c d)
    (RoundedProd.exists_pieceMap_eq c d) (RoundedProd.exists_transition c d) j y
  have hP : IsLocalDiffeomorphAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) k
      (id ∘ RoundedProd.pieceMap c d j) y :=
    RoundedProd.isLocalDiffeomorphAt_pieceMap c d hz
  exact hP.of_comp_right hR

/-- **The identity of `M × N` from the product atlas to the rounded atlas is `C^k`.** -/
theorem contMDiff_id_roundedChartedSpace [IsManifold (𝓡∂ (p + 1)) k M]
    [IsManifold (𝓡∂ (q + 1)) k N] :
    letI := roundedChartedSpace c d
    ContMDiff ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (𝓡∂ (p + q + 1 + 1)) k (id : M × N → M × N) := by
  let _ := roundedChartedSpace c d
  intro z
  by_cases hz : z ∈ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)
  · -- Near the corner, invert the collars and round their depths.
    obtain ⟨hz₁, hz₂⟩ := hz
    have hc := c.isLocalDiffeomorph (⟨z.1, hz₁⟩, normalIioOpensZero one_pos)
    have hd := d.isLocalDiffeomorph (⟨z.2, hz₂⟩, normalIioOpensZero one_pos)
    have e₁ : c (⟨z.1, hz₁⟩, normalIioOpensZero one_pos) = z.1 := c.apply_zero _
    have e₂ : d (⟨z.2, hz₂⟩, normalIioOpensZero one_pos) = z.2 := d.apply_zero _
    let T : M × N → RoundedProd.Piece.carrier p q M N .corner := fun w ↦
      RoundedProd.cornerHomeomorph.symm (hc.localInverse w.1, hd.localInverse w.2)
    let _ := RoundedProd.cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
    have hc' := hc.contMDiffAt_localInverse
    have hd' := hd.contMDiffAt_localInverse
    rw [e₁] at hc'
    rw [e₂] at hd'
    have hT : ContMDiffAt ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (𝓡∂ (p + q + 1 + 1)) k T z :=
      (RoundedProd.contMDiff_cornerHomeomorph_symm _).comp z (hc'.prodMap hd')
    have hφ := isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (n := k)
      (I := 𝓡∂ (p + q + 1 + 1)) (RoundedProd.isOpenEmbedding_pieceMap c d)
      (RoundedProd.exists_pieceMap_eq c d) (RoundedProd.exists_transition c d) .corner (T z)
    have heq : RoundedProd.pieceMap c d .corner ∘ T =ᶠ[𝓝 z] id := by
      have h := hc.localInverse_eventuallyEq_right.prodMap hd.localInverse_eventuallyEq_right
      rw [← nhds_prod_eq, e₁, e₂] at h
      filter_upwards [h] with w hw
      rw [comp_apply, RoundedProd.pieceMap_corner_eq, comp_apply, Homeomorph.apply_symm_apply]
      exact hw
    exact (hφ.contMDiffAt.comp z hT).congr_of_eventuallyEq heq.symm
  · -- Away from the corner, invert the comparison local diffeomorphism.
    have h := isLocalDiffeomorphAt_id_roundedChartedSpace c d hz
    exact h.contMDiffAt_localInverse.congr_of_eventuallyEq h.localInverse_eventuallyEq_right.symm

/-! ### The faces of the boundary -/

/-- The face `∂M × N°` of the rounded product, as a map into its boundary. -/
def roundedBoundaryInl :
    letI := roundedChartedSpace c d
    (𝓡∂ (p + 1)).boundary M × (𝓡∂ (q + 1)).interior N →
      (𝓡∂ (p + q + 1 + 1)).boundary (M × N) :=
  letI := roundedChartedSpace c d
  fun w ↦ ⟨(w.1, w.2), by
    rw [boundary_roundedChartedSpace]
    exact Or.inl ⟨w.1.property, trivial⟩⟩

/-- The inclusion of `∂M × N°` into the boundary of the rounded product is the inclusion of the
points. -/
@[simp]
theorem coe_roundedBoundaryInl
    (w : (𝓡∂ (p + 1)).boundary M × (𝓡∂ (q + 1)).interior N) :
    letI := roundedChartedSpace c d
    (roundedBoundaryInl c d w : M × N) = ((w.1 : M), (w.2 : N)) :=
  by unfold roundedBoundaryInl; rfl

/-- The inclusion of the face `∂M × N°` into the boundary of the rounded product is `C^k`. -/
theorem contMDiff_roundedBoundaryInl [IsManifold (𝓡∂ (p + 1)) k M]
    [IsManifold (𝓡∂ (q + 1)) k N] :
    letI := roundedChartedSpace c d
    ContMDiff ((𝓡 p).prod (𝓡 (q + 1))) (𝓡 (p + q + 1)) k (roundedBoundaryInl c d) := by
  let _ := roundedChartedSpace c d
  refine contMDiff_iff_comp_subtypeVal_boundary.2 ?_
  rw [show Subtype.val ∘ roundedBoundaryInl c d = id ∘ Prod.map Subtype.val Subtype.val from
    funext (coe_roundedBoundaryInl c d)]
  exact (contMDiff_id_roundedChartedSpace c d).comp
    (contMDiff_subtypeVal_boundary.prodMap (𝓡∂ (q + 1)).contMDiff_subtypeVal_interior)

/-- The face `M° × ∂N` of the rounded product, as a map into its boundary. -/
def roundedBoundaryInr :
    letI := roundedChartedSpace c d
    (𝓡∂ (p + 1)).interior M × (𝓡∂ (q + 1)).boundary N →
      (𝓡∂ (p + q + 1 + 1)).boundary (M × N) :=
  letI := roundedChartedSpace c d
  fun w ↦ ⟨(w.1, w.2), by
    rw [boundary_roundedChartedSpace]
    exact Or.inr ⟨trivial, w.2.property⟩⟩

/-- The inclusion of `M° × ∂N` into the boundary of the rounded product is the inclusion of the
points. -/
@[simp]
theorem coe_roundedBoundaryInr
    (w : (𝓡∂ (p + 1)).interior M × (𝓡∂ (q + 1)).boundary N) :
    letI := roundedChartedSpace c d
    (roundedBoundaryInr c d w : M × N) = ((w.1 : M), (w.2 : N)) :=
  by unfold roundedBoundaryInr; rfl

/-- The inclusion of the face `M° × ∂N` into the boundary of the rounded product is `C^k`. -/
theorem contMDiff_roundedBoundaryInr [IsManifold (𝓡∂ (p + 1)) k M]
    [IsManifold (𝓡∂ (q + 1)) k N] :
    letI := roundedChartedSpace c d
    ContMDiff ((𝓡 (p + 1)).prod (𝓡 q)) (𝓡 (p + q + 1)) k (roundedBoundaryInr c d) := by
  let _ := roundedChartedSpace c d
  refine contMDiff_iff_comp_subtypeVal_boundary.2 ?_
  rw [show Subtype.val ∘ roundedBoundaryInr c d = id ∘ Prod.map Subtype.val Subtype.val from
    funext (coe_roundedBoundaryInr c d)]
  exact (contMDiff_id_roundedChartedSpace c d).comp
    ((𝓡∂ (p + 1)).contMDiff_subtypeVal_interior.prodMap contMDiff_subtypeVal_boundary)

/-- A boundary point of the rounded product lies on the face `∂M × N°` exactly when its second
coordinate is an interior point of `N`. -/
theorem mem_range_roundedBoundaryInl_iff
    (z : letI := roundedChartedSpace c d; (𝓡∂ (p + q + 1 + 1)).boundary (M × N)) :
    letI := roundedChartedSpace c d
    z ∈ range (roundedBoundaryInl c d) ↔ (z : M × N).2 ∈ (𝓡∂ (q + 1)).interior N := by
  let _ := roundedChartedSpace c d
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    rw [coe_roundedBoundaryInl]
    exact w.2.property
  have h := (boundary_roundedChartedSpace c d).subset z.property
  have h₁ : (z : M × N).1 ∈ (𝓡∂ (p + 1)).boundary M := h.elim (fun h ↦ h.1) fun h ↦
    ((𝓡∂ (q + 1)).disjoint_interior_boundary.notMem_of_mem_left hz h.2).elim
  exact ⟨(⟨_, h₁⟩, ⟨_, hz⟩), Subtype.ext (coe_roundedBoundaryInl c d _)⟩

/-- A boundary point of the rounded product lies on the face `M° × ∂N` exactly when its first
coordinate is an interior point of `M`. -/
theorem mem_range_roundedBoundaryInr_iff
    (z : letI := roundedChartedSpace c d; (𝓡∂ (p + q + 1 + 1)).boundary (M × N)) :
    letI := roundedChartedSpace c d
    z ∈ range (roundedBoundaryInr c d) ↔ (z : M × N).1 ∈ (𝓡∂ (p + 1)).interior M := by
  let _ := roundedChartedSpace c d
  refine ⟨?_, fun hz ↦ ?_⟩
  · rintro ⟨w, rfl⟩
    rw [coe_roundedBoundaryInr]
    exact w.1.property
  have h := (boundary_roundedChartedSpace c d).subset z.property
  have h₂ : (z : M × N).2 ∈ (𝓡∂ (q + 1)).boundary N := h.elim (fun h ↦
    ((𝓡∂ (p + 1)).disjoint_interior_boundary.notMem_of_mem_left hz h.1).elim) fun h ↦ h.2
  exact ⟨(⟨_, hz⟩, ⟨_, h₂⟩), Subtype.ext (coe_roundedBoundaryInr c d _)⟩

/-- **The two faces cover the boundary off the corner**: a boundary point of the rounded product
outside `∂M × ∂N` lies on the face `∂M × N°` or on the face `M° × ∂N`. -/
theorem mem_range_roundedBoundaryInl_or_mem_range_roundedBoundaryInr
    (z : letI := roundedChartedSpace c d; (𝓡∂ (p + q + 1 + 1)).boundary (M × N))
    (hz : (z : M × N) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)) :
    letI := roundedChartedSpace c d
    z ∈ range (roundedBoundaryInl c d) ∨ z ∈ range (roundedBoundaryInr c d) := by
  let _ := roundedChartedSpace c d
  by_cases h₂ : (z : M × N).2 ∈ (𝓡∂ (q + 1)).interior N
  · exact Or.inl ((mem_range_roundedBoundaryInl_iff c d z).2 h₂)
  · refine Or.inr ((mem_range_roundedBoundaryInr_iff c d z).2 ?_)
    rw [← ModelWithCorners.compl_boundary] at h₂ ⊢
    exact fun h₁ ↦ hz ⟨h₁, not_not.1 h₂⟩

/-- The face `∂M × N°` is an open embedding into the boundary of the rounded product. -/
theorem isOpenEmbedding_roundedBoundaryInl :
    letI := roundedChartedSpace c d
    IsOpenEmbedding (roundedBoundaryInl c d) := by
  let _ := roundedChartedSpace c d
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 ?_, ?_⟩
  · rw [show Subtype.val ∘ roundedBoundaryInl c d = Prod.map Subtype.val Subtype.val from
      funext (coe_roundedBoundaryInl c d)]
    exact IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  · rw [show range (roundedBoundaryInl c d) =
        (fun z : (𝓡∂ (p + q + 1 + 1)).boundary (M × N) ↦ (z : M × N).2) ⁻¹'
          (𝓡∂ (q + 1)).interior N from
      ext (mem_range_roundedBoundaryInl_iff c d)]
    exact ((𝓡∂ (q + 1)).isOpen_interior_of_finiteDimensional N).preimage
      (continuous_snd.comp continuous_subtypeVal)

/-- The face `M° × ∂N` is an open embedding into the boundary of the rounded product. -/
theorem isOpenEmbedding_roundedBoundaryInr :
    letI := roundedChartedSpace c d
    IsOpenEmbedding (roundedBoundaryInr c d) := by
  let _ := roundedChartedSpace c d
  refine ⟨IsEmbedding.subtypeVal.of_comp_iff.1 ?_, ?_⟩
  · rw [show Subtype.val ∘ roundedBoundaryInr c d = Prod.map Subtype.val Subtype.val from
      funext (coe_roundedBoundaryInr c d)]
    exact IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal
  · rw [show range (roundedBoundaryInr c d) =
        (fun z : (𝓡∂ (p + q + 1 + 1)).boundary (M × N) ↦ (z : M × N).1) ⁻¹'
          (𝓡∂ (p + 1)).interior M from
      ext (mem_range_roundedBoundaryInr_iff c d)]
    exact ((𝓡∂ (p + 1)).isOpen_interior_of_finiteDimensional M).preimage
      (continuous_fst.comp continuous_subtypeVal)

section LocalDiffeomorph

attribute [local instance] isManifold_boundary

variable [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N] (hk : 1 ≤ k)

include hk in
/-- Off the corner, a map `F` into the boundary of the rounded product whose underlying map is,
near `w`, a product `fA × fB` of maps differentiable at `w` with injective derivatives there has
invertible derivative at `w`, read in the product atlas as the product of the derivatives of `fA`
and `fB`. -/
theorem exists_mfderiv_roundedBoundary_eq_prodMap {EA HA A EB HB B : Type*}
    [NormedAddCommGroup EA] [NormedSpace ℝ EA] [TopologicalSpace HA]
    {IA : ModelWithCorners ℝ EA HA} [TopologicalSpace A] [ChartedSpace HA A]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
    {IB : ModelWithCorners ℝ EB HB} [TopologicalSpace B] [ChartedSpace HB B]
    {fA : A → M} {fB : B → N} (w : A × B) (hA : MDifferentiableAt IA (𝓡∂ (p + 1)) fA w.1)
    (hB : MDifferentiableAt IB (𝓡∂ (q + 1)) fB w.2)
    (hAi : Injective (mfderiv IA (𝓡∂ (p + 1)) fA w.1))
    (hBi : Injective (mfderiv IB (𝓡∂ (q + 1)) fB w.2))
    (hdim : Module.finrank ℝ EA + Module.finrank ℝ EB = p + q + 1)
    (hz : (fA w.1, fB w.2) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)) :
    letI := roundedChartedSpace c d
    ∀ F : A × B → (𝓡∂ (p + q + 1 + 1)).boundary (M × N),
      (∀ᶠ w' in 𝓝 w, (F w' : M × N) = (fA w'.1, fB w'.2)) →
      ∃ Dj : TangentSpace (IA.prod IB) w ≃L[ℝ] TangentSpace (𝓡 (p + q + 1)) (F w),
        (Dj : TangentSpace (IA.prod IB) w →L[ℝ] TangentSpace (𝓡 (p + q + 1)) (F w)) =
          mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w ∧
        ∀ t, mfderiv (𝓡 (p + q + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)))
          (fun u : (𝓡∂ (p + q + 1 + 1)).boundary (M × N) ↦ id (u : M × N)) (F w)
            (mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w t) =
          ((mfderiv IA (𝓡∂ (p + 1)) fA w.1).prodMap (mfderiv IB (𝓡∂ (q + 1)) fB w.2)) t := by
  have : FiniteDimensional ℝ EA := .of_injective (mfderiv IA (𝓡∂ (p + 1)) fA w.1).toLinearMap hAi
  have : FiniteDimensional ℝ EB := .of_injective (mfderiv IB (𝓡∂ (q + 1)) fB w.2).toLinearMap hBi
  let _ := roundedChartedSpace c d
  have := (isManifold_roundedChartedSpace c d).of_le hk
  intro F hF
  have hk0 : k ≠ 0 := ENat.one_le_iff_ne_zero_withTop.mp hk
  have hFz : (F w : M × N) = (fA w.1, fB w.2) := hF.self_of_nhds
  have hF' : Subtype.val ∘ F =ᶠ[𝓝 w] Prod.map fA fB := hF
  have hid : MDifferentiableAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id
      (F w : M × N) :=
    hFz ▸ (isLocalDiffeomorphAt_id_roundedChartedSpace c d hz).mdifferentiableAt hk0
  have hJ : MDifferentiableAt (IA.prod IB) (𝓡∂ (p + q + 1 + 1)) (Subtype.val ∘ F) w :=
    ((((contMDiff_id_roundedChartedSpace c d).of_le hk).mdifferentiableAt one_ne_zero).comp w
      (hA.prodMap' hB)).congr_of_eventuallyEq hF'
  have hj : MDifferentiableAt (IA.prod IB) (𝓡 (p + q + 1)) F w :=
    mdifferentiableAt_iff_comp_subtypeVal_boundary.2 hJ
  have hvalr : MDifferentiableAt (𝓡 (p + q + 1)) (𝓡∂ (p + q + 1 + 1))
      (Subtype.val : (𝓡∂ (p + q + 1 + 1)).boundary (M × N) → M × N) (F w) :=
    (contMDiff_subtypeVal_boundary (k := 1) _).mdifferentiableAt one_ne_zero
  have hchain (t : TangentSpace (IA.prod IB) w) :
      mfderiv (𝓡 (p + q + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)))
        (fun u : (𝓡∂ (p + q + 1 + 1)).boundary (M × N) ↦ id (u : M × N)) (F w)
        (mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w t) =
        ((mfderiv IA (𝓡∂ (p + 1)) fA w.1).prodMap (mfderiv IB (𝓡∂ (q + 1)) fB w.2)) t := by
    have h1 := mfderiv_comp_apply (F w) hid hvalr (mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w t)
    have h2 := mfderiv_comp_apply w hvalr hj t
    have h3 := mfderiv_comp_apply w hid hJ t
    have h4 := mfderiv_prodMap (p := w) hA hB
    have h5 : mfderiv (IA.prod IB) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (Subtype.val ∘ F) w =
        (mfderiv IA (𝓡∂ (p + 1)) fA w.1).prodMap (mfderiv IB (𝓡∂ (q + 1)) fB w.2) :=
      hF'.mfderiv_eq.trans h4
    -- The chain rule at `F w` (`h1`, `h2`) and at `w` (`h3`) reduces the left side to the
    -- derivative of `Subtype.val ∘ F`, which is `fA × fB` near `w` (`h5`).
    calc _ = mfderiv (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id (F w : M × N)
          (mfderiv (IA.prod IB) (𝓡∂ (p + q + 1 + 1)) (Subtype.val ∘ F) w t) := by
          rw [h2]
          exact h1
      _ = mfderiv (IA.prod IB) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (Subtype.val ∘ F) w t := h3.symm
      _ = _ := DFunLike.congr_fun h5 t
  have hinj : Injective (mfderiv (IA.prod IB) (𝓡 (p + q + 1)) F w) := fun t t' h ↦ by
    have hP := hAi.prodMap hBi
    rw [← ContinuousLinearMap.coe_prodMap'] at hP
    exact hP <| (hchain t).symm.trans ((congrArg _ h).trans (hchain t'))
  obtain ⟨Dj, hDj⟩ := (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq
    (show Module.finrank ℝ (EA × EB) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (p + q + 1))) by
      rw [Module.finrank_prod, hdim, finrank_euclideanSpace_fin])).2 hinj
  exact ⟨Dj, hDj, hchain⟩



/-- The face `∂M × N°` is a `C^k` local diffeomorphism into the boundary of the rounded product,
for every `k`. -/
theorem isLocalDiffeomorph_roundedBoundaryInl :
    letI := roundedChartedSpace c d
    haveI := isManifold_roundedChartedSpace c d
    IsLocalDiffeomorph ((𝓡 p).prod (𝓡 (q + 1))) (𝓡 (p + q + 1)) k (roundedBoundaryInl c d) := by
  let _ := roundedChartedSpace c d
  have := isManifold_roundedChartedSpace c d
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (isOpenEmbedding_roundedBoundaryInl c d).isLocalHomeomorph.isLocalDiffeomorph_zero
  have hk : 1 ≤ k := ENat.one_le_iff_ne_zero_withTop.mpr hk0
  have : IsManifold (𝓡∂ (q + 1)) 1 N := .of_le hk
  rintro ⟨x, y⟩
  have hz : ((x : M), (y : N)) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) :=
    fun h ↦ (𝓡∂ (q + 1)).disjoint_interior_boundary.notMem_of_mem_left y.property h.2
  obtain ⟨E, hE⟩ := ((𝓡∂ (q + 1)).isLocalDiffeomorph_subtypeVal_interior (n := 1)
    y).isInvertible_mfderiv one_ne_zero
  obtain ⟨Dj, hDj, -⟩ := exists_mfderiv_roundedBoundary_eq_prodMap c d hk (x, y)
    ((contMDiff_subtypeVal_boundary (k := 1) x).mdifferentiableAt one_ne_zero)
    (((𝓡∂ (q + 1)).contMDiff_subtypeVal_interior (n := 1) y).mdifferentiableAt one_ne_zero)
    (injective_mfderiv_subtypeVal_boundary x) (hE ▸ E.injective) (by simp; omega) hz
    (roundedBoundaryInl c d) (.of_forall (coe_roundedBoundaryInl c d))
  exact isLocalDiffeomorphAt_of_mfderiv_eq (contMDiff_roundedBoundaryInl c d).contMDiffOn
    isOpen_univ (mem_univ _) (BoundarylessManifold.isInteriorPoint) hk hDj

/-- The face `M° × ∂N` is a `C^k` local diffeomorphism into the boundary of the rounded product,
for every `k`. -/
theorem isLocalDiffeomorph_roundedBoundaryInr :
    letI := roundedChartedSpace c d
    haveI := isManifold_roundedChartedSpace c d
    IsLocalDiffeomorph ((𝓡 (p + 1)).prod (𝓡 q)) (𝓡 (p + q + 1)) k (roundedBoundaryInr c d) := by
  let _ := roundedChartedSpace c d
  have := isManifold_roundedChartedSpace c d
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (isOpenEmbedding_roundedBoundaryInr c d).isLocalHomeomorph.isLocalDiffeomorph_zero
  have hk : 1 ≤ k := ENat.one_le_iff_ne_zero_withTop.mpr hk0
  have : IsManifold (𝓡∂ (p + 1)) 1 M := .of_le hk
  rintro ⟨x, y⟩
  have hz : ((x : M), (y : N)) ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) :=
    fun h ↦ (𝓡∂ (p + 1)).disjoint_interior_boundary.notMem_of_mem_left x.property h.1
  obtain ⟨E, hE⟩ := ((𝓡∂ (p + 1)).isLocalDiffeomorph_subtypeVal_interior (n := 1)
    x).isInvertible_mfderiv one_ne_zero
  obtain ⟨Dj, hDj, -⟩ := exists_mfderiv_roundedBoundary_eq_prodMap c d hk (x, y)
    (((𝓡∂ (p + 1)).contMDiff_subtypeVal_interior (n := 1) x).mdifferentiableAt one_ne_zero)
    ((contMDiff_subtypeVal_boundary (k := 1) y).mdifferentiableAt one_ne_zero)
    (hE ▸ E.injective) (injective_mfderiv_subtypeVal_boundary y) (by simp; omega) hz
    (roundedBoundaryInr c d) (.of_forall (coe_roundedBoundaryInr c d))
  exact isLocalDiffeomorphAt_of_mfderiv_eq (contMDiff_roundedBoundaryInr c d).contMDiffOn
    isOpen_univ (mem_univ _) (BoundarylessManifold.isInteriorPoint) hk hDj

end LocalDiffeomorph

/-! ### The corner chart -/

/-- **The corner chart of the rounded product.** A pair `(x, y)` of boundary points of `M` and `N`
and a point `z` of the rounded square go to `(c (x, s), d (y, t))`, where `(s, t)` are the collar
depths read from `z`. -/
def roundedCorner :
    (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare → M × N :=
  fun x ↦ (c (x.1.1, (roundedSquareHomeomorph.symm x.2).1),
    d (x.1.2, (roundedSquareHomeomorph.symm x.2).2))

@[simp]
theorem roundedCorner_apply
    (x : (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare) :
    roundedCorner c d x = (c (x.1.1, (roundedSquareHomeomorph.symm x.2).1),
      d (x.1.2, (roundedSquareHomeomorph.symm x.2).2)) :=
  (rfl)

private theorem roundedCorner_eq :
    roundedCorner c d = RoundedProd.pieceMap c d .corner ∘ Equiv.prodAssoc _ _ _ :=
  rfl

/-- At the corner of the rounded square, the corner chart is the inclusion of `∂M × ∂N`. -/
theorem roundedCorner_zero (x : ↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) :
    roundedCorner c d
      (x, roundedSquareHomeomorph (normalIioOpensZero one_pos, normalIioOpensZero one_pos)) =
      (x.1.val, x.2.val) := by
  simp only [roundedCorner_apply, Homeomorph.symm_apply_apply, SmoothCollar.apply_zero]

/-- The corner chart is an open embedding. -/
theorem isOpenEmbedding_roundedCorner : IsOpenEmbedding (roundedCorner c d) := by
  rw [roundedCorner_eq]
  exact (RoundedProd.isOpenEmbedding_pieceMap c d .corner).comp
    (Homeomorph.prodAssoc _ _ _).isOpenEmbedding

/-- **The corner chart is a `C^k` local diffeomorphism** into the rounded product. -/
theorem isLocalDiffeomorph_roundedCorner [IsManifold (𝓡∂ (p + 1)) k M]
    [IsManifold (𝓡∂ (q + 1)) k N] :
    letI := roundedChartedSpace c d
    IsLocalDiffeomorph (((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1))) (𝓡∂ (p + q + 1 + 1)) k
      (roundedCorner c d) := by
  let _ := roundedChartedSpace c d
  have := isManifold_boundary (n := p) (k := k) M
  have := isManifold_boundary (n := q) (k := k) N
  let _ := RoundedProd.cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
  let A := (Diffeomorph.prodAssocOfModels (𝓡 p) (𝓡 q) (𝓡∂ (1 + 1))
    ↥((𝓡∂ (p + 1)).boundary M) ↥((𝓡∂ (q + 1)).boundary N) roundedSquare k).trans
      (RoundedProd.cornerChartDiffeo p q k M N).symm
  have hA : ⇑A = Equiv.prodAssoc _ _ _ := by
    funext x
    simp only [A, Diffeomorph.coe_trans, comp_apply, RoundedProd.coe_cornerChartDiffeo_symm,
      id_eq, Diffeomorph.prodAssocOfModels_apply, Equiv.prodAssoc_apply]
  have hφ := isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (n := k)
    (I := 𝓡∂ (p + q + 1 + 1)) (RoundedProd.isOpenEmbedding_pieceMap c d)
    (RoundedProd.exists_pieceMap_eq c d) (RoundedProd.exists_transition c d) .corner
  intro x
  have := (A.isLocalDiffeomorph x).comp _ _ (hφ (A x))
  rw [hA] at this
  rw [roundedCorner_eq]
  exact this

/-! ### The rounded atlas at the corner -/

/-- Near a corner point `z = (x₁, x₂)`, the collar depths of a point of `M × N`, read through the
local inverses of the collars, are differentiable in the product atlas, and along the corner chart
at `(x₁, x₂)` they are the inverse rounding of the collar depths. -/
private theorem exists_mdifferentiableAt_eventuallyEq_roundedSquareHomeomorph_symm (hk : 1 ≤ k)
    (x : ↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) :
    ∃ G : M × N → normalIioOpens 1 × normalIioOpens 1,
      MDifferentiableAt ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) ((𝓡∂ 1).prod (𝓡∂ 1)) G
        (x.1.val, x.2.val) ∧
      roundedSquareHomeomorph.symm =ᶠ[𝓝 (roundedSquareHomeomorph
        (normalIioOpensZero one_pos, normalIioOpensZero one_pos))]
        G ∘ roundedCorner c d ∘ fun r ↦ (x, r) := by
  have hk₀ : k ≠ 0 := (lt_of_lt_of_le zero_lt_one hk).ne'
  have hc := c.isLocalDiffeomorph (x.1, normalIioOpensZero one_pos)
  have hd := d.isLocalDiffeomorph (x.2, normalIioOpensZero one_pos)
  have hc' := hc.mdifferentiableAt_localInverse hk₀
  have hd' := hd.mdifferentiableAt_localInverse hk₀
  rw [c.apply_zero] at hc'
  rw [d.apply_zero] at hd'
  refine ⟨fun w ↦ ((hc.localInverse w.1).2, (hd.localInverse w.2).2),
    hc'.snd.prodMap hd'.snd, ?_⟩
  -- Near the corner of the rounded square, the depths stay in the domains of the local inverses.
  have t := (roundedSquareHomeomorph.symm_map_nhds_eq
    (normalIioOpensZero one_pos, normalIioOpensZero one_pos)).le
  filter_upwards [(tendsto_const_nhds.prodMk_nhds ((continuous_fst.tendsto _).comp t)).eventually
      hc.localInverse_eventuallyEq_left,
    (tendsto_const_nhds.prodMk_nhds ((continuous_snd.tendsto _).comp t)).eventually
      hd.localInverse_eventuallyEq_left] with r h₁ h₂
  simp only [comp_apply, roundedCorner_apply] at h₁ h₂ ⊢
  rw [h₁, h₂]
  rfl

/-- **At the corner, the rounded atlas is not the product atlas**: at a point of `∂M × ∂N`, the
identity of `M × N`, from the rounded charts to the product charts, is not differentiable. Off
the corner it is a local diffeomorphism (`TauCeti.isLocalDiffeomorphAt_id_roundedChartedSpace`). -/
theorem not_mdifferentiableAt_id_roundedChartedSpace [IsManifold (𝓡∂ (p + 1)) k M]
    [IsManifold (𝓡∂ (q + 1)) k N] (hk : 1 ≤ k) {z : M × N}
    (hz : z ∈ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)) :
    letI := roundedChartedSpace c d
    ¬ MDifferentiableAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id z := by
  let _ := roundedChartedSpace c d
  intro h
  set x : ↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N) := (⟨z.1, hz.1⟩, ⟨z.2, hz.2⟩)
  set r₀ := roundedSquareHomeomorph (normalIioOpensZero one_pos, normalIioOpensZero one_pos)
  have hz₀ : roundedCorner c d (x, r₀) = z := roundedCorner_zero c d x
  -- The corner chart, read in the product atlas, would be differentiable at the corner.
  have h₁ : MDifferentiableAt (((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1)))
      ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) (roundedCorner c d) (x, r₀) := by
    have := (isLocalDiffeomorph_roundedCorner c d (x, r₀)).mdifferentiableAt
      (lt_of_lt_of_le zero_lt_one hk).ne'
    rw [← hz₀] at h
    exact h.comp _ this
  obtain ⟨G, hG, heq⟩ := exists_mdifferentiableAt_eventuallyEq_roundedSquareHomeomorph_symm c d hk x
  rw [← roundedCorner_zero c d x] at hG
  exact not_mdifferentiableAt_roundedSquareHomeomorph_symm
    (z := (normalIioOpensZero one_pos, normalIioOpensZero one_pos)) ⟨by simp, by simp⟩
    ((hG.comp r₀ (h₁.comp r₀ (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
      ).congr_of_eventuallyEq heq)

/-- **The rounded atlas is the product atlas exactly off the corner**: the identity of `M × N`,
from the rounded charts to the product charts, is differentiable at `z` exactly when `z` is not in
`∂M × ∂N`. -/
theorem mdifferentiableAt_id_roundedChartedSpace_iff [IsManifold (𝓡∂ (p + 1)) k M]
    [IsManifold (𝓡∂ (q + 1)) k N] (hk : 1 ≤ k) {z : M × N} :
    letI := roundedChartedSpace c d
    MDifferentiableAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id z ↔
      z ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) := by
  let _ := roundedChartedSpace c d
  exact ⟨fun h hz ↦ not_mdifferentiableAt_id_roundedChartedSpace c d hk hz h,
    fun hz ↦ (isLocalDiffeomorphAt_id_roundedChartedSpace c d hz).mdifferentiableAt
      (lt_of_lt_of_le zero_lt_one hk).ne'⟩

/-- **The rounded atlas differs from the product atlas exactly at its corners**: the identity of
`M × N`, from the rounded charts to the product charts, is differentiable at `z` exactly when `z`
is not a corner of the product, a point of depth `2` (`ModelWithCorners.depth_prod_eq_two_iff`). -/
theorem mdifferentiableAt_id_roundedChartedSpace_iff_depth_ne_two [IsManifold (𝓡∂ (p + 1)) k M]
    [IsManifold (𝓡∂ (q + 1)) k N] (hk : 1 ≤ k) {z : M × N} :
    letI := roundedChartedSpace c d
    MDifferentiableAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) id z ↔
      ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))).depth z ≠ 2 := by
  let _ := roundedChartedSpace c d
  -- `ModelWithCorners.depth_prod_eq_two_iff` is stated for a pair `(x, y)`.
  obtain ⟨x, y⟩ := z
  rw [mdifferentiableAt_id_roundedChartedSpace_iff c d hk]
  exact (not_congr ModelWithCorners.depth_prod_eq_two_iff).symm

/-! ### A smoothness criterion between rounded products -/

section Criterion

variable {p' q' : ℕ} {M' N' : Type*}
  [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (p' + 1)) M']
  [TopologicalSpace N'] [ChartedSpace (EuclideanHalfSpace (q' + 1)) N']
  [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N]
  [IsManifold (𝓡∂ (p' + 1)) k M'] [IsManifold (𝓡∂ (q' + 1)) k N']
  (c' : SmoothCollar p' k M') (d' : SmoothCollar q' k N') {m : WithTop ℕ∞}

/-- **Smoothness between rounded products.** Let `m ≤ k`. A map `G : M × N → M' × N'` that is
`C^m` for the product atlases off the corner `∂M × ∂N` is `C^m` for the rounded atlases, provided
that near every point `(x, 0)` of the corner chart of `M × N` it reads as a `C^m` map `h` in the
corner charts: `G ∘ roundedCorner c d = roundedCorner c' d' ∘ h` near `(x, 0)`. -/
theorem contMDiff_roundedChartedSpace_of_eventuallyEq (hm : m ≤ k) {G : M × N → M' × N'}
    (hG : ∀ z ∉ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N),
      ContMDiffAt ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) ((𝓡∂ (p' + 1)).prod (𝓡∂ (q' + 1))) m G z)
    (hcorner : ∀ x : ↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N),
      ∃ h : (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare →
          (↥((𝓡∂ (p' + 1)).boundary M') × ↥((𝓡∂ (q' + 1)).boundary N')) × roundedSquare,
        ContMDiffAt (((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1))) (((𝓡 p').prod (𝓡 q')).prod (𝓡∂ (1 + 1)))
          m h (x, roundedSquareHomeomorph
            (normalIioOpensZero one_pos, normalIioOpensZero one_pos)) ∧
        G ∘ roundedCorner c d =ᶠ[𝓝 (x, roundedSquareHomeomorph
          (normalIioOpensZero one_pos, normalIioOpensZero one_pos))] roundedCorner c' d' ∘ h) :
    letI := roundedChartedSpace c d
    letI := roundedChartedSpace c' d'
    ContMDiff (𝓡∂ (p + q + 1 + 1)) (𝓡∂ (p' + q' + 1 + 1)) m G := by
  let _ := roundedChartedSpace c d
  let _ := roundedChartedSpace c' d'
  intro z
  by_cases hz : z ∈ ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N)
  · -- At the corner, invert the corner chart of the source.
    obtain ⟨hz₁, hz₂⟩ := hz
    let x : ↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N) := (⟨z.1, hz₁⟩, ⟨z.2, hz₂⟩)
    obtain ⟨h, hh, hGh⟩ := hcorner x
    let w := (x, roundedSquareHomeomorph (normalIioOpensZero one_pos, normalIioOpensZero one_pos))
    have hw : roundedCorner c d w = z := roundedCorner_zero c d x
    have hR := isLocalDiffeomorph_roundedCorner c d w
    have hR' := isLocalDiffeomorph_roundedCorner c' d' (h w)
    rw [← hw]
    exact (hR.contMDiffAt_comp_iff hm).1
      (((hR'.contMDiffAt.of_le hm).comp w hh).congr_of_eventuallyEq hGh)
  · -- Away from the corner, pass through the product atlases.
    exact ((contMDiff_id_roundedChartedSpace c' d').of_le hm (G z)).comp z
      ((hG z hz).comp z ((isLocalDiffeomorphAt_id_roundedChartedSpace c d hz).contMDiffAt.of_le hm))

/-- **A diffeomorphism between rounded products.** Let `m ≤ k`. A `C^m` diffeomorphism
`G : M × N ≃ M' × N'` for the product atlases is a `C^m` diffeomorphism for the rounded atlases,
provided that near the corner both `G` and its inverse read as `C^m` maps in the corner charts
(`TauCeti.contMDiff_roundedChartedSpace_of_eventuallyEq`). -/
def roundedDiffeomorph (hm : m ≤ k)
    (G : (M × N) ≃ₘ^m⟮(𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)), (𝓡∂ (p' + 1)).prod (𝓡∂ (q' + 1))⟯ (M' × N'))
    (hG : ∀ x : ↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N),
      ∃ h : (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare →
          (↥((𝓡∂ (p' + 1)).boundary M') × ↥((𝓡∂ (q' + 1)).boundary N')) × roundedSquare,
        ContMDiffAt (((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1))) (((𝓡 p').prod (𝓡 q')).prod (𝓡∂ (1 + 1)))
          m h (x, roundedSquareHomeomorph
            (normalIioOpensZero one_pos, normalIioOpensZero one_pos)) ∧
        G ∘ roundedCorner c d =ᶠ[𝓝 (x, roundedSquareHomeomorph
          (normalIioOpensZero one_pos, normalIioOpensZero one_pos))] roundedCorner c' d' ∘ h)
    (hG' : ∀ x : ↥((𝓡∂ (p' + 1)).boundary M') × ↥((𝓡∂ (q' + 1)).boundary N'),
      ∃ h : (↥((𝓡∂ (p' + 1)).boundary M') × ↥((𝓡∂ (q' + 1)).boundary N')) × roundedSquare →
          (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare,
        ContMDiffAt (((𝓡 p').prod (𝓡 q')).prod (𝓡∂ (1 + 1))) (((𝓡 p).prod (𝓡 q)).prod (𝓡∂ (1 + 1)))
          m h (x, roundedSquareHomeomorph
            (normalIioOpensZero one_pos, normalIioOpensZero one_pos)) ∧
        G.symm ∘ roundedCorner c' d' =ᶠ[𝓝 (x, roundedSquareHomeomorph
          (normalIioOpensZero one_pos, normalIioOpensZero one_pos))] roundedCorner c d ∘ h) :
    letI := roundedChartedSpace c d
    letI := roundedChartedSpace c' d'
    (M × N) ≃ₘ^m⟮𝓡∂ (p + q + 1 + 1), 𝓡∂ (p' + q' + 1 + 1)⟯ (M' × N') :=
  letI := roundedChartedSpace c d
  letI := roundedChartedSpace c' d'
  { toEquiv := G.toEquiv
    contMDiff_toFun :=
      contMDiff_roundedChartedSpace_of_eventuallyEq c d c' d' hm (fun z _ ↦ G.contMDiff z) hG
    contMDiff_invFun :=
      contMDiff_roundedChartedSpace_of_eventuallyEq c' d' c d hm (fun z _ ↦ G.symm.contMDiff z)
        hG' }

@[simp]
theorem coe_roundedDiffeomorph (hm : m ≤ k)
    (G : (M × N) ≃ₘ^m⟮(𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)), (𝓡∂ (p' + 1)).prod (𝓡∂ (q' + 1))⟯ (M' × N'))
    (hG hG') : ⇑(roundedDiffeomorph c d c' d' hm G hG hG') = G := by
  unfold roundedDiffeomorph
  rfl

@[simp]
theorem coe_roundedDiffeomorph_symm (hm : m ≤ k)
    (G : (M × N) ≃ₘ^m⟮(𝓡∂ (p + 1)).prod (𝓡∂ (q + 1)), (𝓡∂ (p' + 1)).prod (𝓡∂ (q' + 1))⟯ (M' × N'))
    (hG hG') :
    letI := roundedChartedSpace c d
    letI := roundedChartedSpace c' d'
    ⇑(roundedDiffeomorph c d c' d' hm G hG hG').symm = G.symm := by
  unfold roundedDiffeomorph
  rfl

end Criterion

end TauCeti
