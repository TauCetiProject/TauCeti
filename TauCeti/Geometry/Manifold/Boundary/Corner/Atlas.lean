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
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.Diffeomorph.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Rounding the corner of a product of manifolds with boundary

Let `M` and `N` be `C^k` manifolds modelled on the half-spaces `H^(p+1)` and `H^(q+1)`, with
smooth collars `c` of `M` and `d` of `N`. The product `M × N` is a manifold with corners for the
product model `H^(p+1) × H^(q+1)`; its corner is `∂M × ∂N`. This file makes `M × N` a `C^k`
manifold with boundary modelled on the single half-space `H^(p+q+2)`, by rounding the corner.

The atlas is `TauCeti.chartedSpaceOfIsOpenEmbedding` for the cover of `M × N` by three open pieces:

* `M° × N` and `M × N°`, charted on `H^(p+q+2)` by `TauCeti.prodHalfSpaceChartedSpace` and
  `TauCeti.halfSpaceProdChartedSpace`, which only rearrange coordinates;
* the corner piece `∂M × ∂N × R`, embedded by `(x, y, z) ↦ (c (x, s), d (y, t))`, where the pair of
  collar depths `(s, t) ∈ [0, 1)²` is read from the point `z` of the rounded square `R`.

The rounded square `TauCeti.roundedSquare` is the image of the square `[0, 1)²` of collar depths
under complex squaring, the homeomorphism of the closed quadrant onto the closed half-plane
`TauCeti.euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph`. It is an open subset of the
half-plane `H²`, so the corner piece is charted on `H^(p+q+2)` like a product of the boundaries with
a half-space.
Squaring is smooth, and a local diffeomorphism away from the corner `s = t = 0`
(`TauCeti.isLocalDiffeomorphAt_roundedSquareHomeomorph`). Two different pieces only meet away
from `∂M × ∂N`, where each piece is included by a local diffeomorphism into the product manifold,
so the transitions are `C^k` and the rounded atlas is a `C^k` manifold
(`TauCeti.isManifold_roundedChartedSpace`). Whether a point is an interior point does not depend
on the atlas, so the boundary of the rounded product is `∂M × N ∪ M × ∂N`
(`TauCeti.boundary_roundedChartedSpace`). The identity of `M × N` from the product atlas to the
rounded atlas is `C^k` (`TauCeti.contMDiff_id_roundedChartedSpace`). The identity in the other
direction, from the rounded atlas to the product atlas, is a local diffeomorphism away from the
corner (`TauCeti.isLocalDiffeomorphAt_id_roundedChartedSpace`) and is not differentiable at the
corner, since squaring has zero derivative at the origin (`TauCeti.hasFDerivAt_quadrantSq_zero`).

## Main definitions

* `TauCeti.roundedSquare`: the square `[0, 1)²` of collar depths, rounded into the half-plane.
* `TauCeti.roundedSquareHomeomorph`: the rounding `[0, 1)² ≃ₜ TauCeti.roundedSquare`.
* `TauCeti.roundedChartedSpace c d`: the rounded atlas of `M × N`, modelled on `H^(p+q+2)`.
* `TauCeti.roundedCorner c d`: the corner chart `(∂M × ∂N) × R → M × N`.

## Main results

* `TauCeti.contMDiff_roundedSquareHomeomorph`,
  `TauCeti.isLocalDiffeomorphAt_roundedSquareHomeomorph`: the rounding is smooth, and a local
  diffeomorphism off the corner.
* `TauCeti.isManifold_roundedChartedSpace`: the rounded atlas of `M × N` is a `C^k` manifold.
* `TauCeti.interior_roundedChartedSpace`, `TauCeti.boundary_roundedChartedSpace`: its interior is
  `M° × N°` and its boundary is `∂M × N ∪ M × ∂N`.
* `TauCeti.contMDiff_id_roundedChartedSpace`: the identity of `M × N` from the product atlas to the
  rounded atlas is `C^k`.
* `TauCeti.isLocalDiffeomorphAt_id_roundedChartedSpace`: off `∂M × ∂N`, the identity of `M × N`
  from the rounded atlas to the product atlas is a `C^k` local diffeomorphism.
* `TauCeti.isLocalDiffeomorph_roundedCorner`: the corner chart is a `C^k` local diffeomorphism
  into the rounded product.

## References

* P. E. Conner, E. E. Floyd, *Differentiable Periodic Maps*, Springer (1964).
-/

public noncomputable section

open Set Function Filter TopologicalSpace Topology
open scoped Manifold ContDiff

open TauCeti.EuclideanHalfSpace

namespace TauCeti

/-! ### The rounded square of collar depths -/

/-- Rounding the corner of the product of two half-lines. -/
local notation "ρ₀" => euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph 0 0

/-- The image of the square `[0, 1)²` of pairs of collar depths in the half-plane, after rounding
its corner. -/
def roundedSquare : Opens (EuclideanHalfSpace (1 + 1)) :=
  ⟨ρ₀ '' ((normalIioOpens 1 : Set _) ×ˢ (normalIioOpens 1 : Set _)),
    (ρ₀).isOpenMap _ ((normalIioOpens 1).isOpen.prod (normalIioOpens 1).isOpen)⟩

/-- The square of collar depths is homeomorphic to its rounded image. -/
def roundedSquareHomeomorph : normalIioOpens 1 × normalIioOpens 1 ≃ₜ roundedSquare :=
  (Homeomorph.Set.prod _ _).symm.trans ((ρ₀).image _)

/-- The rounding of the square of collar depths is complex squaring. -/
@[simp]
theorem coe_roundedSquareHomeomorph_apply (z : normalIioOpens 1 × normalIioOpens 1) :
    (roundedSquareHomeomorph z : EuclideanHalfSpace (1 + 1)) =
      ρ₀ ((z.1 : EuclideanHalfSpace 1), (z.2 : EuclideanHalfSpace 1)) :=
  (rfl)

/-- The first collar depth of a point of the rounded square. -/
@[simp]
theorem coe_roundedSquareHomeomorph_symm_apply_fst (w : roundedSquare) :
    ((roundedSquareHomeomorph.symm w).1 : EuclideanHalfSpace 1) =
      ((ρ₀).symm (w : EuclideanHalfSpace (1 + 1))).1 := by
  obtain ⟨z, rfl⟩ := roundedSquareHomeomorph.surjective w
  rw [Homeomorph.symm_apply_apply, coe_roundedSquareHomeomorph_apply, Homeomorph.symm_apply_apply]

/-- The second collar depth of a point of the rounded square. -/
@[simp]
theorem coe_roundedSquareHomeomorph_symm_apply_snd (w : roundedSquare) :
    ((roundedSquareHomeomorph.symm w).2 : EuclideanHalfSpace 1) =
      ((ρ₀).symm (w : EuclideanHalfSpace (1 + 1))).2 := by
  obtain ⟨z, rfl⟩ := roundedSquareHomeomorph.surjective w
  rw [Homeomorph.symm_apply_apply, coe_roundedSquareHomeomorph_apply, Homeomorph.symm_apply_apply]

/-- The product of the inclusions of the collar depths into the half-line, a local
diffeomorphism. -/
private theorem isLocalDiffeomorph_val_prod_val {n : WithTop ℕ∞} :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡∂ 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) n
      (Prod.map (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1)
        (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1)) :=
  isLocalDiffeomorph_subtype_val.prodMap isLocalDiffeomorph_subtype_val

/-- The rounding of the square of collar depths is smooth. -/
theorem contMDiff_roundedSquareHomeomorph {n : WithTop ℕ∞} :
    ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ (1 + 1)) n roundedSquareHomeomorph := by
  intro z
  rw [← (isLocalDiffeomorph_subtype_val (I := 𝓡∂ (1 + 1)) (n := n)
    (roundedSquareHomeomorph z)).comp_contMDiffAt_iff
      roundedSquareHomeomorph.continuous.continuousAt]
  have h : ContMDiff ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ (1 + 1)) n
      (ρ₀ ∘ Prod.map (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1)
        (Subtype.val : normalIioOpens 1 → EuclideanHalfSpace 1)) :=
    contMDiff_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph.comp
      (contMDiff_subtypeVal.prodMap contMDiff_subtypeVal)
  exact (h z).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

/-- Away from the corner, the inverse of the rounding of the square of collar depths is smooth. -/
theorem contMDiffAt_roundedSquareHomeomorph_symm {n : WithTop ℕ∞}
    {z : normalIioOpens 1 × normalIioOpens 1} (hz : (z.1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨
      (z.2 : EuclideanHalfSpace 1).val 0 ≠ 0) :
    ContMDiffAt (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) n roundedSquareHomeomorph.symm
      (roundedSquareHomeomorph z) := by
  rw [← (isLocalDiffeomorph_val_prod_val (n := n) _).comp_contMDiffAt_iff
    roundedSquareHomeomorph.symm.continuous.continuousAt]
  have h := (contMDiffAt_euclideanHalfSpaceProdEuclideanHalfSpaceHomeomorph_symm (p := 0) (q := 0)
    (n := n) (z := ((z.1 : EuclideanHalfSpace 1), (z.2 : EuclideanHalfSpace 1))) hz).comp
    (roundedSquareHomeomorph z) (contMDiff_subtypeVal.contMDiffAt)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  exact Prod.ext (coe_roundedSquareHomeomorph_symm_apply_fst w)
    (coe_roundedSquareHomeomorph_symm_apply_snd w)

/-- The pairs of collar depths off the corner, an open set. -/
private def offCorner : Set (normalIioOpens 1 × normalIioOpens 1) :=
  {z | (z.1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨ (z.2 : EuclideanHalfSpace 1).val 0 ≠ 0}

private theorem isOpen_offCorner : IsOpen offCorner := by
  refine (isOpen_ne_fun ?_ continuous_const).union (isOpen_ne_fun ?_ continuous_const) <;>
    fun_prop

/-- The rounding of the square of collar depths, restricted to the complement of the corner. -/
private def roundedSquareOffCorner : OpenPartialHomeomorph (normalIioOpens 1 × normalIioOpens 1)
    roundedSquare :=
  roundedSquareHomeomorph.toOpenPartialHomeomorph.restrOpen offCorner isOpen_offCorner

private theorem roundedSquareOffCorner_source : roundedSquareOffCorner.source = offCorner := by
  simp [roundedSquareOffCorner]

private theorem contMDiffOn_roundedSquareOffCorner {n : WithTop ℕ∞} :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ (1 + 1)) n roundedSquareOffCorner
      roundedSquareOffCorner.source :=
  contMDiff_roundedSquareHomeomorph.contMDiffOn

private theorem contMDiffOn_roundedSquareOffCorner_symm {n : WithTop ℕ∞} :
    ContMDiffOn (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) n roundedSquareOffCorner.symm
      roundedSquareOffCorner.target := by
  rintro _ ⟨-, hwW⟩
  have := contMDiffAt_roundedSquareHomeomorph_symm (n := n)
    (z := roundedSquareHomeomorph.symm _) hwW
  rw [Homeomorph.apply_symm_apply] at this
  exact this.contMDiffWithinAt

/-- Away from the corner, the rounding of the square of collar depths is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_roundedSquareHomeomorph {n : WithTop ℕ∞}
    {z : normalIioOpens 1 × normalIioOpens 1} (hz : (z.1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨
      (z.2 : EuclideanHalfSpace 1).val 0 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 1)) (𝓡∂ (1 + 1)) n roundedSquareHomeomorph z :=
  roundedSquareOffCorner.isLocalDiffeomorphAt_of_contMDiffOn contMDiffOn_roundedSquareOffCorner
    contMDiffOn_roundedSquareOffCorner_symm (by rw [roundedSquareOffCorner_source]; exact hz)

/-- Away from the corner, the inverse of the rounding of the square of collar depths is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_roundedSquareHomeomorph_symm {n : WithTop ℕ∞} {w : roundedSquare}
    (hw : ((roundedSquareHomeomorph.symm w).1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨
      ((roundedSquareHomeomorph.symm w).2 : EuclideanHalfSpace 1).val 0 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) ((𝓡∂ 1).prod (𝓡∂ 1)) n roundedSquareHomeomorph.symm w :=
  roundedSquareOffCorner.isLocalDiffeomorphAt_symm_of_contMDiffOn
    contMDiffOn_roundedSquareOffCorner contMDiffOn_roundedSquareOffCorner_symm ⟨trivial, hw⟩

/-! ### The pieces of the rounded atlas -/

/-- Reindexing a Euclidean half-space along an equality of dimensions, as a homeomorphism. -/
private def euclideanHalfSpaceCongrHomeomorph {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) :
    EuclideanHalfSpace m ≃ₜ EuclideanHalfSpace n :=
  h ▸ Homeomorph.refl _

/-- Reindexing a Euclidean half-space along an equality of dimensions, as a diffeomorphism. -/
private def euclideanHalfSpaceCongr {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) (r : WithTop ℕ∞) :
    EuclideanHalfSpace m ≃ₘ^r⟮𝓡∂ m, 𝓡∂ n⟯ EuclideanHalfSpace n where
  toEquiv := (euclideanHalfSpaceCongrHomeomorph h).toEquiv
  contMDiff_toFun := by
    subst h
    exact contMDiff_id
  contMDiff_invFun := by
    subst h
    exact contMDiff_id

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
  (euclideanHalfSpaceCongrHomeomorph (m := p + 1 + q + 1) (n := p + q + 1 + 1)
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
    (euclideanHalfSpaceCongr (m := p + 1 + q + 1) (n := p + q + 1 + 1) (by omega)
      k).isManifold_chartedSpaceComp ((𝓡∂ (p + 1)).interior M × N)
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

section IsManifold

variable [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N]

omit [IsManifold (𝓡∂ (q + 1)) k N] in
/-- The left piece is included by a `C^k` local diffeomorphism into the product manifold. -/
private theorem isLocalDiffeomorph_pieceMap_left :
    IsLocalDiffeomorph (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) k
      (pieceMap c d .left) := by
  let _ := prodHalfSpaceChartedSpace (p := p + 1) (q := q) (M := (𝓡∂ (p + 1)).interior M) (N := N)
  let D₁ := (euclideanHalfSpaceCongr (m := p + 1 + q + 1) (n := p + q + 1 + 1) (by omega)
    k).chartedSpaceCompDiffeomorph ((𝓡∂ (p + 1)).interior M × N)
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
  exact this

omit [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N] in
/-- Off the corner of the square of collar depths, the corner piece is included by a `C^k` local
diffeomorphism into the product manifold. -/
private theorem isLocalDiffeomorphAt_pieceMap_corner {x : Piece.carrier p q M N .corner}
    (hx : ((depths x.2.2).1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨
      ((depths x.2.2).2 : EuclideanHalfSpace 1).val 0 ≠ 0) :
    IsLocalDiffeomorphAt (𝓡∂ (p + q + 1 + 1)) ((𝓡∂ (p + 1)).prod (𝓡∂ (q + 1))) k
      (pieceMap c d .corner) x := by
  let _ := prodHalfSpaceChartedSpace (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
    (N := roundedSquare)
  -- From the charts of the corner piece to the product charts of its three factors.
  let E₁ := prodHalfSpaceDiffeomorph (p := p) (q := q + 1) (M := ↥((𝓡∂ (p + 1)).boundary M))
    (N := ↥((𝓡∂ (q + 1)).boundary N) × roundedSquare) k
  let E₂ := Diffeomorph.prodCongrOfModels (Diffeomorph.refl (𝓡 p) ↥((𝓡∂ (p + 1)).boundary M) k)
    (prodHalfSpaceDiffeomorph (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
      (N := roundedSquare) k)
  -- Unrounding the corner, off the corner.
  have h₃ : ∀ y : ↥((𝓡∂ (p + 1)).boundary M) × (↥((𝓡∂ (q + 1)).boundary N) × roundedSquare),
      ((depths y.2.2).1 : EuclideanHalfSpace 1).val 0 ≠ 0 ∨
        ((depths y.2.2).2 : EuclideanHalfSpace 1).val 0 ≠ 0 →
      IsLocalDiffeomorphAt ((𝓡 p).prod ((𝓡 q).prod (𝓡∂ (1 + 1))))
        ((𝓡 p).prod ((𝓡 q).prod ((𝓡∂ 1).prod (𝓡∂ 1)))) k
        (Prod.map id (Prod.map id roundedSquareHomeomorph.symm)) y := fun y hy ↦
    ((Diffeomorph.refl (𝓡 p) _ k).isLocalDiffeomorph _).prodMap
      (((Diffeomorph.refl (𝓡 q) _ k).isLocalDiffeomorph _).prodMap
        (isLocalDiffeomorphAt_roundedSquareHomeomorph_symm hy))
  -- Regrouping the factors as `(∂M × [0, 1)) × (∂N × [0, 1))`.
  let E₄ := (Diffeomorph.prodAssocOfModels (𝓡 p) (𝓡 q) ((𝓡∂ 1).prod (𝓡∂ 1))
    ↥((𝓡∂ (p + 1)).boundary M) ↥((𝓡∂ (q + 1)).boundary N)
    (normalIioOpens 1 × normalIioOpens 1) k).symm.trans
    (Diffeomorph.prodProdProdComm (𝓡 p) (𝓡 q) (𝓡∂ 1) (𝓡∂ 1) ↥((𝓡∂ (p + 1)).boundary M)
      ↥((𝓡∂ (q + 1)).boundary N) (normalIioOpens 1) (normalIioOpens 1) k)
  have h₅ := c.isLocalDiffeomorph.prodMap d.isLocalDiffeomorph
  have hE : ∀ y, E₂ (E₁ y) = y := fun y ↦ by
    simp only [E₁, E₂, Diffeomorph.coe_prodCongrOfModels, coe_prodHalfSpaceDiffeomorph,
      Diffeomorph.coe_refl, Prod.map_id, id_eq]
  have h : (Prod.map c d ∘ E₄) ∘ (Prod.map id (Prod.map id roundedSquareHomeomorph.symm) ∘ E₂) ∘
      E₁ = pieceMap c d .corner := by
    funext y
    simp only [comp_apply, hE, E₄, Diffeomorph.coe_trans, Diffeomorph.prodAssocOfModels_symm_apply,
      Diffeomorph.coe_prodProdProdComm, Equiv.prodProdProdComm_apply, Prod.map_apply, Prod.map_fst,
      Prod.map_snd, pieceMap, depths, id_eq]
  let _ := cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
  have := (E₁.isLocalDiffeomorph x).comp _ _ (((E₂.isLocalDiffeomorph _).comp _ _
    (h₃ _ ((hE x).symm ▸ hx))).comp _ _ ((E₄.isLocalDiffeomorph _).comp _ _ (h₅ _)))
  rw [← h]
  exact this

omit [IsManifold (𝓡∂ (p + 1)) k M] [IsManifold (𝓡∂ (q + 1)) k N] in
/-- Out of the product of the domains of the two collars, the inverse of the identification with
the corner piece is `C^k`: it rounds the collar depths. -/
private theorem contMDiff_cornerHomeomorph_symm :
    letI := cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
    ContMDiff (((𝓡 p).prod (𝓡∂ 1)).prod ((𝓡 q).prod (𝓡∂ 1))) (𝓡∂ (p + q + 1 + 1)) k
      (cornerHomeomorph (p := p) (q := q) (M := M) (N := N)).symm := by
  let _ := cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
  let _ := prodHalfSpaceChartedSpace (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
    (N := roundedSquare)
  -- Regrouping `(∂M × [0, 1)) × (∂N × [0, 1))` as `∂M × (∂N × [0, 1)²)`.
  let F₄ := (Diffeomorph.prodProdProdComm (𝓡 p) (𝓡∂ 1) (𝓡 q) (𝓡∂ 1) ↥((𝓡∂ (p + 1)).boundary M)
    (normalIioOpens 1) ↥((𝓡∂ (q + 1)).boundary N) (normalIioOpens 1) k).trans
    (Diffeomorph.prodAssocOfModels (𝓡 p) (𝓡 q) ((𝓡∂ 1).prod (𝓡∂ 1))
      ↥((𝓡∂ (p + 1)).boundary M) ↥((𝓡∂ (q + 1)).boundary N)
      (normalIioOpens 1 × normalIioOpens 1) k)
  -- From the product charts of the three factors to the charts of the corner piece.
  let F₂ := Diffeomorph.prodCongrOfModels (Diffeomorph.refl (𝓡 p) ↥((𝓡∂ (p + 1)).boundary M) k)
    (prodHalfSpaceDiffeomorph (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
      (N := roundedSquare) k).symm
  let F₁ := (prodHalfSpaceDiffeomorph (p := p) (q := q + 1) (M := ↥((𝓡∂ (p + 1)).boundary M))
    (N := ↥((𝓡∂ (q + 1)).boundary N) × roundedSquare) k).symm
  have h : ⇑(cornerHomeomorph (p := p) (q := q) (M := M) (N := N)).symm =
      F₁ ∘ F₂ ∘ Prod.map id (Prod.map id roundedSquareHomeomorph) ∘ F₄ := by
    funext w
    simp only [F₁, F₂, F₄, comp_apply, Diffeomorph.coe_trans, Diffeomorph.coe_prodCongrOfModels,
      coe_prodHalfSpaceDiffeomorph_symm, Diffeomorph.coe_prodProdProdComm, Prod.map_apply,
      Diffeomorph.prodAssocOfModels_apply, Equiv.prodProdProdComm_apply]
    -- Mathlib has no `apply` lemmas for `Homeomorph.prodAssoc` and `Homeomorph.prodProdProdComm`,
    -- which `cornerHomeomorph` is built from; both sides are the same tuple by unfolding.
    rfl
  rw [h]
  exact F₁.contMDiff.comp (F₂.contMDiff.comp
    ((contMDiff_id.prodMap (contMDiff_id.prodMap contMDiff_roundedSquareHomeomorph)).comp
      F₄.contMDiff))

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
    refine isLocalDiffeomorphAt_pieceMap_corner c d ?_
    rw [mem_prod, not_and_or, ← mem_compl_iff, ← mem_compl_iff, ModelWithCorners.compl_boundary,
      ModelWithCorners.compl_boundary] at hx
    exact hx.imp (c.apply_mem_interior_iff _).1 (d.apply_mem_interior_iff _).1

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
  have : Nonempty (Piece.carrier p q M N j') := ⟨y⟩
  set φ := pieceMap c d j
  set Φ := (isOpenEmbedding_pieceMap c d j').toOpenPartialHomeomorph (pieceMap c d j')
  have hφ := (isOpenEmbedding_pieceMap c d j).continuous
  have hrange : φ x ∈ range (pieceMap c d j') := ⟨y, hxy.symm⟩
  have hT : (Φ.symm ∘ φ) x = y := by
    rw [comp_apply, hxy, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  have hφT : pieceMap c d j' ∘ (Φ.symm ∘ φ) =ᶠ[𝓝 x] φ := by
    filter_upwards [hφ.continuousAt.preimage_mem_nhds
      ((isOpenEmbedding_pieceMap c d j').isOpen_range.mem_nhds hrange)] with z hz
    exact IsOpenEmbedding.toOpenPartialHomeomorph_right_inv _ _ hz
  have hc : ContinuousAt (Φ.symm ∘ φ) x :=
    (Φ.continuousOn_symm.continuousAt (by
      simpa only [Φ, IsOpenEmbedding.toOpenPartialHomeomorph_target] using
        (isOpenEmbedding_pieceMap c d j').isOpen_range.mem_nhds hrange)).comp hφ.continuousAt
  have hy : pieceMap c d j' ((Φ.symm ∘ φ) x) ∉
      ((𝓡∂ (p + 1)).boundary M) ×ˢ ((𝓡∂ (q + 1)).boundary N) := by
    rwa [hT, ← hxy]
  refine ⟨Φ.symm ∘ φ, ?_, hφT⟩
  rw [← ((isLocalDiffeomorphAt_pieceMap c d hy).comp_contMDiffAt_iff hc)]
  exact (isLocalDiffeomorphAt_pieceMap c d hx).contMDiffAt.congr_of_eventuallyEq hφT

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

/-! ### The corner chart -/

/-- **The corner chart of the rounded product.** A pair `(x, y)` of boundary points of `M` and `N`
and a point `z` of the rounded square go to `(c (x, s), d (y, t))`, where `(s, t)` are the collar
depths read from `z`. -/
@[expose] def roundedCorner :
    (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare → M × N :=
  fun x ↦ (c (x.1.1, (roundedSquareHomeomorph.symm x.2).1),
    d (x.1.2, (roundedSquareHomeomorph.symm x.2).2))

@[simp]
theorem roundedCorner_apply
    (x : (↥((𝓡∂ (p + 1)).boundary M) × ↥((𝓡∂ (q + 1)).boundary N)) × roundedSquare) :
    roundedCorner c d x = (c (x.1.1, (roundedSquareHomeomorph.symm x.2).1),
      d (x.1.2, (roundedSquareHomeomorph.symm x.2).2)) :=
  rfl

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
theorem isOpenEmbedding_roundedCorner : IsOpenEmbedding (roundedCorner c d) :=
  (RoundedProd.isOpenEmbedding_pieceMap c d .corner).comp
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
  let _ := prodHalfSpaceChartedSpace (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
    (N := roundedSquare)
  let _ := prodHalfSpaceChartedSpace (p := p) (q := q + 1) (M := ↥((𝓡∂ (p + 1)).boundary M))
    (N := ↥((𝓡∂ (q + 1)).boundary N) × roundedSquare)
  -- From the product charts of the three factors to the charts of the corner piece.
  let E₁ := prodHalfSpaceDiffeomorph (p := p) (q := q + 1) (M := ↥((𝓡∂ (p + 1)).boundary M))
    (N := ↥((𝓡∂ (q + 1)).boundary N) × roundedSquare) k
  let E₂ := Diffeomorph.prodCongrOfModels (Diffeomorph.refl (𝓡 p) ↥((𝓡∂ (p + 1)).boundary M) k)
    (prodHalfSpaceDiffeomorph (p := q) (q := 1) (M := ↥((𝓡∂ (q + 1)).boundary N))
      (N := roundedSquare) k)
  let A := (Diffeomorph.prodAssocOfModels (𝓡 p) (𝓡 q) (𝓡∂ (1 + 1))
    ↥((𝓡∂ (p + 1)).boundary M) ↥((𝓡∂ (q + 1)).boundary N) roundedSquare k).trans
      (E₂.symm.trans E₁.symm)
  have hA : ⇑A = Equiv.prodAssoc _ _ _ := by
    funext x
    simp only [A, E₁, E₂, Diffeomorph.coe_trans, comp_apply, Diffeomorph.prodAssocOfModels_apply,
      Diffeomorph.prodCongrOfModels_symm, Diffeomorph.coe_prodCongrOfModels,
      coe_prodHalfSpaceDiffeomorph_symm, Prod.map_apply, id_eq, Equiv.prodAssoc_apply,
      Diffeomorph.symm_refl, Diffeomorph.coe_refl]
  let _ := RoundedProd.cornerChartedSpace (p := p) (q := q) (M := M) (N := N)
  have hφ := isLocalDiffeomorph_chartedSpaceOfIsOpenEmbedding (n := k)
    (I := 𝓡∂ (p + q + 1 + 1)) (RoundedProd.isOpenEmbedding_pieceMap c d)
    (RoundedProd.exists_pieceMap_eq c d) (RoundedProd.exists_transition c d) .corner
  intro x
  have := (A.isLocalDiffeomorph x).comp _ _ (hφ (A x))
  rw [hA] at this
  exact this

end TauCeti
