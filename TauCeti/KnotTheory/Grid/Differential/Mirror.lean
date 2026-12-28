/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.KnotTheory.Grid.Chain.Basic
public import TauCeti.KnotTheory.Grid.Rectangle.Mirror

/-!
# The fully blocked grid complex of the mirror image

Reflecting a grid diagram `G` in a vertical axis (`GridDiagram.mirror`) gives a diagram of the
mirror image of its link, and reflects grid states along with it (`GridState.mirror`). The
reflection reverses the direction of rectangles: the empty rectangles from `x` to `y` that avoid
the markings of `G` correspond to those from `y.mirror` to `x.mirror` that avoid the markings of
`G.mirror` (`GridRectangleBetween.mirrorEquiv`). So the coefficient of `x.mirror` in the
differential of `y.mirror` for `G.mirror` is the coefficient of `y` in the differential of `x`
for `G`: in the bases of grid states, the fully blocked differential of the mirror is the
transposed differential of `G`, reindexed by the reflection. The fully blocked complex of the
mirror image is thus the dual complex of the original one (Ozsváth--Stipsicz--Szabó,
Section 7.1), the chain-level form of the duality between the grid homologies of a knot and of
its mirror image.

## Main results

* `TauCeti.GridDiagram.mem_fullyBlockedRectangles_mirror`: the reflection of a rectangle is a
  fully blocked rectangle of the reflected diagram, with source and target exchanged, exactly
  when the rectangle is a fully blocked rectangle of the original diagram.
* `TauCeti.GridDiagram.fullyBlockedRectangleCount_mirror`: the matrix coefficients of the two
  differentials agree with source and target exchanged.
* `TauCeti.GridDiagram.fullyBlockedDifferential_mirror_single_apply`: the same statement for the
  coefficients of the differentials on single grid states.
* `TauCeti.GridDiagram.toMatrix_fullyBlockedDifferential_mirror`: the matrix of the fully blocked
  differential of `G.mirror` in the basis of grid states is the transposed matrix of that of `G`,
  reindexed by the reflection of grid states.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 7.1.
-/

public section

namespace TauCeti

namespace GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The reflection of a rectangle from `x` to `y` is a fully blocked rectangle of the reflected
diagram, from `y.mirror` to `x.mirror`, exactly when the rectangle is a fully blocked rectangle
of the original diagram. -/
theorem mem_fullyBlockedRectangles_mirror (x y : GridState n) (R : GridRectangleBetween x y) :
    GridRectangleBetween.mirrorEquiv x y R ∈ G.mirror.fullyBlockedRectangles y.mirror x.mirror ↔
      R ∈ G.fullyBlockedRectangles x y := by
  simp only [mem_fullyBlockedRectangles, GridRectangleBetween.isEmpty_mirrorEquiv,
    GridRectangleBetween.avoidsMarkings_mirrorEquiv]

/-- The fully blocked rectangle count of the reflected diagram from `y.mirror` to `x.mirror` is
the count of the original diagram from `x` to `y`: the reflection reverses the matrix
coefficients of the fully blocked differential. -/
@[simp]
theorem fullyBlockedRectangleCount_mirror (x y : GridState n) :
    G.mirror.fullyBlockedRectangleCount y.mirror x.mirror = G.fullyBlockedRectangleCount x y := by
  rw [fullyBlockedRectangleCount_def, fullyBlockedRectangleCount_def]
  congr 1
  exact (Finset.card_equiv (GridRectangleBetween.mirrorEquiv x y) fun R =>
    (G.mem_fullyBlockedRectangles_mirror x y R).symm).symm

/-- The coefficient of `x` in the fully blocked differential of `y` for the reflected diagram is
the coefficient of `y.mirror` in the differential of `x.mirror` for the original diagram. -/
theorem fullyBlockedDifferential_mirror_single_apply (x y : GridState n) :
    G.mirror.fullyBlockedDifferential (Finsupp.single y 1) x =
      G.fullyBlockedDifferential (Finsupp.single x.mirror 1) y.mirror := by
  rw [fullyBlockedDifferential_single_apply, fullyBlockedDifferential_single_apply,
    ← G.fullyBlockedRectangleCount_mirror x.mirror y.mirror, GridState.mirror_mirror,
    GridState.mirror_mirror]

/-- **The fully blocked complex of the mirror image is the dual complex.** In the basis of grid
states, the matrix of the fully blocked differential of `G.mirror` is the transpose of the matrix
of the fully blocked differential of `G`, with rows and columns reindexed by the reflection of
grid states. -/
theorem toMatrix_fullyBlockedDifferential_mirror :
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
        G.mirror.fullyBlockedDifferential =
      (LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne
        G.fullyBlockedDifferential).transpose.submatrix GridState.mirror GridState.mirror := by
  ext y x
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, LinearMap.toMatrix_apply,
    Finsupp.basisSingleOne_repr, Finsupp.coe_basisSingleOne, LinearEquiv.refl_apply]
  exact G.fullyBlockedDifferential_mirror_single_apply y x

end GridDiagram

end TauCeti
