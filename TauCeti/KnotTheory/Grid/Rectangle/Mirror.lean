/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Mirror
public import TauCeti.KnotTheory.Grid.Rectangle.Basic
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.KnotTheory.Grid.CyclicInterval.Rotate

/-!
# Oriented grid rectangles under the mirror reflection

An oriented rectangle from a grid state `x` to a grid state `y` has the points of `x` at its
south-west and north-east corners and those of `y` at its north-west and south-east corners.
Reflecting the torus in a vertical axis exchanges west and east, so it turns the rectangle into
one whose south-west and north-east corners lie on the reflected `y`: the reflection reverses the
direction of rectangles. This file records that correspondence, between the rectangles from `x`
to `y` and those from `y.mirror` to `x.mirror` (`GridRectangleBetween.mirrorEquiv`), together with
the facts that it preserves emptiness and carries the covered squares, and so marking avoidance,
along the reflection `GridDiagram.mirror` of the marking squares.

The reversal is what makes the complex of the mirror image the dual of the original complex
(Ozsváth--Stipsicz--Szabó, Section 7.1).

## Main definitions

* `TauCeti.GridRectangleBetween.mirrorEquiv`: the oriented rectangles from `x` to `y` correspond
  to the oriented rectangles from `y.mirror` to `x.mirror`.

## Main results

* `TauCeti.GridRectangleBetween.isEmpty_mirrorEquiv`: the reflection preserves and reflects
  emptiness.
* `TauCeti.GridRectangleBetween.mem_coveredSquares_mirrorEquiv`: the reflected rectangle covers
  the reflected squares.
* `TauCeti.GridRectangleBetween.avoidsMarkings_mirrorEquiv`: the reflected rectangle avoids the
  markings of the reflected diagram exactly when the original rectangle avoids the markings.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 7.1.
-/

public section

namespace TauCeti

namespace GridRectangleBetween

variable {n : ℕ} {x y : GridState n}

/-- The reflection in a vertical axis carries an oriented rectangle from `x` to `y` to an
oriented rectangle from `y.mirror` to `x.mirror`. It negates the side columns modulo `n`, which
reverses their cyclic order, so the image of the terminal side column becomes the initial one;
the rows are unchanged. -/
def mirrorEquiv (x y : GridState n) :
    GridRectangleBetween x y ≃ GridRectangleBetween y.mirror x.mirror where
  toFun R :=
    { left := finRotate n R.right.rev
      right := finRotate n R.left.rev
      left_ne_right := fun h => R.left_ne_right (Fin.rev_injective ((finRotate n).injective h)).symm
      map_left := by
        rw [GridState.mirror_apply_finRotate_rev, GridState.mirror_apply_finRotate_rev,
          R.map_left]
      map_right := by
        rw [GridState.mirror_apply_finRotate_rev, GridState.mirror_apply_finRotate_rev,
          R.map_right]
      map_of_ne := fun c hl hr => by
        have hc := Fin.finRotate_rev_finRotate_rev c
        rw [← hc, GridState.mirror_apply_finRotate_rev, GridState.mirror_apply_finRotate_rev,
          R.map_of_ne]
        · exact fun h => hr (by rw [← hc, h])
        · exact fun h => hl (by rw [← hc, h]) }
  invFun S :=
    { left := finRotate n S.right.rev
      right := finRotate n S.left.rev
      left_ne_right := fun h => S.left_ne_right (Fin.rev_injective ((finRotate n).injective h)).symm
      map_left := by
        have h := S.map_left
        rw [← Fin.finRotate_rev_finRotate_rev S.right, ← Fin.finRotate_rev_finRotate_rev S.left,
          GridState.mirror_apply_finRotate_rev, GridState.mirror_apply_finRotate_rev] at h
        exact h.symm
      map_right := by
        have h := S.map_right
        rw [← Fin.finRotate_rev_finRotate_rev S.right, ← Fin.finRotate_rev_finRotate_rev S.left,
          GridState.mirror_apply_finRotate_rev, GridState.mirror_apply_finRotate_rev] at h
        exact h.symm
      map_of_ne := fun c hl hr => by
        have h := S.map_of_ne (finRotate n c.rev)
          (fun h => hr (by rw [← h, Fin.finRotate_rev_finRotate_rev]))
          (fun h => hl (by rw [← h, Fin.finRotate_rev_finRotate_rev]))
        rw [GridState.mirror_apply_finRotate_rev, GridState.mirror_apply_finRotate_rev] at h
        exact h.symm }
  left_inv R :=
    GridRectangleBetween.ext (Fin.finRotate_rev_finRotate_rev _) (Fin.finRotate_rev_finRotate_rev _)
  right_inv S :=
    GridRectangleBetween.ext (Fin.finRotate_rev_finRotate_rev _) (Fin.finRotate_rev_finRotate_rev _)

/-- The initial side column of the reflected rectangle is the negated terminal side column. -/
@[simp]
theorem mirrorEquiv_apply_left (R : GridRectangleBetween x y) :
    (mirrorEquiv x y R).left = finRotate n R.right.rev :=
  (rfl)

/-- The terminal side column of the reflected rectangle is the negated initial side column. -/
@[simp]
theorem mirrorEquiv_apply_right (R : GridRectangleBetween x y) :
    (mirrorEquiv x y R).right = finRotate n R.left.rev :=
  (rfl)

/-- The inverse reflection negates the terminal side column into the initial one. -/
@[simp]
theorem mirrorEquiv_symm_apply_left (S : GridRectangleBetween y.mirror x.mirror) :
    ((mirrorEquiv x y).symm S).left = finRotate n S.right.rev :=
  (rfl)

/-- The inverse reflection negates the initial side column into the terminal one. -/
@[simp]
theorem mirrorEquiv_symm_apply_right (S : GridRectangleBetween y.mirror x.mirror) :
    ((mirrorEquiv x y).symm S).right = finRotate n S.left.rev :=
  (rfl)

/-- The reflection keeps the initial side row of a rectangle. -/
@[simp]
theorem mirrorEquiv_apply_bottom (R : GridRectangleBetween x y) :
    (mirrorEquiv x y R).bottom = R.bottom := by
  rw [bottom_def, mirrorEquiv_apply_left, GridState.mirror_apply_finRotate_rev, R.map_right,
    bottom_def]

/-- The reflection keeps the terminal side row of a rectangle. -/
@[simp]
theorem mirrorEquiv_apply_top (R : GridRectangleBetween x y) :
    (mirrorEquiv x y R).top = R.top := by
  rw [top_def, mirrorEquiv_apply_right, GridState.mirror_apply_finRotate_rev, R.map_left, top_def]

/-- The reflection preserves and reflects emptiness of a rectangle. The reflected rectangle is
tested against its source `y.mirror`, the original one against its target `y`; the two states
agree in the interior columns. -/
@[simp]
theorem isEmpty_mirrorEquiv (R : GridRectangleBetween x y) :
    (mirrorEquiv x y R).IsEmpty ↔ R.IsEmpty := by
  rw [isEmpty_iff_forall_notMem_cIoo, isEmpty_iff_forall_notMem_cIoo_target,
    mirrorEquiv_apply_left, mirrorEquiv_apply_right, mirrorEquiv_apply_bottom,
    mirrorEquiv_apply_top, bottom_def, top_def, ← R.map_left, ← R.map_right]
  constructor
  · intro h c hc
    have := h (finRotate n c.rev) ((Grid.mem_cIoo_finRotate_rev _ _ _).mpr hc)
    rwa [GridState.mirror_apply_finRotate_rev] at this
  · intro h c hc
    rw [← Fin.finRotate_rev_finRotate_rev c, Grid.mem_cIoo_finRotate_rev] at hc
    rw [← Fin.finRotate_rev_finRotate_rev c, GridState.mirror_apply_finRotate_rev]
    exact h _ hc

/-- The reflection reverses the column of the squares a rectangle covers and keeps their row. -/
theorem mem_coveredSquares_mirrorEquiv (R : GridRectangleBetween x y) (p : Fin n × Fin n) :
    p ∈ (mirrorEquiv x y R).toGridRectangle.coveredSquares ↔
      (p.1.rev, p.2) ∈ R.toGridRectangle.coveredSquares := by
  obtain ⟨c, r⟩ := p
  simp only [GridRectangle.mem_coveredSquares, GridRectangle.mem_coveredColumns,
    GridRectangle.mem_coveredRows, toGridRectangle_left, toGridRectangle_right,
    toGridRectangle_bottom, toGridRectangle_top, mirrorEquiv_apply_left,
    mirrorEquiv_apply_right, mirrorEquiv_apply_bottom, mirrorEquiv_apply_top]
  rw [← Grid.rev_mem_cIco_finRotate_rev R.left R.right c.rev, Fin.rev_rev]

/-- The reflected rectangle avoids the markings of the reflected diagram exactly when the
original rectangle avoids the markings of the original diagram. -/
@[simp]
theorem avoidsMarkings_mirrorEquiv (R : GridRectangleBetween x y) (G : GridDiagram n) :
    (mirrorEquiv x y R).AvoidsMarkings G.mirror ↔ R.AvoidsMarkings G := by
  have key (S : Finset (Fin n × Fin n)) (T : Finset (Fin n × Fin n))
      (hT : ∀ p, p ∈ S ↔ (p.1.rev, p.2) ∈ T) :
      Disjoint (mirrorEquiv x y R).toGridRectangle.coveredSquares S ↔
        Disjoint R.toGridRectangle.coveredSquares T := by
    simp only [Finset.disjoint_left]
    constructor
    · intro h p hp hpT
      refine h (a := (p.1.rev, p.2)) ?_ ?_
      · rwa [mem_coveredSquares_mirrorEquiv, Fin.rev_rev]
      · rwa [hT, Fin.rev_rev]
    · intro h p hp hpS
      exact h ((mem_coveredSquares_mirrorEquiv R p).mp hp) ((hT p).mp hpS)
  rw [avoidsMarkings_iff, avoidsMarkings_iff, key _ _ G.mem_OSet_mirror,
    key _ _ G.mem_XSet_mirror]

end GridRectangleBetween

end TauCeti
