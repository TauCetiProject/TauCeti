/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Suspension

/-!
# Pasting cofibre squares in stable quasicategories

Two adjacent cofibre squares through the same zero vertex extend to a coherent rectangle. By the
pasting law for pushouts, the outer square of this rectangle is a pushout with two zero corners.
In a stable quasicategory it therefore exhibits the second cofibre as the suspension of the
source of the first edge.

## Main results

* `SSet.IsCofiberSquare.exists_rectangle` and `SSet.Edge.exists_cofiberRectangle` fill the
  rectangle on two successive cofibre squares.
* `SSet.IsCofiberSquare.isPushoutSquare_outer`: its outer square is a pushout.
* `SSet.IsCofiberSquare.suspensionIsoOfAdjacentCofiberSquares` and
  `SSet.Edge.suspensionIsoCofiberToCofiber` identify the second cofibre with suspension. They are
  computed from the outer square by
  `SSet.IsCofiberSquare.suspensionIsoOfAdjacentCofiberSquares_def` and
  `SSet.Edge.suspensionIsoCofiberToCofiber_def`.

## References

* J. Lurie, *Higher Algebra*, Theorem 1.1.2.14.
-/

public section

universe u

open CategoryTheory MonoidalCategory Simplicial

namespace SSet

namespace IsCofiberSquare

variable {C : SSet.{u}} {x y o : C _⦋0⦌} {f : C.Edge x y} {σ τ : Δ[1] ⊗ Δ[1] ⟶ C}

/-- Successive cofibre squares extend to a coherent rectangle after transposing the second
square. -/
lemma exists_rectangle [Quasicategory C] (hs : IsCofiberSquare f σ)
    (ht : IsCofiberSquare hs.toCofiber τ) :
    ∃ p : Δ[2] ⊗ Δ[1] ⟶ C, rectangle.face 2 ≫ p = σ ∧
      rectangle.face 0 ≫ p = (β_ _ _).hom ≫ τ := by
  refine rectangle.exists_of_squares σ _
    ((square.δ_rev_tensorHom_id_comp_eq_iff σ ((β_ _ _).hom ≫ τ) 1 0).2 ?_)
  rw [square.edgeSnd_flip_edge, ht.edgeFst_zero_edge, hs.toCofiber_edge]

/-- The outer square of a rectangle on two successive cofibre squares is a pushout. -/
lemma isPushoutSquare_outer [Quasicategory C] (hs : IsCofiberSquare f σ)
    (ht : IsCofiberSquare hs.toCofiber τ) {p : Δ[2] ⊗ Δ[1] ⟶ C}
    (hp₁ : rectangle.face 2 ≫ p = σ) (hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ τ) :
    IsPushoutSquare (rectangle.face 1 ≫ p) :=
  (rectangle.isPushoutSquare_paste_horiz_iff p (hp₁.symm ▸ hs.isPushoutSquare)).1
    (hp₂.symm ▸ (square.isPushoutSquare_flip_iff τ).2 ht.isPushoutSquare)

/-- The initial vertex of the outer square of a rectangle whose left square is a cofibre square
of `f : x ⟶ y` is `x`. -/
lemma vertex_outer_zero_zero (hs : IsCofiberSquare f σ) {p : Δ[2] ⊗ Δ[1] ⟶ C}
    (hp₁ : rectangle.face 2 ≫ p = σ) : square.vertex (rectangle.face 1 ≫ p) 0 0 = x := by
  have h : (1 : Fin 3).succAbove 0 = (2 : Fin 3).succAbove 0 := by decide
  rw [← hs.vertex_zero_zero, ← hp₁, rectangle.vertex_face, rectangle.vertex_face, h]

variable [Quasicategory C] [IsStable C]

/-- In a stable quasicategory, if two cofibre squares with zero corner `o` have matching side
from `y` to the cofibre of `f : x ⟶ y`, the second cofibre is the suspension of `x` in the
homotopy category. The supplied rectangle `p` determines the comparison via its outer
pushout square (`suspensionIsoOfAdjacentCofiberSquares_def`). Such a rectangle exists by
`IsCofiberSquare.exists_rectangle`. -/
noncomputable def suspensionIsoOfAdjacentCofiberSquares (hs : IsCofiberSquare f σ)
    (ht : IsCofiberSquare hs.toCofiber τ) (ho : C.IsZeroVertex o)
    (h₀ : square.vertex σ 0 1 = o) (h₁ : square.vertex τ 0 1 = o)
    (p : Δ[2] ⊗ Δ[1] ⟶ C) (hp₁ : rectangle.face 2 ≫ p = σ)
    (hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ τ) :
    (HomotopyCategory.suspension ho).obj (HomotopyCategory.mk x) ≅
      HomotopyCategory.mk (square.vertex τ 1 1) :=
  eqToIso (by rw [hs.vertex_outer_zero_zero hp₁]) ≪≫
    HomotopyCategory.suspensionIsoOfIsPushoutSquare ho
      (rectangle.corners_face_one hp₁ hp₂ h₀ h₁) (hs.isPushoutSquare_outer ht hp₁ hp₂) ≪≫
    eqToIso (by rw [rectangle.vertex_face_one_one_one hp₂])

/-- The comparison of the second cofibre with the suspension is the comparison given by the outer
square of the rectangle, transported along the equalities of its vertices. -/
lemma suspensionIsoOfAdjacentCofiberSquares_def (hs : IsCofiberSquare f σ)
    (ht : IsCofiberSquare hs.toCofiber τ) (ho : C.IsZeroVertex o)
    (h₀ : square.vertex σ 0 1 = o) (h₁ : square.vertex τ 0 1 = o)
    (p : Δ[2] ⊗ Δ[1] ⟶ C) (hp₁ : rectangle.face 2 ≫ p = σ)
    (hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ τ) :
    hs.suspensionIsoOfAdjacentCofiberSquares ht ho h₀ h₁ p hp₁ hp₂ =
      eqToIso (by rw [hs.vertex_outer_zero_zero hp₁]) ≪≫
        HomotopyCategory.suspensionIsoOfIsPushoutSquare ho
          (rectangle.corners_face_one hp₁ hp₂ h₀ h₁) (hs.isPushoutSquare_outer ht hp₁ hp₂) ≪≫
        eqToIso (by rw [rectangle.vertex_face_one_one_one hp₂]) :=
  (rfl)

end IsCofiberSquare

namespace Edge

variable {C : SSet.{u}} [Quasicategory C] [IsStable C] {x y o : C _⦋0⦌}

/-- The chosen cofibre square of the edge `y ⟶ cofiber f` is a cofibre square of the edge read off
from the chosen cofibre square of `f`. -/
lemma isCofiberSquare_cofiberSquare_toCofiber (f : C.Edge x y) (ho : C.IsZeroVertex o) :
    IsCofiberSquare (f.isCofiberSquare_cofiberSquare ho).toCofiber
      ((f.toCofiber ho).cofiberSquare ho) :=
  have ht := (f.toCofiber ho).isCofiberSquare_cofiberSquare ho
  ⟨ht.edgeFst_zero_edge.trans ((f.toCofiber_edge ho).trans
    (f.isCofiberSquare_cofiberSquare ho).toCofiber_edge.symm), ht.isZeroVertex, ht.isPushoutSquare⟩

/-- The two chosen successive cofibre squares extend to a coherent rectangle. -/
lemma exists_cofiberRectangle (f : C.Edge x y) (ho : C.IsZeroVertex o) :
    ∃ p : Δ[2] ⊗ Δ[1] ⟶ C, rectangle.face 2 ≫ p = f.cofiberSquare ho ∧
      rectangle.face 0 ≫ p = (β_ _ _).hom ≫ (f.toCofiber ho).cofiberSquare ho :=
  (f.isCofiberSquare_cofiberSquare ho).exists_rectangle
    (f.isCofiberSquare_cofiberSquare_toCofiber ho)

/-- The cofibre of the edge from `y` to the chosen cofibre of `f : x ⟶ y` is isomorphic to the
suspension of `x` in the homotopy category of a stable quasicategory, using the outer square
of a coherent rectangle on the two chosen cofibre squares. -/
noncomputable def suspensionIsoCofiberToCofiber (f : C.Edge x y) (ho : C.IsZeroVertex o)
    (p : Δ[2] ⊗ Δ[1] ⟶ C) (hp₁ : rectangle.face 2 ≫ p = f.cofiberSquare ho)
    (hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ (f.toCofiber ho).cofiberSquare ho) :
    (HomotopyCategory.suspension ho).obj (HomotopyCategory.mk x) ≅
      HomotopyCategory.mk ((f.toCofiber ho).cofiber ho) :=
  (f.isCofiberSquare_cofiberSquare ho).suspensionIsoOfAdjacentCofiberSquares
    (f.isCofiberSquare_cofiberSquare_toCofiber ho) ho (f.vertex_cofiberSquare_zero_one ho)
    ((f.toCofiber ho).vertex_cofiberSquare_zero_one ho) p hp₁ hp₂ ≪≫
      eqToIso (by rw [(f.toCofiber ho).cofiber_def])

/-- The comparison for the chosen cofibres is the comparison for adjacent cofibre squares,
transported along the definition of the chosen cofibre. -/
lemma suspensionIsoCofiberToCofiber_def (f : C.Edge x y) (ho : C.IsZeroVertex o)
    (p : Δ[2] ⊗ Δ[1] ⟶ C) (hp₁ : rectangle.face 2 ≫ p = f.cofiberSquare ho)
    (hp₂ : rectangle.face 0 ≫ p = (β_ _ _).hom ≫ (f.toCofiber ho).cofiberSquare ho) :
    f.suspensionIsoCofiberToCofiber ho p hp₁ hp₂ =
      (f.isCofiberSquare_cofiberSquare ho).suspensionIsoOfAdjacentCofiberSquares
        (f.isCofiberSquare_cofiberSquare_toCofiber ho) ho (f.vertex_cofiberSquare_zero_one ho)
        ((f.toCofiber ho).vertex_cofiberSquare_zero_one ho) p hp₁ hp₂ ≪≫
          eqToIso (by rw [(f.toCofiber ho).cofiber_def]) :=
  (rfl)

end Edge

end SSet
