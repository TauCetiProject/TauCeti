/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Limit.Pasting
public import TauCeti.AlgebraicTopology.Quasicategory.Stable.Suspension
import TauCeti.AlgebraicTopology.Quasicategory.Limit.EquivalenceSquare
import TauCeti.AlgebraicTopology.Quasicategory.MappingSpace.TerminalVertex

/-!
# Pasting cofibre squares in stable quasicategories

Two adjacent cofibre squares through the same zero vertex extend to a coherent rectangle. By the
pasting law for pushouts, the outer square of this rectangle is a pushout with two zero corners.
In a stable quasicategory it therefore exhibits the second cofibre as the suspension of the
source of the first edge.

The cofibre of an equivalence `f` is zero: in a pushout square on `f`, the edge opposite to `f` is
an equivalence, and in a cofibre square it joins the zero vertex to the cofibre. This holds in every
quasicategory.

## Main results

* `SSet.IsCofiberSquare.exists_rectangle` and `SSet.Edge.exists_cofiberRectangle` fill the
  rectangle on two successive cofibre squares.
* `SSet.IsCofiberSquare.isPushoutSquare_outer`: its outer square is a pushout.
* `SSet.IsCofiberSquare.isCofiberSquare_face_one_iff`: if the left square of a rectangle is a
  cofibre square, the outer square is a cofibre square exactly when the right square is a pushout
  square.
* `SSet.IsCofiberSquare.isCofiberSquare_flip_face_one`: a cofibre square of the edge opposite to `g`
  in a pushout square pastes to a cofibre square of `g`. The edges to the two cofibres are compared
  in `SSet.IsCofiberSquare.exists_iso_flip_face_one`.
* `SSet.IsCofiberSquare.isZeroVertex_of_isEquivalence` and
  `SSet.Edge.isZeroVertex_cofiber_of_isEquivalence`: the cofibre of an equivalence is zero.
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
  rw [rectangle.vertex_face_one_zero, hp₁, hs.vertex_zero_zero]

/-! ### Outer squares which are cofibre squares -/

section Outer

open HomotopyCategory

variable {z w c : C _⦋0⦌} {g : C.Edge y z} {h : C.Edge x z} {u : C.Edge c w}
  {α ρ : Δ[1] ⊗ Δ[1] ⟶ C} {p q : Δ[2] ⊗ Δ[1] ⟶ C}

/-- In a rectangle on the transposes of a square `α` and of a cofibre square `ρ` of the edge `u`,
suppose that the transpose of the outer square is a cofibre square of `g`. Its cofibre is that of
`u`, and the edge to it is the composite of the edge `j` of `α` from `(1, 0)` to `(1, 1)` and of the
edge to the cofibre of `u`. -/
lemma exists_iso_flip_face_one (hρ : IsCofiberSquare u ρ)
    (h₂ : rectangle.face 2 ≫ q = (β_ _ _).hom ≫ α) (h₀ : rectangle.face 0 ≫ q = (β_ _ _).hom ≫ ρ)
    (hq : IsCofiberSquare g ((β_ _ _).hom ≫ rectangle.face 1 ≫ q)) {j : C.Edge z w}
    (hj : (square.edgeSnd α 1).edge = j.edge) :
    ∃ i : HomotopyCategory.mk (square.vertex ρ 1 1) ≅
        HomotopyCategory.mk (square.vertex ((β_ _ _).hom ≫ rectangle.face 1 ≫ q) 1 1),
      homMk j ≫ homMk hρ.toCofiber ≫ i.hom = homMk hq.toCofiber := by
  let l : C.Edge z (square.vertex ρ 1 1) := hq.toCofiber.ofEq rfl (by
    rw [square.vertex_flip, rectangle.vertex_face_one_one, h₀, square.vertex_flip])
  have hl : homMk j ≫ homMk hρ.toCofiber = homMk l :=
    homMk_comp_homMk (rectangle.compStruct q 1
      (by rw [h₂, square.edgeFst_flip_edge, hj])
      (by rw [h₀, square.edgeFst_flip_edge, toCofiber_edge])
      (by rw [← square.edgeSnd_flip_edge, ← hq.toCofiber_edge]; rfl))
  obtain ⟨i, hi⟩ := exists_iso_of_edge_eq (e := l) (e' := hq.toCofiber) rfl
  exact ⟨i, by rw [reassoc_of% hl, hi]⟩

variable [Quasicategory C]

/-- In a rectangle whose left square is a cofibre square of `f`, the outer square is a cofibre
square of its edge in the row `0` if and only if the right square is a pushout square. -/
theorem isCofiberSquare_face_one_iff (hf : IsCofiberSquare f (rectangle.face 2 ≫ p))
    (hh : (square.edgeFst (rectangle.face 1 ≫ p) 0).edge = h.edge) :
    IsCofiberSquare h (rectangle.face 1 ≫ p) ↔ IsPushoutSquare (rectangle.face 0 ≫ p) := by
  rw [rectangle.isPushoutSquare_paste_horiz_iff p hf.isPushoutSquare]
  exact ⟨fun h ↦ h.isPushoutSquare, fun h ↦
    ⟨hh, rectangle.vertex_face_one_zero p 1 ▸ hf.isZeroVertex, h⟩⟩

/-- Let `α` be a pushout square with the edge `g` from `(0, 0)` to `(1, 0)`, and let `ρ` be a
cofibre square of the opposite edge `u` of `α`. In a rectangle on the transposes of `α` and `ρ`,
the transpose of the outer square is a cofibre square of `g`. -/
theorem isCofiberSquare_flip_face_one (hρ : IsCofiberSquare u ρ) (hα : IsPushoutSquare α)
    (h₂ : rectangle.face 2 ≫ q = (β_ _ _).hom ≫ α)
    (h₀ : rectangle.face 0 ≫ q = (β_ _ _).hom ≫ ρ) (hg : (square.edgeFst α 0).edge = g.edge) :
    IsCofiberSquare g ((β_ _ _).hom ≫ rectangle.face 1 ≫ q) where
  edgeFst_zero_edge := by
    rw [square.edgeFst_flip_edge, rectangle.edgeSnd_face_one_zero_edge, h₂,
      square.edgeSnd_flip_edge, hg]
  isZeroVertex := by
    rw [square.vertex_flip, rectangle.vertex_face_one_one, h₀, square.vertex_flip]
    exact hρ.isZeroVertex
  isPushoutSquare := by
    rw [square.isPushoutSquare_flip_iff, ← rectangle.isPushoutSquare_paste_horiz_iff q
      (by rwa [h₂, square.isPushoutSquare_flip_iff]), h₀, square.isPushoutSquare_flip_iff]
    exact hρ.isPushoutSquare

end Outer

/-- **The cofibre of an equivalence is zero**: for every cofibre square of an equivalence, the
vertex `(1, 1)` is a zero vertex. -/
theorem isZeroVertex_of_isEquivalence [Quasicategory C] (hs : IsCofiberSquare f σ)
    (hf : f.IsEquivalence) : C.IsZeroVertex (square.vertex σ 1 1) :=
  (isZeroVertex_iff_of_isEquivalence (square.edgeFst σ 1)
    ((square.isPushoutSquare_iff_isEquivalence_edgeFst
      ((Edge.isEquivalence_iff_of_edge_eq hs.edgeFst_zero_edge).2 hf)).1 hs.isPushoutSquare)).1
    hs.isZeroVertex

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

/-- The cofibre of an equivalence is a zero vertex. -/
theorem isZeroVertex_cofiber_of_isEquivalence {f : C.Edge x y} (hf : f.IsEquivalence)
    (ho : C.IsZeroVertex o) : C.IsZeroVertex (f.cofiber ho) := by
  rw [cofiber_def]
  exact (f.isCofiberSquare_cofiberSquare ho).isZeroVertex_of_isEquivalence hf

end Edge

end SSet
