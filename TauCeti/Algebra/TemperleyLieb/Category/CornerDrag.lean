/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Monoidal
public import TauCeti.Algebra.TemperleyLieb.Category.Symmetry
import TauCeti.Combinatorics.PlanarMatching.CornerDrag

/-!
# Corner-dragging as composition with a cup in `TLCat R δ`

In the linear Temperley–Lieb category `TauCeti.TLCat R δ`, dragging the bottom-right corner of a
morphism up to the top boundary is the linear equivalence
`TauCeti.TLCat.dragRight n m : (of (n + 1) ⟶ of m) ≃ₗ[R] (of n ⟶ of (m + 1))`, defined on the
diagram basis by relabelling matchings. This file identifies it with composition with the cup of
the self-duality of a single strand,

`dragRight n m f = (ρ_ (of n)).inv ≫ of n ◁ cup ≫ f ▷ of 1`,

and its inverse with composition with the cap (`TauCeti.TLCat.dragRight_symm_apply`). So
composing with a cup on the right is an `R`-linear isomorphism, whose inverse composes with a cap:
this is Frobenius reciprocity for the self-duality of `of 1`. The mirror statements, for the
left corners, a cup on the left and a cap on the left, are `TauCeti.TLCat.dragLeft_apply` and
`TauCeti.TLCat.dragLeft_symm_apply`. In each case no closed circle is formed, so the loop value
`δ` does not appear.

The formulas are the linear extensions of their diagram versions
(`TauCeti.TLDiagCat.Hom.mk_dragRight`, `TauCeti.TLDiagCat.Hom.mk_dragRight_symm`,
`TauCeti.TLDiagCat.Hom.mk_dragLeft`, `TauCeti.TLDiagCat.Hom.mk_dragLeft_symm`) along the strict
monoidal linearization functor `TauCeti.TLCat.linearize R δ`.

## Main results

* `TauCeti.TLCat.dragRight_apply`: dragging the bottom-right corner up is composing with a cup on
  the right.
* `TauCeti.TLCat.dragRight_symm_apply`: dragging the top-right corner down is composing with a cap
  on the right.
* `TauCeti.TLCat.dragLeft_apply`, `TauCeti.TLCat.dragLeft_symm_apply`: the same on the left,
  with a cup on the left of `of n` and a cap on the left of `of m`.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845, §2.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R} {n m : ℕ}

/-- **Dragging the bottom-right corner up is composing with a cup**: for
`f : of (n + 1) ⟶ of m`, the linear equivalence `dragRight n m` sends `f` to the cup on the right of
`of n` followed by `f` next to a straight strand. -/
theorem dragRight_apply (f : (of (n + 1) : TLCat R δ) ⟶ of m) :
    dragRight n m f = (ρ_ (of n)).inv ≫ of n ◁ cup ≫ f ▷ of 1 := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | smul r f hf => simp [hf]
  | basis x =>
    rw [diagBasis_eq_linearize_map, dragRight_linearize_map, TLDiagCat.Hom.mk_dragRight,
      Functor.map_comp, Functor.map_comp, linearize_map_rightUnitor_inv,
      linearize_map_whiskerLeft, linearize_map_cup, linearize_map_whiskerRight]
    -- The objects `(linearize R δ).obj (TLDiagCat.of k)` are `of k` by definition
    -- (`linearize_obj_of`); the morphisms are typed by them, so they are not rewritten.
    rfl

/-- **Dragging the top-right corner down is composing with a cap**: the inverse of `dragRight n m`
sends `g : of n ⟶ of (m + 1)` to `g` next to a straight strand followed by the cap on the right of
`of m`. -/
theorem dragRight_symm_apply (g : (of n : TLCat R δ) ⟶ of (m + 1)) :
    (dragRight n m).symm g = g ▷ of 1 ≫ of m ◁ cap ≫ (ρ_ (of m)).hom := by
  induction g using hom_induction with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | smul r f hf => simp [hf]
  | basis x =>
    rw [diagBasis_eq_linearize_map, dragRight_symm_linearize_map,
      TLDiagCat.Hom.mk_dragRight_symm,
      Functor.map_comp, Functor.map_comp, linearize_map_rightUnitor_hom,
      linearize_map_whiskerLeft, linearize_map_cap, linearize_map_whiskerRight]
    -- The objects `(linearize R δ).obj (TLDiagCat.of k)` are `of k` by definition
    -- (`linearize_obj_of`); the morphisms are typed by them, so they are not rewritten.
    rfl

/-- **Dragging the bottom-left corner up is composing with a cup**: for `f : of (n + 1) ⟶ of m`,
the linear equivalence `dragLeft n m` sends `f` to the cup on the left of `of n` followed by `f`
next to a straight strand on its left, up to the identifications
`of 2 ⊗ of n = of 1 ⊗ of (n + 1)` and `of 1 ⊗ of m = of (m + 1)`. -/
theorem dragLeft_apply (f : (of (n + 1) : TLCat R δ) ⟶ of m) :
    dragLeft n m f = (λ_ (of n)).inv ≫ cup ▷ of n ≫ eqToHom (TLCat.ext (by simp; omega)) ≫
      of 1 ◁ f ≫ eqToHom (TLCat.ext (by simp; omega)) := by
  induction f using hom_induction with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | smul r f hf => simp [hf]
  | basis x =>
    rw [diagBasis_eq_linearize_map, dragLeft_linearize_map, TLDiagCat.Hom.mk_dragLeft,
      Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp,
      linearize_map_leftUnitor_inv, linearize_map_whiskerRight, linearize_map_cup, eqToHom_map,
      linearize_map_whiskerLeft, eqToHom_map]
    -- The objects `(linearize R δ).obj (TLDiagCat.of k)` are `of k` by definition
    -- (`linearize_obj_of`); the morphisms are typed by them, so they are not rewritten.
    rfl

/-- **Dragging the top-left corner down is composing with a cap**: the inverse of `dragLeft n m`
sends `g : of n ⟶ of (m + 1)` to `g` next to a straight strand on its left followed by the cap on
the left of `of m`, up to the identifications `of (n + 1) = of 1 ⊗ of n` and
`of 1 ⊗ of (m + 1) = of 2 ⊗ of m`. -/
theorem dragLeft_symm_apply (g : (of n : TLCat R δ) ⟶ of (m + 1)) :
    (dragLeft n m).symm g = eqToHom (TLCat.ext (by simp; omega)) ≫ of 1 ◁ g ≫
      eqToHom (TLCat.ext (by simp; omega)) ≫ cap ▷ of m ≫ (λ_ (of m)).hom := by
  induction g using hom_induction with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | smul r f hf => simp [hf]
  | basis x =>
    rw [diagBasis_eq_linearize_map, dragLeft_symm_linearize_map,
      TLDiagCat.Hom.mk_dragLeft_symm,
      Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp, eqToHom_map,
      linearize_map_whiskerLeft, eqToHom_map, linearize_map_whiskerRight, linearize_map_cap,
      linearize_map_leftUnitor_hom]
    -- The objects `(linearize R δ).obj (TLDiagCat.of k)` are `of k` by definition
    -- (`linearize_obj_of`); the morphisms are typed by them, so they are not rewritten.
    rfl

end TauCeti.TLCat
