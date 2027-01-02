/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TemperleyLieb.Category.Dagger
public import TauCeti.Algebra.TemperleyLieb.Category.Rigid
public import TauCeti.Algebra.TemperleyLieb.Category.Tower
public import TauCeti.CategoryTheory.Monoidal.Rigid.MiddleCap
import TauCeti.Algebra.TemperleyLieb.Category.Reflect
import TauCeti.CategoryTheory.Dagger.MiddleCap

/-!
# Middle cups and caps in the Temperley–Lieb category

In the linear Temperley–Lieb category the object `of 1` is its own dual, so the middle cap
`CategoryTheory.ExactPairing.capMid (of 1) (of 1) (of a) (of b)` closes the strands `a + 1` and
`a + 2` of `(a + 1) + (1 + b)` strands, and the middle cup `CategoryTheory.ExactPairing.cupMid`
creates them. This file identifies them, up to transport, with the cap and cup on two strands with
`a` straight strands on the left and `b` on the right, and identifies the middle cap followed by the
middle cup with a generator of the Temperley–Lieb algebra.

The objects `of a ⊗ of b` and `of (a + b)` agree by definition (`TauCeti.TLCat.tensorObj_of`), but
rewriting does not identify them. Where a proof passes from one form to the other, the last step is
therefore given as a term.

## Main results

* `TauCeti.TLCat.capMid_eq`, `TauCeti.TLCat.cupMid_eq`: up to transport, the middle cap is
  `1_a ⊗ cap ⊗ 1_b` and the middle cup is `1_a ⊗ cup ⊗ 1_b`.
* `TauCeti.TLCat.dagger_capMid`, `TauCeti.TLCat.dagger_cupMid`: vertical reflection exchanges them.
* `TauCeti.TLCat.capMid_of_zero`, `TauCeti.TLCat.cupMid_of_zero`: the case `b = 0`.
* `TauCeti.TLCat.capMid_comp_cupMid`: a middle cap followed by a middle cup is the generator with
  index `a`.
-/

public section

open CategoryTheory MonoidalCategory ExactPairing

namespace TauCeti.TLCat

universe u

variable {R : Type u} [CommRing R] {δ : R}

/-- The middle cap is the cap on two strands with `a` straight strands on its left and `b` on its
right. The transport rebrackets the number of points `a + 2 + b`. -/
theorem capMid_eq (a b : ℕ) :
    capMid (of 1) (of 1) (of a) (of b : TLCat R δ) =
      eqToHom (congrArg of (by omega : a + 1 + (1 + b) = a + 2 + b)) ≫
        ((of a ◁ cap : (of (a + 2) : TLCat R δ) ⟶ of a) ▷ of b :
          (of (a + 2 + b) : TLCat R δ) ⟶ of (a + b)) := by
  have hm : capMid (of 1) (of 1) (of a) (of b : TLCat R δ) =
      ((α_ (of a) (of 1) (of 1 ⊗ of b)).hom ≫ of a ◁ (α_ (of 1) (of 1) (of b)).inv ≫
        (α_ _ _ _).inv) ≫ (of a ◁ ε_ (of 1) (of 1)) ▷ of b ≫
          (α_ _ _ _).hom ≫ of a ◁ (λ_ (of b)).hom := by
    rw [capMid_def]
    monoidal
  simp only [associator_hom, associator_inv, leftUnitor_hom, whiskerLeft_eqToHom, eqToHom_trans,
    evaluation_one] at hm
  rw [hm]
  -- The last transport is between two forms of `of (a + b)` that agree by definition
  -- (`TLCat.tensorObj_of`).
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- Vertical reflection turns the middle cap into the middle cup. -/
theorem dagger_capMid (X A B : TLCat R δ) : dagger (capMid X X A B) = cupMid X X A B := by
  -- The dagger pairing of `X` has the same coevaluation.
  have h : dagger (ε_ X X) = η_ X X :=
    (dagger_eq_verticalReflectHom _).trans (verticalReflectHom_evaluation X)
  rw [ExactPairing.dagger_capMid, cupMid_def, cupMid_def, dagger_coevaluation, h]

/-- Vertical reflection turns the middle cup into the middle cap. -/
theorem dagger_cupMid (X A B : TLCat R δ) : dagger (cupMid X X A B) = capMid X X A B := by
  rw [← dagger_capMid, dagger_dagger]

/-- Vertical reflection turns the middle cap into the middle cup. This is `dagger_capMid` for
`verticalReflectHom`, to which `simp` rewrites the dagger. -/
@[simp]
theorem verticalReflectHom_capMid (k a b : ℕ) :
    verticalReflectHom (a + k + (k + b)) (a + b)
        (capMid (of k) (of k) (of a) (of b : TLCat R δ)) =
      cupMid (of k) (of k) (of a) (of b) :=
  (dagger_eq_verticalReflectHom _).symm.trans (dagger_capMid _ _ _)

/-- Vertical reflection turns the middle cup into the middle cap. This is `dagger_cupMid` for
`verticalReflectHom`, to which `simp` rewrites the dagger. -/
@[simp]
theorem verticalReflectHom_cupMid (k a b : ℕ) :
    verticalReflectHom (a + b) (a + k + (k + b))
        (cupMid (of k) (of k) (of a) (of b : TLCat R δ)) =
      capMid (of k) (of k) (of a) (of b) :=
  (dagger_eq_verticalReflectHom _).symm.trans (dagger_cupMid _ _ _)

/-- The middle cup is the cup on two strands with `a` straight strands on its left and `b` on its
right. The transport rebrackets the number of points `a + 2 + b`. This is `capMid_eq` upside
down. -/
theorem cupMid_eq (a b : ℕ) :
    cupMid (of 1) (of 1) (of a) (of b : TLCat R δ) =
      ((of a ◁ cup : (of a : TLCat R δ) ⟶ of (a + 2)) ▷ of b :
        (of (a + b) : TLCat R δ) ⟶ of (a + 2 + b)) ≫
          eqToHom (congrArg of (by omega : a + 2 + b = a + 1 + (1 + b))) := by
  rw [← dagger_capMid, capMid_eq, dagger_comp, dagger_eqToHom, dagger_whiskerLeft_cap_whiskerRight]

/-- With no strand to its right, the middle cap to the right of `a` strands is the cap on the
last two strands. -/
theorem capMid_of_zero (a : ℕ) :
    capMid (of 1) (of 1) (of a) (of 0 : TLCat R δ) =
      (of a ◁ cap : (of (a + 2) : TLCat R δ) ⟶ of a) := by
  rw [capMid_eq, eqToHom_refl]
  -- `of a ⊗ of 0` is `of a` by definition (`TLCat.tensorObj_of`).
  exact (Category.id_comp _).trans (whiskerRight_of_zero _)

/-- With no strand to its right, the middle cup on `of a` is the cup adding two last strands. -/
theorem cupMid_of_zero (a : ℕ) :
    cupMid (of 1) (of 1) (of a) (of 0 : TLCat R δ) =
      (of a ◁ cup : (of a : TLCat R δ) ⟶ of (a + 2)) := by
  rw [cupMid_eq, eqToHom_refl]
  -- `of a ⊗ of 0` is `of a` by definition (`TLCat.tensorObj_of`).
  exact (Category.comp_id _).trans (whiskerRight_of_zero _)

/-- A middle cap followed by a middle cup is the generator with index `a`. -/
@[reassoc]
theorem capMid_comp_cupMid (a b : ℕ) :
    capMid (of 1) (of 1) (of a) (of b : TLCat R δ) ≫ cupMid (of 1) (of 1) (of a) (of b) =
      (TLAlg.e R δ (⟨a, by omega⟩ : Fin (a + 1 + (1 + b) - 1))).asHom := by
  have h : a + 1 + (1 + b) = a + 2 + b := by omega
  have he : ((of a ◁ (cap ≫ cup) : (of (a + 2) : TLCat R δ) ⟶ of (a + 2)) ▷ of b :
      (of (a + 2 + b) : TLCat R δ) ⟶ of (a + 2 + b)) =
        (TLAlg.e R δ (⟨a, by omega⟩ : Fin (a + 2 + b - 1))).asHom := by
    rw [← TLAlg.asHom_e_last, TLAlg.asHom_e_whiskerRight]
    simp only [Fin.val_last]
  have hc : capMid (of 1) (of 1) (of a) (of b : TLCat R δ) ≫ cupMid (of 1) (of 1) (of a) (of b) =
      eqToHom (congrArg of h) ≫
        ((of a ◁ (cap ≫ cup) : (of (a + 2) : TLCat R δ) ⟶ of (a + 2)) ▷ of b :
          (of (a + 2 + b) : TLCat R δ) ⟶ of (a + 2 + b)) ≫ eqToHom (congrArg of h.symm) := by
    rw [capMid_eq, cupMid_eq, whiskerLeft_comp, comp_whiskerRight]
    simp only [Category.assoc]
  rw [hc, he, ← Category.assoc, ← TLAlg.asHom_e_comp_eqToHom R δ _ h ⟨a, by omega⟩,
    Category.assoc, eqToHom_trans, eqToHom_refl]
  exact Category.comp_id _

end TauCeti.TLCat
