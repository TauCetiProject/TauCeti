/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Basic

/-!
# Evaluating a presheaf of rings

Restriction along a composite is successive restriction, and natural transformations
commute with restriction on elements.

## References

* The two lemmas are adapted from `map_map_apply` and `natTrans_map_apply` in the W2 drafts in
  `dadaurs/TauCeti`, file
  `Algebra/Category/ModuleCat/FiniteProjective/Pseudofunctor/Presheaf.lean` of
  `drafts/W2/final/TauCeti` at commit
  `1818de12c886526fc8e7164b51a314b9d85dab2b`.
-/

public section

open CategoryTheory Opposite

universe u v w

variable {C : Type w} [Category.{v} C] {X Y Z : C}

/-- Restriction of a section along `u` and then along `g` is restriction along `g ≫ u`. -/
theorem CategoryTheory.Functor.map_map_apply_op (R : Cᵒᵖ ⥤ CommRingCat.{u})
    {u : Y ⟶ X} {g : Z ⟶ Y} {gu : Z ⟶ X}
    (h : g ≫ u = gu) (a : R.obj (op X)) :
    (R.map g.op).hom ((R.map u.op).hom a) = (R.map gu.op).hom a := by
  rw [← h, op_comp, R.map_comp, CommRingCat.hom_comp, RingHom.comp_apply]

variable {R R' : Cᵒᵖ ⥤ CommRingCat.{u}} (ρ : R ⟶ R')

/-- A morphism of presheaves of rings commutes with restriction of sections. -/
theorem CategoryTheory.NatTrans.naturality_hom_apply_op (u : Y ⟶ X) (a : R.obj (op X)) :
    (ρ.app (op Y)).hom ((R.map u.op).hom a) = (R'.map u.op).hom ((ρ.app (op X)).hom a) :=
  RingHom.congr_fun (congrArg CommRingCat.Hom.hom (ρ.naturality u.op)) a
