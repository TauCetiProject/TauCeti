/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Opposite

/-!
# Strict 2-functors on 1-cell opposites

The 1-cell opposite of a strict pseudofunctor is strict, without requiring either bicategory
to be strict. Objects and local maps are unchanged after wrapping, while horizontal composition
is read in reverse order. Consequently the composition comparison for `F.op` at `(f, g)` is the
forward comparison for `F` at `(g.unop, f.unop)`.

The weak coherence is not definitionally invisible: left and right whiskering and the unitors
exchange roles, and the opposite associator is the inverse associator on the reversed triple.

## Main results

* `CategoryTheory.StrictPseudofunctor.op`: the 1-cell opposite strict pseudofunctor.
* `CategoryTheory.StrictPseudofunctor.op_mapComp`: the direction and reversed arguments of its
  composition comparison.
* `CategoryTheory.StrictPseudofunctor.op_id`, `CategoryTheory.StrictPseudofunctor.op_comp`:
  compatibility with identity and composition.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.StrictPseudofunctor

open _root_.CategoryTheory.Bicategory _root_.Bicategory.Opposite Opposite

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

private theorem op2_eqToHom {a b : C} {f g : a ⟶ b} (h : f = g) :
    op2 (eqToHom h) = eqToHom (congrArg Quiver.Hom.op h) := by
  subst g
  rfl

/-- The core data used to construct the 1-cell opposite strict pseudofunctor. -/
@[expose]
def opCore (F : StrictPseudofunctor B C) : StrictPseudofunctorCore Bᵒᵖ Cᵒᵖ where
  obj a := op (F.obj a.unop)
  map f := (F.map f.unop).op
  map₂ η := op2 (F.map₂ η.unop2)
  map₂_id f := congrArg op2 (F.map₂_id f.unop)
  map₂_comp η θ := congrArg op2 (F.map₂_comp η.unop2 θ.unop2)
  map_id a := congrArg Quiver.Hom.op (F.map_id a.unop)
  map_comp f g := congrArg Quiver.Hom.op (F.map_comp g.unop f.unop)
  map₂_whisker_left f g g' η := by
    change op2 (F.map₂ (η.unop2 ▷ f.unop)) = _
    rw [F.map₂_whisker_right, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv, op2_comp, op2_eqToHom]
    rfl
  map₂_whisker_right η g := by
    change op2 (F.map₂ (g.unop ◁ η.unop2)) = _
    rw [F.map₂_whisker_left, F.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso]
    simp only [eqToIso.hom, eqToIso.inv, op2_comp, op2_eqToHom]
    rfl
  map₂_left_unitor f := by
    change op2 (F.map₂ (ρ_ f.unop).hom) = _
    rw [F.map₂_rightUnitor_hom]
    simp only [op2_comp, op2_eqToHom, op2_rightUnitor_hom]
  map₂_right_unitor f := by
    change op2 (F.map₂ (λ_ f.unop).hom) = _
    rw [F.map₂_leftUnitor_hom]
    simp only [op2_comp, op2_eqToHom, op2_leftUnitor_hom]
  map₂_associator f g h := by
    change op2 (F.map₂ (α_ h.unop g.unop f.unop).inv) = _
    rw [F.toPseudofunctor.map₂_associator_inv]
    simp only [F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, op2_comp,
      op2_eqToHom, op2_associator_inv, Iso.symm_inv, eqToHom_whiskerRight,
      whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_trans]

/-- Apply a strict pseudofunctor to the 1-cell opposites. -/
@[expose]
def op (F : StrictPseudofunctor B C) : StrictPseudofunctor Bᵒᵖ Cᵒᵖ :=
  StrictPseudofunctor.mk' (opCore F)

@[simp]
theorem op_obj (F : StrictPseudofunctor B C) (a : Bᵒᵖ) :
    F.op.obj a = Opposite.op (F.obj a.unop) := rfl

@[simp]
theorem op_map (F : StrictPseudofunctor B C) {a b : Bᵒᵖ} (f : a ⟶ b) :
    F.op.map f = (F.map f.unop).op := rfl

@[simp]
theorem op_map₂ (F : StrictPseudofunctor B C) {a b : Bᵒᵖ} {f g : a ⟶ b} (η : f ⟶ g) :
    F.op.map₂ η = op2 (F.map₂ η.unop2) := rfl

/-- The identity comparison of the opposite is the wrapped forward identity comparison. -/
@[simp]
theorem op_mapId (F : StrictPseudofunctor B C) (a : Bᵒᵖ) :
    F.op.mapId a = (F.mapId a.unop).op2_unop := by
  change eqToIso ((opCore F).map_id a) =
    (F.toPseudofunctor.mapId a.unop).op2_unop
  symm
  apply Iso.ext
  change op2 (F.mapId a.unop).hom = _
  rw [F.mapId_eq_eqToIso, eqToIso.hom, op2_eqToHom]
  rfl

/-- The composition comparison of the opposite is the wrapped forward comparison with the
two input 1-morphisms reversed. -/
@[simp]
theorem op_mapComp (F : StrictPseudofunctor B C) {a b c : Bᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) :
    F.op.mapComp f g = (F.mapComp g.unop f.unop).op2_unop := by
  change eqToIso ((opCore F).map_comp f g) =
    (F.toPseudofunctor.mapComp g.unop f.unop).op2_unop
  symm
  apply Iso.ext
  change op2 (F.mapComp g.unop f.unop).hom = _
  rw [F.mapComp_eq_eqToIso, eqToIso.hom, op2_eqToHom]
  rfl

/-- Taking the 1-cell opposite preserves the identity strict 2-functor. -/
@[simp]
theorem op_id : (StrictPseudofunctor.id B).op = StrictPseudofunctor.id Bᵒᵖ := by
  apply hext <;> intros <;> rfl

variable {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Taking the 1-cell opposite preserves composition of strict 2-functors. -/
@[simp]
theorem op_comp (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D) :
    (F.comp G).op = F.op.comp G.op := by
  apply hext <;> intros <;> rfl

end CategoryTheory.StrictPseudofunctor
