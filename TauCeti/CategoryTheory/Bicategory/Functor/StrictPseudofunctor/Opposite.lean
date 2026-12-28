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

## References

* J. W. Barrett, C. Meusburger and G. Schaumann, *Gray categories with duals and their
  diagrams*, arXiv:1211.0529v3, §4.1, pp. 55–57: the opposite `F_op` of a weak 2-functor keeps
  the local functors and uses the comparison `Φ_{μ,ν}` on the reversed pair.
* The coherence conventions of the 1-cell opposite are those of Mathlib's
  `Bicategory.Opposite.bicategory`.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.StrictPseudofunctor

open _root_.CategoryTheory.Bicategory _root_.Bicategory.Opposite Opposite

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Apply a strict pseudofunctor to the 1-cell opposites. Whiskerings and unitors exchange
sides, and the associator of `Bᵒᵖ` is the inverse associator of `B` on the reversed triple.
The body is exposed because the statements of `op_map` and its companions are only well typed
when `F.op.obj` reduces to the wrapped object map. -/
@[expose]
def op (F : StrictPseudofunctor B C) : StrictPseudofunctor Bᵒᵖ Cᵒᵖ := .mk' {
  obj a := Opposite.op (F.obj a.unop)
  map f := (F.map f.unop).op
  map₂ η := op2 (F.map₂ η.unop2)
  map₂_id f := by simp only [unop2_id, F.map₂_id, op2_id]
  map₂_comp η θ := by simp only [unop2_comp, F.map₂_comp, op2_comp]
  map_id a := by simp only [unop_id, F.map_id, op_id]
  map_comp f g := by simp only [unop_comp, F.map_comp, op_comp]
  map₂_whisker_left f g g' η := by
    simp only [bicategory_whiskerLeft_unop2, F.map₂_whisker_right, F.mapComp_eq_eqToIso,
      eqToIso.hom, eqToIso.inv, op2_comp, op2_eqToHom, op2_whiskerRight]
  map₂_whisker_right η g := by
    simp only [bicategory_whiskerRight_unop2, F.map₂_whisker_left, F.mapComp_eq_eqToIso,
      eqToIso.hom, eqToIso.inv, op2_comp, op2_eqToHom, op2_whiskerLeft]
  map₂_left_unitor f := by
    simp only [bicategory_leftUnitor_hom_unop2, F.map₂_rightUnitor_hom, op2_comp, op2_eqToHom,
      op2_rightUnitor_hom]
  map₂_right_unitor f := by
    simp only [bicategory_rightUnitor_hom_unop2, F.map₂_leftUnitor_hom, op2_comp, op2_eqToHom,
      op2_leftUnitor_hom]
  map₂_associator f g h := by
    simp only [bicategory_associator_hom_unop2, F.toPseudofunctor.map₂_associator_inv,
      F.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv, op2_comp, op2_eqToHom, op2_associator_inv,
      Iso.symm_inv, eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans_assoc,
      eqToHom_trans] }

@[simp]
theorem op_obj (F : StrictPseudofunctor B C) (a : Bᵒᵖ) :
    F.op.obj a = Opposite.op (F.obj a.unop) := (rfl)

@[simp]
theorem op_map (F : StrictPseudofunctor B C) {a b : Bᵒᵖ} (f : a ⟶ b) :
    F.op.map f = (F.map f.unop).op := (rfl)

@[simp]
theorem op_map₂ (F : StrictPseudofunctor B C) {a b : Bᵒᵖ} {f g : a ⟶ b} (η : f ⟶ g) :
    F.op.map₂ η = op2 (F.map₂ η.unop2) := (rfl)

/-- The identity comparison of the opposite is the wrapped forward identity comparison. -/
@[simp]
theorem op_mapId (F : StrictPseudofunctor B C) (a : Bᵒᵖ) :
    F.op.mapId a = (F.mapId a.unop).op2_unop := by
  rw [F.op.mapId_eq_eqToIso, F.mapId_eq_eqToIso]
  exact (eqToIso_map (opFunctor _ _) _).symm

/-- The composition comparison of the opposite is the wrapped forward comparison with the
two input 1-morphisms reversed. -/
@[simp]
theorem op_mapComp (F : StrictPseudofunctor B C) {a b c : Bᵒᵖ}
    (f : a ⟶ b) (g : b ⟶ c) :
    F.op.mapComp f g = (F.mapComp g.unop f.unop).op2_unop := by
  rw [F.op.mapComp_eq_eqToIso, F.mapComp_eq_eqToIso]
  exact (eqToIso_map (opFunctor _ _) _).symm

/-- Taking the 1-cell opposite preserves the identity strict 2-functor. -/
@[simp]
theorem op_id : (StrictPseudofunctor.id B).op = StrictPseudofunctor.id Bᵒᵖ :=
  -- `Opposite.op`/`Opposite.unop` and `op2`/`unop2` are definitionally inverse wrappers, so the
  -- object, 1-cell and 2-cell maps agree on the nose; `hext` then compares no coherence data.
  hext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

variable {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Taking the 1-cell opposite preserves composition of strict 2-functors. -/
@[simp]
theorem op_comp (F : StrictPseudofunctor B C) (G : StrictPseudofunctor C D) :
    (F.comp G).op = F.op.comp G.op :=
  -- Both sides wrap the same composite maps; see `op_id` for why the maps agree definitionally.
  hext (fun _ => rfl) (fun _ => HEq.rfl) (fun _ => HEq.rfl)

end CategoryTheory.StrictPseudofunctor
