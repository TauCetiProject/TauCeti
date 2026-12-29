/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor
public import TauCeti.CategoryTheory.Bicategory.Opposite

/-!
# Pseudofunctors on 1-cell opposites

A pseudofunctor induces a pseudofunctor between the 1-cell opposites of its source and target,
without requiring either bicategory to be strict. Objects and local functors are unchanged after
wrapping, while horizontal composition is read in reverse order. Consequently the composition
comparison for `F.op` at `(f, g)` is the forward comparison for `F` at `(g.unop, f.unop)`.

The weak coherence is not definitionally invisible: left and right whiskering and the unitors
exchange roles, and the opposite associator is the inverse associator on the reversed triple.

## Main results

* `CategoryTheory.Pseudofunctor.op`: the 1-cell opposite pseudofunctor.
* `CategoryTheory.Pseudofunctor.op_mapComp`: the direction and reversed arguments of its
  composition comparison.
* `CategoryTheory.Pseudofunctor.op_id`, `CategoryTheory.Pseudofunctor.op_comp`: compatibility
  with identity and composition.

## References

* J. W. Barrett, C. Meusburger and G. Schaumann, *Gray categories with duals and their
  diagrams*, arXiv:1211.0529v3, §4.1, pp. 55–57: the opposite `F_op` of a weak 2-functor keeps
  the local functors and uses the comparison `Φ_{μ,ν}` on the reversed pair.
* The coherence conventions of the 1-cell opposite are those of Mathlib's
  `Bicategory.Opposite.bicategory`.
-/

public section

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Pseudofunctor

open _root_.CategoryTheory.Bicategory _root_.Bicategory.Opposite Opposite

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Apply a pseudofunctor to the 1-cell opposites. Whiskerings and unitors exchange sides, and
the associator of `Bᵒᵖ` is the inverse associator of `B` on the reversed triple. The body is
exposed because the statements of `op_map` and its companions are only well typed when
`F.op.obj` reduces to the wrapped object map. -/
@[expose]
def op (F : B ⥤ᵖ C) : Bᵒᵖ ⥤ᵖ Cᵒᵖ where
  obj a := Opposite.op (F.obj a.unop)
  map f := (F.map f.unop).op
  map₂ η := op2 (F.map₂ η.unop2)
  map₂_id f := by simp only [unop2_id, F.map₂_id, op2_id]
  map₂_comp η θ := by simp only [unop2_comp, F.map₂_comp, op2_comp]
  mapId a := (F.mapId a.unop).op2_unop
  mapComp f g := (F.mapComp g.unop f.unop).op2_unop
  map₂_whisker_left f g h η := by
    apply hom2_ext
    simp only [unop2_comp, unop2_op2, bicategory_whiskerLeft_unop2,
      Functor.mapIso_hom, Functor.mapIso_inv, opFunctor_map]
    exact F.map₂_whisker_right η.unop2 f.unop
  map₂_whisker_right η h := by
    apply hom2_ext
    simp only [unop2_comp, unop2_op2, bicategory_whiskerRight_unop2,
      Functor.mapIso_hom, Functor.mapIso_inv, opFunctor_map]
    exact F.map₂_whisker_left h.unop η.unop2
  map₂_left_unitor f := by
    apply hom2_ext
    simp only [unop2_comp, unop2_op2, bicategory_leftUnitor_hom_unop2,
      Functor.mapIso_hom, opFunctor_map]
    exact F.map₂_right_unitor f.unop
  map₂_right_unitor f := by
    apply hom2_ext
    simp only [unop2_comp, unop2_op2, bicategory_rightUnitor_hom_unop2,
      Functor.mapIso_hom, opFunctor_map]
    exact F.map₂_left_unitor f.unop
  map₂_associator f g h := by
    apply hom2_ext
    simp only [unop2_comp, unop2_op2, bicategory_associator_hom_unop2,
      Functor.mapIso_hom, Functor.mapIso_inv, opFunctor_map]
    exact F.map₂_associator_inv h.unop g.unop f.unop

@[simp]
theorem op_obj (F : B ⥤ᵖ C) (a : Bᵒᵖ) : F.op.obj a = Opposite.op (F.obj a.unop) := (rfl)

@[simp]
theorem op_map (F : B ⥤ᵖ C) {a b : Bᵒᵖ} (f : a ⟶ b) : F.op.map f = (F.map f.unop).op := (rfl)

@[simp]
theorem op_map₂ (F : B ⥤ᵖ C) {a b : Bᵒᵖ} {f g : a ⟶ b} (η : f ⟶ g) :
    F.op.map₂ η = op2 (F.map₂ η.unop2) := (rfl)

/-- The identity comparison of the opposite is the wrapped forward identity comparison. -/
@[simp]
theorem op_mapId (F : B ⥤ᵖ C) (a : Bᵒᵖ) : F.op.mapId a = (F.mapId a.unop).op2_unop := (rfl)

/-- The composition comparison of the opposite is the wrapped forward comparison with the
two input 1-morphisms reversed. -/
@[simp]
theorem op_mapComp (F : B ⥤ᵖ C) {a b c : Bᵒᵖ} (f : a ⟶ b) (g : b ⟶ c) :
    F.op.mapComp f g = (F.mapComp g.unop f.unop).op2_unop := (rfl)

/-- Taking the 1-cell opposite preserves the identity pseudofunctor. -/
@[simp]
theorem op_id : (Pseudofunctor.id B).op = Pseudofunctor.id Bᵒᵖ :=
  -- `Opposite.op`/`Opposite.unop` and `op2`/`unop2` are definitionally inverse wrappers, so
  -- every field agrees on the nose, including the two comparison isomorphisms.
  (rfl)

variable {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Taking the 1-cell opposite preserves composition of pseudofunctors, including both
comparison isomorphisms. -/
@[simp]
theorem op_comp (F : B ⥤ᵖ C) (G : C ⥤ᵖ D) : (F.comp G).op = F.op.comp G.op :=
  -- Both sides wrap the same composite data; see `op_id` for why the wrappers cancel.
  (rfl)

end CategoryTheory.Pseudofunctor
