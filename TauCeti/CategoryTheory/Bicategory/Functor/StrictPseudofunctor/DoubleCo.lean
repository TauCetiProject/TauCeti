/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.StrictPseudofunctor.Co

/-!
# Double 2-cell reversal of a bicategory

The canonical strict 2-functors between `B` and `Co (Co B)` wrap and unwrap objects,
`1`-morphisms and `2`-morphisms twice. They are strictly inverse, natural in arbitrary
strict 2-functors, and taking `Co` of either one gives the corresponding map for `Co B`.
No strictness of the bicategories is required.

## References

* J. W. Barrett, C. Meusburger, G. Schaumann, *Gray categories with duals and their
  diagrams*, arXiv:1211.0529v3, §4.1, pp. 55–56: the opposite of a weak 2-functor inverts its
  coherence isomorphisms, and taking an opposite twice returns the original. Their opposites
  also reverse `1`-morphism composition; here only `2`-morphisms are reversed.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.StrictPseudofunctor

open Bicategory Opposite TauCeti.Bicategory

variable (B : Type u₁) [Bicategory.{w₁, v₁} B]

/-- Wrap objects, `1`-morphisms and `2`-morphisms twice. -/
@[expose]
def toDoubleCo : StrictPseudofunctor B (Co (Co B)) := .mk'
  { obj a := Co.co (Co.co a)
    map f := op (op f)
    map₂ η := η.op.op
    map₂_id _ := rfl
    map₂_comp _ _ := rfl
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left := by intros; simp; rfl
    map₂_whisker_right := by intros; simp; rfl
    map₂_left_unitor := by intros; simp; rfl
    map₂_right_unitor := by intros; simp; rfl
    map₂_associator := by intros; simp; rfl }

/-- Unwrap objects, `1`-morphisms and `2`-morphisms twice. -/
@[expose]
def fromDoubleCo : StrictPseudofunctor (Co (Co B)) B := .mk'
  { obj a := a.unco.unco
    map f := unop (unop f)
    map₂ η := η.unop.unop
    map₂_id _ := rfl
    map₂_comp _ _ := rfl
    map_id _ := rfl
    map_comp _ _ := rfl
    map₂_whisker_left := by intros; simp
    map₂_whisker_right := by intros; simp
    map₂_left_unitor := by intros; simp
    map₂_right_unitor := by intros; simp
    map₂_associator := by intros; simp }

@[simp]
theorem toDoubleCo_obj (a : B) : (toDoubleCo B).obj a = Co.co (Co.co a) := (rfl)

@[simp]
theorem toDoubleCo_map {a b : B} (f : a ⟶ b) : (toDoubleCo B).map f = op (op f) := (rfl)

@[simp]
theorem toDoubleCo_map₂ {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    (toDoubleCo B).map₂ η = η.op.op := (rfl)

@[simp]
theorem fromDoubleCo_obj (a : Co (Co B)) : (fromDoubleCo B).obj a = a.unco.unco := (rfl)

@[simp]
theorem fromDoubleCo_map {a b : Co (Co B)} (f : a ⟶ b) :
    (fromDoubleCo B).map f = unop (unop f) := (rfl)

@[simp]
theorem fromDoubleCo_map₂ {a b : Co (Co B)} {f g : a ⟶ b} (η : f ⟶ g) :
    (fromDoubleCo B).map₂ η = η.unop.unop := (rfl)

/-- Wrapping and then unwrapping is the identity, including comparison data. -/
@[simp]
theorem toDoubleCo_comp_fromDoubleCo : (toDoubleCo B).comp (fromDoubleCo B) = id B :=
  hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Unwrapping and then wrapping is the identity, including comparison data. -/
@[simp]
theorem fromDoubleCo_comp_toDoubleCo :
    (fromDoubleCo B).comp (toDoubleCo B) = id (Co (Co B)) :=
  hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

variable {B} {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- Double wrapping commutes with every strict 2-functor. -/
theorem toDoubleCo_naturality (F : StrictPseudofunctor B C) :
    F.comp (toDoubleCo C) = (toDoubleCo B).comp F.co.co := by
  apply ext
  simp only [comp_toPseudofunctor, co_toPseudofunctor]
  exact PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Double unwrapping commutes with every strict 2-functor. This is the square of
`toDoubleCo_naturality` read through the two inverse laws. -/
theorem fromDoubleCo_naturality (F : StrictPseudofunctor B C) :
    F.co.co.comp (fromDoubleCo C) = (fromDoubleCo B).comp F :=
  (section_comp_eq_comp_retraction (fromDoubleCo_comp_toDoubleCo B)
    (toDoubleCo_comp_fromDoubleCo C) (toDoubleCo_naturality F)).symm

variable (B)

/-- Reversing the wrapping map agrees with wrapping the 2-cell dual. -/
@[simp]
theorem toDoubleCo_co : (toDoubleCo B).co = toDoubleCo (Co B) := by
  apply ext
  simp only [co_toPseudofunctor]
  exact PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Reversing the unwrapping map agrees with unwrapping the 2-cell dual. Both are inverse to
the same map by `toDoubleCo_co`, so this follows from the inverse laws. -/
@[simp]
theorem fromDoubleCo_co : (fromDoubleCo B).co = fromDoubleCo (Co B) := by
  simpa only [comp_id, id_comp] using
    section_comp_eq_comp_retraction (F := id (Co B)) (G := id (Co (Co (Co B))))
      (by rw [← co_comp, fromDoubleCo_comp_toDoubleCo, co_id])
      (toDoubleCo_comp_fromDoubleCo (Co B)) (by rw [id_comp, comp_id, toDoubleCo_co])

end CategoryTheory.StrictPseudofunctor
