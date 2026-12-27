/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Functor.Co

/-!
# Double 2-cell reversal of a Gray monoid

The canonical maps between `B` and `Co (Co B)` are strictly inverse
structure-preserving maps. They preserve the order of the object tensor, both separate
1-cell and 2-cell tensors, and the forward tensorator: the two inversions of the
tensorator cancel. They are natural in arbitrary structure-preserving maps, including
maps whose object tensor equations are only propositional equalities.

Taking `Co` of either comparison gives the corresponding comparison for `Co B`.
This is the local 2-cell reversal of the landed Gray monoid; no reversal of the
object tensor or 1-cell composition is involved.

## References

* J. W. Barrett, C. Meusburger, G. Schaumann, *Gray categories with duals and their
  diagrams*, arXiv:1211.0529v3, §4.1, Definition 4.1 and the involution paragraph,
  pp. 55–57. Their full higher opposites also reverse other compositions.
* J. C. Baez, M. Neuchl, *Higher-dimensional algebra I: braided monoidal
  2-categories*, Adv. Math. 121 (1996), §2.1, Definition 2 and Lemmas 3–4,
  author PDF pp. 10–12.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace TauCeti.SemistrictMonoidalFunctor

open CategoryTheory Bicategory Opposite TauCeti.Bicategory SemistrictMonoidal

variable (B : Type u₁) [Bicategory.{w₁, v₁} B] [SemistrictMonoidal B]

/-- Wrap objects and both cell dimensions twice, preserving the full Gray structure. -/
@[expose]
def toDoubleCo : SemistrictMonoidalFunctor B (Co (Co B)) where
  toStrictPseudofunctor := .mk''
    { obj a := Co.co (Co.co a)
      map f := op (op f)
      map₂ η := η.op.op
      map₂_id _ := rfl
      map₂_comp _ _ := rfl
      map_id _ := rfl
      map_comp _ _ := rfl
      map₂_whisker_left := by
        intro a b c f g g' η
        apply Co.hom₂_ext (B := Co B) (a := Co.co (Co.co a)) (b := Co.co (Co.co c))
        simp
        rfl
      map₂_whisker_right := by
        intro a b c f f' η g
        apply Co.hom₂_ext (B := Co B) (a := Co.co (Co.co a)) (b := Co.co (Co.co c))
        simp
        rfl }
  obj_tensorObj _ _ := rfl
  obj_tensorUnit := rfl
  map_tensorLeftMap _ _ _ _ := HEq.rfl
  map_tensorRightMap _ _ := HEq.rfl
  map₂_tensorLeftMap₂ _ _ _ _ _ _ := HEq.rfl
  map₂_tensorRightMap₂ _ _ := HEq.rfl
  map₂_tensorator_hom _ _ := HEq.rfl

/-- Unwrap objects and both cell dimensions twice, restoring the forward tensorator. -/
@[expose]
def fromDoubleCo : SemistrictMonoidalFunctor (Co (Co B)) B where
  toStrictPseudofunctor := .mk''
    { obj a := a.unco.unco
      map f := unop (unop f)
      map₂ η := η.unop.unop
      map₂_id _ := rfl
      map₂_comp _ _ := rfl
      map_id _ := rfl
      map_comp _ _ := rfl
      map₂_whisker_left := by intros; simp
      map₂_whisker_right := by intros; simp }
  obj_tensorObj _ _ := rfl
  obj_tensorUnit := rfl
  map_tensorLeftMap _ _ _ _ := HEq.rfl
  map_tensorRightMap _ _ := HEq.rfl
  map₂_tensorLeftMap₂ _ _ _ _ _ _ := HEq.rfl
  map₂_tensorRightMap₂ _ _ := HEq.rfl
  map₂_tensorator_hom _ _ := HEq.rfl

@[simp]
theorem toDoubleCo_obj (a : B) : (toDoubleCo B).obj a = Co.co (Co.co a) := (rfl)

@[simp]
theorem toDoubleCo_map {a b : B} (f : a ⟶ b) :
    (toDoubleCo B).map f = op (op f) := (rfl)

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

/-- Wrapping and then unwrapping is the identity, including strict comparison data. -/
@[simp]
theorem toDoubleCo_comp_fromDoubleCo :
    (toDoubleCo B).comp (fromDoubleCo B) = id B := by
  apply ext
  apply StrictPseudofunctor.ext
  change (toDoubleCo B).co.toStrictPseudofunctor.toPseudofunctor.toPrelaxFunctor =
    (toDoubleCo (Co B)).toStrictPseudofunctor.toPseudofunctor.toPrelaxFunctor
  simp only [co_toStrictPseudofunctor, StrictPseudofunctor.co_toPseudofunctor]
  exact PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Unwrapping and then wrapping is the identity, including strict comparison data. -/
@[simp]
theorem fromDoubleCo_comp_toDoubleCo :
    (fromDoubleCo B).comp (toDoubleCo B) = id (Co (Co B)) := by
  apply ext
  apply StrictPseudofunctor.ext
  change (fromDoubleCo B).co.toStrictPseudofunctor.toPseudofunctor.toPrelaxFunctor =
    (fromDoubleCo (Co B)).toStrictPseudofunctor.toPseudofunctor.toPrelaxFunctor
  simp only [co_toStrictPseudofunctor, StrictPseudofunctor.co_toPseudofunctor]
  exact PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

variable {B} {C : Type u₂} [Bicategory.{w₂, v₂} C] [SemistrictMonoidal C]

/-- Double wrapping commutes with every structure-preserving map. -/
theorem toDoubleCo_naturality (F : SemistrictMonoidalFunctor B C) :
    F.comp (toDoubleCo C) = (toDoubleCo B).comp F.co.co := by
  apply ext
  apply StrictPseudofunctor.ext
  change (F.comp (toDoubleCo C)).toStrictPseudofunctor.toPseudofunctor.toPrelaxFunctor =
    ((toDoubleCo B).comp F.co.co).toStrictPseudofunctor.toPseudofunctor.toPrelaxFunctor
  simp only [comp_toStrictPseudofunctor, co_toStrictPseudofunctor,
    StrictPseudofunctor.comp_toPseudofunctor, StrictPseudofunctor.co_toPseudofunctor]
  exact PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Double unwrapping commutes with every structure-preserving map. -/
theorem fromDoubleCo_naturality (F : SemistrictMonoidalFunctor B C) :
    F.co.co.comp (fromDoubleCo C) = (fromDoubleCo B).comp F := by
  apply ext
  apply StrictPseudofunctor.ext
  change (F.co.co.comp (fromDoubleCo C)).toStrictPseudofunctor.toPseudofunctor.toPrelaxFunctor =
    ((fromDoubleCo B).comp F).toStrictPseudofunctor.toPseudofunctor.toPrelaxFunctor
  simp only [comp_toStrictPseudofunctor, co_toStrictPseudofunctor,
    StrictPseudofunctor.comp_toPseudofunctor, StrictPseudofunctor.co_toPseudofunctor]
  exact PrelaxFunctor.hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

variable (B)

/-- Reversing the wrapping map agrees with wrapping the 2-cell dual. -/
theorem toDoubleCo_co : (toDoubleCo B).co = toDoubleCo (Co B) := by
  apply ext
  rw [co_toStrictPseudofunctor]
  apply StrictPseudofunctor.hext <;> intros
  all_goals
    rw [StrictPseudofunctor.co_toPseudofunctor]
    rfl

/-- Reversing the unwrapping map agrees with unwrapping the 2-cell dual. -/
theorem fromDoubleCo_co : (fromDoubleCo B).co = fromDoubleCo (Co B) := by
  apply ext
  rw [co_toStrictPseudofunctor]
  apply StrictPseudofunctor.hext <;> intros
  all_goals
    rw [StrictPseudofunctor.co_toPseudofunctor]
    rfl

end TauCeti.SemistrictMonoidalFunctor
