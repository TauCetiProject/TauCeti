/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
/- AI assistance: aided by Muse Spark and Codex -/

public import Mathlib.CategoryTheory.Monoidal.Action.Basic
public import Mathlib.CategoryTheory.Simple
public import TauCeti.CategoryTheory.Abelian.Exact
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Faithfulness of a simple-unit module action

Let `C` be a right rigid monoidal category with zero morphisms and simple tensor unit, acting
additively on a preadditive category `M`. If the fixed-object action functor preserves
epimorphisms, then the action of two nonzero objects is nonzero. Indeed, the evaluation from the
right dual of the acting object to the tensor unit is a nonzero map to a simple object, hence an
epimorphism. Acting on it and using the action associator detects the original object.

When `C` is abelian and the fixed-object action is exact, this object detection makes it faithful.
Evaluation at one nonzero object then also proves that the curried action is faithful.

## References

* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Definition 7.12.9 and
  Theorem 7.12.11.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- The tensor unit acts nontrivially on every nonzero object. -/
theorem not_isZero_tensorUnit_actionObj {m : M} (hm : ¬ IsZero m) :
    ¬ IsZero ((𝟙_ C) ⊙ₗ m) :=
  fun h ↦ hm (h.of_iso (λₗ m).symm)

section ObjectDetection

variable [HasZeroMorphisms C] [HasEqualizers C] [Preadditive M]
variable [RightRigidCategory C]
variable [Simple (𝟙_ C)]
variable [∀ X : C, (actionLeft M X).Additive]

/-- If `X` and `m` are nonzero and acting on `m` preserves epimorphisms, then `X ⊙ₗ m` is
nonzero. This is the object-detection form of faithfulness for a simple-unit module action. -/
theorem not_isZero_actionObj {X : C} (hX : ¬ IsZero X) {m : M} (hm : ¬ IsZero m)
    [HasImage (ε_ X Xᘁ)] [(actionRight C m).PreservesEpimorphisms] : ¬ IsZero (X ⊙ₗ m) := by
  intro hXm
  have hε : Epi (ε_ X Xᘁ) := epi_of_ne_zero_to_simple (TauCeti.evaluation_ne_zero hX)
  have : Epi (ε_ X Xᘁ ⊵ₗ m) := (actionRight C m).map_epi (ε_ X Xᘁ)
  have hsource : IsZero ((Xᘁ ⊗ X) ⊙ₗ m) :=
    ((actionLeft M Xᘁ).map_isZero hXm).of_iso (αₗ Xᘁ X m)
  exact hm ((hsource.of_epi (ε_ X Xᘁ ⊵ₗ m)).of_iso (λₗ m).symm)

/-- A nonzero object acts by a nonzero endofunctor as soon as the module category contains a
nonzero object. -/
theorem not_isZero_actionLeft (X : C) (hX : ¬ IsZero X) (m : M) (hm : ¬ IsZero m)
    [HasImage (ε_ X Xᘁ)] [(actionRight C m).PreservesEpimorphisms] :
    ¬ IsZero (actionLeft M X) := by
  intro h
  exact not_isZero_actionObj hX hm (((evaluation M M).obj m).map_isZero h)

end ObjectDetection

section Faithful

variable [Abelian C] [Preadditive M] [RightRigidCategory C] [Simple (𝟙_ C)]
  [∀ X : C, (actionLeft M X).Additive]

/-- The fixed-object action functor is faithful when it is additive and preserves monomorphisms
and epimorphisms. These are the ordinary exactness hypotheses used here; they are distinct from
the projective-exact module-category predicate `TauCeti.IsExactModule`. -/
theorem faithful_actionRight (m : M) (hm : ¬ IsZero m) [(actionRight C m).Additive]
    [(actionRight C m).PreservesMonomorphisms]
    [(actionRight C m).PreservesEpimorphisms] : (actionRight C m).Faithful :=
  (actionRight C m).faithful_of_forall_isZero fun X hX ↦ by
    by_contra h
    exact not_isZero_actionObj h hm hX

/-- If the module category contains a nonzero object at which the action is exact, the curried
action into endofunctors is faithful. -/
theorem faithful_curriedAction (m : M) (hm : ¬ IsZero m) [(actionRight C m).Additive]
    [(actionRight C m).PreservesMonomorphisms]
    [(actionRight C m).PreservesEpimorphisms] : (curriedAction C M).Faithful where
  map_injective {X Y f g} h := by
    let _ : (actionRight C m).Faithful := faithful_actionRight (C := C) m hm
    apply (actionRight C m).map_injective
    exact congrArg (fun τ ↦ τ.app m) h

end Faithful

end CategoryTheory.MonoidalCategory.MonoidalLeftAction
