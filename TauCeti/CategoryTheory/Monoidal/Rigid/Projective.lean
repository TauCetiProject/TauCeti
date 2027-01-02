/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.DualFunctor
public import TauCeti.CategoryTheory.Monoidal.Rigid.LeftDualFunctor
public import TauCeti.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Projective and injective objects in rigid monoidal categories

Tensoring with a dualizable object is both a left and a right adjoint. This file records the
consequences for projective and injective objects.

* Projective objects form a two-sided tensor ideal: `P ⊗ X` and `X ⊗ P` are projective when `P`
  is, and likewise for injective objects. Each statement only asks that `X` have the relevant dual
  and that tensoring with that dual preserves epimorphisms (respectively monomorphisms), which
  holds in any rigid monoidal category.
* Duality is a contravariant equivalence (`TauCeti.rightDualFunctorIsEquivalence` and
  `TauCeti.leftDualFunctorIsEquivalence`), so it exchanges projective and injective objects:
  `Xᘁ` is projective if and only if `X` is injective, and `Xᘁ` is injective if and only if `X`
  is projective; the same holds for left duals.
* In a rigid monoidal category where the unit is a quotient of a projective object `P`, tensoring
  on the right with `P` is faithful, so every object `X` embeds into `(X ⊗ P) ⊗ Pᘁ` through the
  unit of the adjunction `tensorRight P ⊣ tensorRight Pᘁ`. This object is projective, so
  injective objects are projective. Together with duality this gives the quasi-Frobenius
  property of a rigid monoidal category with enough projectives: an object is projective if and
  only if it is injective (`TauCeti.RigidCategory.projective_iff_injective`). Such a category
  also has enough injectives.

No abelian, linear or finiteness hypothesis is needed; in particular the results apply to finite
tensor categories and to finite multitensor categories, whose unit need not be simple.

## Main declarations

* `TauCeti.projective_tensorObj_left`, `TauCeti.projective_tensorObj_right`,
  `TauCeti.injective_tensorObj_left` and `TauCeti.injective_tensorObj_right`: projective and
  injective objects form tensor ideals;
* `TauCeti.projective_rightDual_iff`, `TauCeti.injective_rightDual_iff`,
  `TauCeti.projective_leftDual_iff` and `TauCeti.injective_leftDual_iff`: duality exchanges
  projective and injective objects;
* `TauCeti.faithful_tensorRight_of_epi` and `TauCeti.mono_tensorRightAdjunction_unit_app`:
  tensoring on the right with an object `P` mapping onto the unit is faithful, so the unit
  `X ⟶ (X ⊗ P) ⊗ Pᘁ` is a monomorphism;
* `TauCeti.RigidCategory.exists_mono_projective`: in a rigid monoidal category with enough
  projectives, every object embeds into a projective object;
* `TauCeti.RigidCategory.projective_of_injective`, `TauCeti.RigidCategory.injective_of_projective`
  and `TauCeti.RigidCategory.projective_iff_injective`: in a rigid monoidal category with enough
  projectives, projective and injective objects coincide;
* `TauCeti.RigidCategory.enoughInjectives_of_enoughProjectives`: such a category has enough
  injectives.

## Implementation notes

The tensor ideal statements are theorems rather than instances. A failing search for a
`Projective` instance on an arbitrary object runs through Mathlib's instances relating projective
and injective objects of opposite categories until it times out, so instances whose hypotheses
ask for a projective factor make nested searches time out instead of failing.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], Proposition
  4.2.12 and Proposition 6.1.3
-/

public section

open CategoryTheory MonoidalCategory MonoidalOpposite

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section TensorIdeal

/-- The tensor product `P ⊗ X` of a projective object `P` with an object `X` having a right dual
is projective, as soon as tensoring on the right with `Xᘁ` preserves epimorphisms; this holds in
any rigid monoidal category. -/
theorem projective_tensorObj_left (P X : C) [Projective P] [HasRightDual X]
    [(tensorRight Xᘁ).PreservesEpimorphisms] : Projective (P ⊗ X) :=
  (tensorRightAdjunction X Xᘁ).map_projective P ‹_›

/-- The tensor product `X ⊗ P` of an object `X` having a left dual with a projective object `P`
is projective, as soon as tensoring on the left with `ᘁX` preserves epimorphisms; this holds in
any rigid monoidal category. -/
theorem projective_tensorObj_right (X P : C) [Projective P] [HasLeftDual X]
    [(tensorLeft (ᘁX)).PreservesEpimorphisms] : Projective (X ⊗ P) :=
  (tensorLeftAdjunction (ᘁX) X).map_projective P ‹_›

/-- The tensor product `I ⊗ X` of an injective object `I` with an object `X` having a left dual
is injective, as soon as tensoring on the right with `ᘁX` preserves monomorphisms; this holds in
any rigid monoidal category. -/
theorem injective_tensorObj_left (I X : C) [Injective I] [HasLeftDual X]
    [(tensorRight (ᘁX)).PreservesMonomorphisms] : Injective (I ⊗ X) :=
  (tensorRightAdjunction (ᘁX) X).map_injective I ‹_›

/-- The tensor product `X ⊗ I` of an object `X` having a right dual with an injective object `I`
is injective, as soon as tensoring on the left with `Xᘁ` preserves monomorphisms; this holds in
any rigid monoidal category. -/
theorem injective_tensorObj_right (X I : C) [Injective I] [HasRightDual X]
    [(tensorLeft Xᘁ).PreservesMonomorphisms] : Injective (X ⊗ I) :=
  (tensorLeftAdjunction X Xᘁ).map_injective I ‹_›

end TensorIdeal

end TauCeti

namespace CategoryTheory.ObjectProperty.FullSubcategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Tensoring a projective object on the left with a left-dualizable object preserves
projectivity if tensoring on the left with the dual preserves epimorphisms. -/
abbrev tensorWithProjectiveLeft (P : (isProjective C).FullSubcategory) (X : C)
    [HasLeftDual X] [(tensorLeft (ᘁX)).PreservesEpimorphisms] :
    (isProjective C).FullSubcategory :=
  ⟨X ⊗ P.obj, by
    let : Projective P.obj := P.property
    exact TauCeti.projective_tensorObj_right X P.obj⟩

/-- Tensoring a projective object on the right with a right-dualizable object preserves
projectivity if tensoring on the right with the dual preserves epimorphisms. -/
abbrev tensorWithProjectiveRight (P : (isProjective C).FullSubcategory) (X : C)
    [HasRightDual X] [(tensorRight Xᘁ).PreservesEpimorphisms] :
    (isProjective C).FullSubcategory :=
  ⟨P.obj ⊗ X, by
    let : Projective P.obj := P.property
    exact TauCeti.projective_tensorObj_left P.obj X⟩

variable [Preadditive C] [Balanced C] [MonoidalPreadditive C] [RigidCategory C]

/-- Tensoring a short exact sequence on the right by a projective gives a splitting. -/
noncomputable def splitTensorRight
    (P : (isProjective C).FullSubcategory) {S : ShortComplex C} (hS : S.ShortExact) :
    (S.map (tensorRight P.obj)).Splitting := by
  let : Projective (S.map (tensorRight P.obj)).X₃ := (P.tensorWithProjectiveLeft S.X₃).property
  exact (hS.map_of_exact (tensorRight P.obj)).splittingOfProjective

/-- Tensoring a short exact sequence on the left by a projective gives a splitting. -/
noncomputable def splitTensorLeft
    (P : (isProjective C).FullSubcategory) {S : ShortComplex C} (hS : S.ShortExact) :
    (S.map (tensorLeft P.obj)).Splitting := by
  let : Projective (S.map (tensorLeft P.obj)).X₃ := (P.tensorWithProjectiveRight S.X₃).property
  exact (hS.map_of_exact (tensorLeft P.obj)).splittingOfProjective

end CategoryTheory.ObjectProperty.FullSubcategory

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Duality

variable [RigidCategory C]

/-- In a rigid monoidal category, the right dual `Xᘁ` is projective if and only if `X` is
injective. -/
theorem projective_rightDual_iff (X : C) : Projective Xᘁ ↔ Injective X := by
  simpa [rightDualFunctor_obj] using Injective.projective_iff_injective_op.trans
    (((rightDualFunctor C).asEquivalence.trans (unmopEquiv Cᵒᵖ)).map_injective_iff X)

/-- In a rigid monoidal category, the right dual `Xᘁ` is injective if and only if `X` is
projective. -/
theorem injective_rightDual_iff (X : C) : Injective Xᘁ ↔ Projective X := by
  simpa [rightDualFunctor_obj] using Injective.injective_iff_projective_op.trans
    (((rightDualFunctor C).asEquivalence.trans (unmopEquiv Cᵒᵖ)).map_projective_iff X)

/-- In a rigid monoidal category, the left dual `ᘁX` is projective if and only if `X` is
injective. -/
theorem projective_leftDual_iff (X : C) : Projective (ᘁX) ↔ Injective X := by
  simpa [leftDualFunctor_obj] using Injective.projective_iff_injective_op.trans
    (((leftDualFunctor C).asEquivalence.trans (unmopEquiv Cᵒᵖ)).map_injective_iff X)

/-- In a rigid monoidal category, the left dual `ᘁX` is injective if and only if `X` is
projective. -/
theorem injective_leftDual_iff (X : C) : Injective (ᘁX) ↔ Projective X := by
  simpa [leftDualFunctor_obj] using Injective.injective_iff_projective_op.trans
    (((leftDualFunctor C).asEquivalence.trans (unmopEquiv Cᵒᵖ)).map_projective_iff X)

end Duality

section EmbeddingIntoProjective

variable [∀ X : C, (tensorLeft X).PreservesEpimorphisms]

/-- If an object `P` maps epimorphically onto the unit and tensoring on the left with any object
preserves epimorphisms, then tensoring on the right with `P` is faithful. -/
theorem faithful_tensorRight_of_epi {P : C} (p : P ⟶ 𝟙_ C) [Epi p] : (tensorRight P).Faithful where
  map_injective {X Y} f g h := by
    have hX : Epi (X ◁ p) := (tensorLeft X).map_epi p
    have hfg : f ▷ 𝟙_ C = g ▷ 𝟙_ C := by
      rw [← cancel_epi (X ◁ p), whisker_exchange, whisker_exchange]
      simp only [Functor.flip_obj_map, curriedTensor_map_app] at h
      exact congrArg (· ≫ Y ◁ p) h
    simpa using hfg

/-- If an object `P` with a right dual maps epimorphically onto the unit and tensoring on the
left with any object preserves epimorphisms, then the unit `X ⟶ (X ⊗ P) ⊗ Pᘁ` of the adjunction
`tensorRight P ⊣ tensorRight Pᘁ` is a monomorphism. -/
theorem mono_tensorRightAdjunction_unit_app {P : C} [HasRightDual P] (p : P ⟶ 𝟙_ C) [Epi p]
    (X : C) : Mono ((tensorRightAdjunction P Pᘁ).unit.app X) :=
  have := faithful_tensorRight_of_epi p
  inferInstance

end EmbeddingIntoProjective

namespace RigidCategory

variable [RigidCategory C] [EnoughProjectives C]

/-- In a rigid monoidal category with enough projectives, every object `X` embeds into a projective
object, namely `(X ⊗ P) ⊗ Pᘁ` for a projective object `P` mapping onto the unit. -/
theorem exists_mono_projective (X : C) : ∃ (Q : C) (f : X ⟶ Q), Projective Q ∧ Mono f := by
  have : Projective (X ⊗ Projective.over (𝟙_ C)) := projective_tensorObj_right _ _
  exact ⟨_, _, projective_tensorObj_left (X ⊗ Projective.over (𝟙_ C)) _,
    mono_tensorRightAdjunction_unit_app (Projective.π (𝟙_ C)) X⟩

/-- In a rigid monoidal category with enough projectives, every injective object is projective:
it is a retract of a projective object into which it embeds. -/
theorem projective_of_injective (I : C) [Injective I] : Projective I := by
  obtain ⟨Q, f, _, _⟩ := exists_mono_projective I
  exact Retract.projective ⟨f, Injective.factorThru (𝟙 I) f, Injective.comp_factorThru (𝟙 I) f⟩

/-- In a rigid monoidal category with enough projectives, every projective object is injective:
its right dual is injective, hence projective, so the object itself is injective. -/
theorem injective_of_projective (P : C) [Projective P] : Injective P := by
  have : Injective Pᘁ := (injective_rightDual_iff P).2 ‹_›
  exact (projective_rightDual_iff P).1 (projective_of_injective Pᘁ)

/-- A rigid monoidal category with enough projectives is quasi-Frobenius: an object is projective
if and only if it is injective. -/
theorem projective_iff_injective (X : C) : Projective X ↔ Injective X :=
  ⟨fun _ ↦ injective_of_projective X, fun _ ↦ projective_of_injective X⟩

/-- A rigid monoidal category with enough projectives has enough injectives, since every object
embeds into a projective, hence injective, object. -/
instance enoughInjectives_of_enoughProjectives : EnoughInjectives C where
  presentation X := by
    obtain ⟨Q, f, _, _⟩ := exists_mono_projective X
    exact ⟨⟨Q, injective_of_projective Q, f, inferInstance⟩⟩

end RigidCategory

end TauCeti
