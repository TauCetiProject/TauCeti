/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-!
# Finite filtrations under exact functors, dualities and tensor products

Let `P` be a property of the objects of an abelian category. This file shows that the objects with a
finite filtration whose factors satisfy `P` (`TauCeti.ExactStructure.hasFiniteFlag`) are compatible
with exact functors, with exact contravariant functors, and with tensor products that are exact in
both variables. A contravariant functor reverses the order of the factors.

For example, for finite-dimensional representations of a reductive group, duality exchanges the
filtrations by Weyl modules and those by dual Weyl modules, and a tensor product of filtered modules
is filtered as soon as the tensor products of the factors are.

## Main results

* `TauCeti.ExactStructure.hasFiniteFlag.map_abelian`: images under an exact functor.
* `TauCeti.ExactStructure.hasFiniteFlag.unop_map_abelian`: images under an exact contravariant
  functor.
* `TauCeti.ExactStructure.hasFiniteFlag.abelian_op`,
  `TauCeti.ExactStructure.hasFiniteFlag.abelian_unop`: filtrations in the opposite category.
* `TauCeti.ExactStructure.hasFiniteFlag.tensor_abelian`: tensor products.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TauCeti.ExactStructure

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]

/-- An exact functor maps an object with a finite filtration with factors in `P` to an object with a
finite filtration with factors in `Q`, if it maps `P` to `Q`. -/
theorem hasFiniteFlag.map_abelian (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {P : ObjectProperty C} {Q : ObjectProperty D} (h : P ≤ Q.inverseImage F) {M : C}
    (hM : (abelian C).hasFiniteFlag P M) : (abelian D).hasFiniteFlag Q (F.obj M) := by
  refine hM.induction_on (motive := fun Z => (abelian D).hasFiniteFlag Q (F.obj Z))
    (fun hZ => ObjectProperty.prop_of_isZero _ (F.map_isZero hZ)) fun hS ih h₃ => ?_
  exact (isExtensionClosed_hasFiniteFlag _ _).prop_X₂
    ((abelian_conflation _).mpr (((abelian_conflation _).mp hS).map_of_exact F)) ih
    (le_hasFiniteFlag _ _ _ (h _ h₃))

/-- An exact contravariant functor maps an object with a finite filtration with factors in `P` to an
object with a finite filtration with factors in `Q`, if it maps `P` to `Q`. -/
theorem hasFiniteFlag.unop_map_abelian (F : C ⥤ Dᵒᵖ) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {P : ObjectProperty C} {Q : ObjectProperty D}
    (h : ∀ X, P X → Q (F.obj X).unop) {M : C} (hM : (abelian C).hasFiniteFlag P M) :
    (abelian D).hasFiniteFlag Q (F.obj M).unop := by
  refine hM.induction_on (motive := fun Z => (abelian D).hasFiniteFlag Q (F.obj Z).unop)
    (fun hZ => ObjectProperty.prop_of_isZero _ (F.map_isZero hZ).unop) fun hS ih h₃ => ?_
  exact (isExtensionClosed_hasFiniteFlag _ _).prop_X₂
    ((abelian_conflation _).mpr (((abelian_conflation _).mp hS).map_of_exact F).unop)
    (le_hasFiniteFlag _ _ _ (h _ h₃)) ih

section Op

variable {ι : Type*} {Θ : ι → C}

/-- A finite filtration in an abelian category gives one in the opposite category. -/
theorem hasFiniteFlag.abelian_op {X : C}
    (hX : (abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) :
    (abelian Cᵒᵖ).hasFiniteFlag (ObjectProperty.ofObj fun i => Opposite.op (Θ i)).isoClosure
      (Opposite.op X) := by
  refine hX.induction_on (motive := fun Z => (abelian Cᵒᵖ).hasFiniteFlag
    (ObjectProperty.ofObj fun i => Opposite.op (Θ i)).isoClosure (Opposite.op Z))
    (fun hZ => ObjectProperty.prop_of_isZero _ hZ.op) ?_
  rintro S hS ih ⟨_, ⟨i⟩, ⟨e⟩⟩
  exact (isExtensionClosed_hasFiniteFlag _ _).prop_X₂ ((abelian_conflation_op_iff S).mpr hS)
    (le_hasFiniteFlag _ _ _ ⟨_, ⟨i⟩, ⟨e.symm.op⟩⟩) ih

/-- A finite filtration in the opposite of an abelian category gives one in the category. -/
theorem hasFiniteFlag.abelian_unop {Y : Cᵒᵖ}
    (hY : (abelian Cᵒᵖ).hasFiniteFlag
      (ObjectProperty.ofObj fun i => Opposite.op (Θ i)).isoClosure Y) :
    (abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure Y.unop := by
  refine hY.induction_on (motive := fun Z => (abelian C).hasFiniteFlag
    (ObjectProperty.ofObj Θ).isoClosure Z.unop)
    (fun hZ => ObjectProperty.prop_of_isZero _ hZ.unop) ?_
  rintro S hS ih ⟨_, ⟨i⟩, ⟨e⟩⟩
  exact (isExtensionClosed_hasFiniteFlag _ _).prop_X₂ ((abelian_conflation_unop_iff S).mpr hS)
    (le_hasFiniteFlag _ _ _ ⟨_, ⟨i⟩, ⟨e.symm.unop⟩⟩) ih

end Op

/-- If `X ⊗ Y` has a finite filtration with factors in `R` for all `X` in `P` and `Y` in `Q`, then
so does `M ⊗ N` whenever `M` has a finite filtration with factors in `P` and `N` has one with
factors in `Q`. The tensor product is assumed to be exact in both variables. -/
theorem hasFiniteFlag.tensor_abelian [MonoidalCategory C]
    [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
    [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
    [∀ X : C, PreservesFiniteLimits (tensorRight X)]
    [∀ X : C, PreservesFiniteColimits (tensorRight X)]
    {P Q R : ObjectProperty C} {M N : C}
    (h : ∀ X Y, P X → Q Y → (abelian C).hasFiniteFlag R (X ⊗ Y))
    (hM : (abelian C).hasFiniteFlag P M) (hN : (abelian C).hasFiniteFlag Q N) :
    (abelian C).hasFiniteFlag R (M ⊗ N) := by
  -- Filter first `X ⊗ N` for `X` in `P`, then `M ⊗ N`.
  have key (X : C) (hX : P X) : (abelian C).hasFiniteFlag R (X ⊗ N) := by
    rw [← hasFiniteFlag_hasFiniteFlag]
    exact hN.map_abelian (tensorLeft X) fun Y hY => h X Y hX hY
  rw [← hasFiniteFlag_hasFiniteFlag]
  exact hM.map_abelian (tensorRight N) key

end TauCeti.ExactStructure
