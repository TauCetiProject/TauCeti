/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Abelian
public import TauCeti.CategoryTheory.Exact.Monoidal
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure

/-!
# Finite filtrations under exact functors, dualities and tensor products

Let `E` be an exact structure and `P` a property of objects. This file shows that the objects with a
finite filtration for `E` whose factors satisfy `P` (`TauCeti.ExactStructure.hasFiniteFlag`) are
compatible with conflation-exact functors, with conflation-exact contravariant functors, and with
tensor products that are biexact for `E`. A contravariant functor reverses the order of the factors.
Each statement is also given for abelian categories, where the hypothesis is that the functors
preserve finite limits and finite colimits.

For example, for finite-dimensional representations of a split reductive group over a field, duality
exchanges the filtrations by Weyl modules and those by dual Weyl modules, and a tensor product of
filtered modules is filtered as soon as the tensor products of the factors are.

## Main results

* `TauCeti.ExactStructure.hasFiniteFlag.map`: images under a conflation-exact functor.
* `TauCeti.ExactStructure.hasFiniteFlag_op_iff`: filtrations in the opposite category.
* `TauCeti.ExactStructure.hasFiniteFlag.unop_map`: images under a conflation-exact contravariant
  functor.
* `TauCeti.ExactStructure.hasFiniteFlag.tensor`: tensor products.
* `TauCeti.ExactStructure.hasFiniteFlag.map_abelian`,
  `TauCeti.ExactStructure.hasFiniteFlag.unop_map_abelian`,
  `TauCeti.ExactStructure.hasFiniteFlag_abelian_op_iff`,
  `TauCeti.ExactStructure.hasFiniteFlag.abelian_op`,
  `TauCeti.ExactStructure.hasFiniteFlag.abelian_unop`,
  `TauCeti.ExactStructure.hasFiniteFlag.tensor_abelian`: the case of abelian categories.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TauCeti.ExactStructure

section Exact

variable {C D : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [Category* D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  {E : ExactStructure C} {E' : ExactStructure D}

/-- A conflation-exact functor maps an object with a finite filtration with factors in `P` to an
object with a finite filtration with factors in `Q`, if it maps `P` to `Q`. -/
theorem hasFiniteFlag.map {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {P : ObjectProperty C} {Q : ObjectProperty D} (h : P ≤ Q.inverseImage F) {M : C}
    (hM : E.hasFiniteFlag P M) : E'.hasFiniteFlag Q (F.obj M) := by
  refine hM.induction_on (motive := fun Z => E'.hasFiniteFlag Q (F.obj Z))
    (fun hZ => ObjectProperty.prop_of_isZero _ (F.map_isZero hZ)) fun hS ih h₃ => ?_
  exact (isExtensionClosed_hasFiniteFlag _ _).prop_X₂ (hF.map_conflation hS) ih
    (le_hasFiniteFlag _ _ _ (h _ h₃))

/-- An object of the opposite category has a finite filtration with factors in `P.op` if and only if
the underlying object has a finite filtration with factors in `P`. -/
theorem hasFiniteFlag_op_iff {P : ObjectProperty C} {X : Cᵒᵖ} :
    E.op.hasFiniteFlag P.op X ↔ E.hasFiniteFlag P X.unop := by
  constructor
  · intro hX
    refine hX.induction_on (motive := fun Z => E.hasFiniteFlag P Z.unop)
      (fun hZ => ObjectProperty.prop_of_isZero _ hZ.unop) fun {S} hS ih h₃ => ?_
    exact (isExtensionClosed_hasFiniteFlag _ _).prop_X₂ ((E.op_conflation S).mp hS)
      (le_hasFiniteFlag _ _ _ ((P.op_iff _).mp h₃)) ih
  · intro hX
    refine hX.induction_on (motive := fun Z => E.op.hasFiniteFlag P.op (Opposite.op Z))
      (fun hZ => ObjectProperty.prop_of_isZero _ hZ.op) fun {S} hS ih h₃ => ?_
    exact (isExtensionClosed_hasFiniteFlag _ _).prop_X₂ ((E.op_conflation_op_iff S).mpr hS)
      (le_hasFiniteFlag _ _ _ ((P.op_iff _).mpr h₃)) ih

/-- A conflation-exact contravariant functor maps an object with a finite filtration with factors in
`P` to an object with a finite filtration with factors in `Q`, if it maps `P` to `Q`. -/
theorem hasFiniteFlag.unop_map {F : C ⥤ Dᵒᵖ} [F.Additive] (hF : E.IsConflationExact E'.op F)
    {P : ObjectProperty C} {Q : ObjectProperty D} (h : ∀ X, P X → Q (F.obj X).unop) {M : C}
    (hM : E.hasFiniteFlag P M) : E'.hasFiniteFlag Q (F.obj M).unop :=
  hasFiniteFlag_op_iff.mp (hM.map hF (Q := Q.op) h)

/-- If `X ⊗ Y` has a finite filtration with factors in `R` for all `X` in `P` and `Y` in `Q`, then
so does `M ⊗ N` whenever `M` has a finite filtration with factors in `P` and `N` has one with
factors in `Q`. The tensor product is assumed to be biexact. -/
theorem hasFiniteFlag.tensor [MonoidalCategory C] [MonoidalPreadditive C] [E.IsMonoidal]
    {P Q R : ObjectProperty C} {M N : C} (h : ∀ X Y, P X → Q Y → E.hasFiniteFlag R (X ⊗ Y))
    (hM : E.hasFiniteFlag P M) (hN : E.hasFiniteFlag Q N) : E.hasFiniteFlag R (M ⊗ N) := by
  -- Filter first `X ⊗ N` for `X` in `P`, then `M ⊗ N`.
  have key (X : C) (hX : P X) : E.hasFiniteFlag R (X ⊗ N) := by
    rw [← hasFiniteFlag_hasFiniteFlag]
    exact hN.map (IsMonoidal.isConflationExact_tensorLeft X) fun Y hY => h X Y hX hY
  rw [← hasFiniteFlag_hasFiniteFlag]
  exact hM.map (IsMonoidal.isConflationExact_tensorRight N) key

end Exact

section Abelian

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D]

/-- An exact functor maps an object with a finite filtration with factors in `P` to an object with a
finite filtration with factors in `Q`, if it maps `P` to `Q`. -/
theorem hasFiniteFlag.map_abelian (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {P : ObjectProperty C} {Q : ObjectProperty D} (h : P ≤ Q.inverseImage F) {M : C}
    (hM : (abelian C).hasFiniteFlag P M) : (abelian D).hasFiniteFlag Q (F.obj M) :=
  have := F.additive_of_preserves_binary_products
  hM.map (isConflationExact_abelian F) h

/-- An exact contravariant functor maps an object with a finite filtration with factors in `P` to an
object with a finite filtration with factors in `Q`, if it maps `P` to `Q`. -/
theorem hasFiniteFlag.unop_map_abelian (F : C ⥤ Dᵒᵖ) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {P : ObjectProperty C} {Q : ObjectProperty D}
    (h : ∀ X, P X → Q (F.obj X).unop) {M : C} (hM : (abelian C).hasFiniteFlag P M) :
    (abelian D).hasFiniteFlag Q (F.obj M).unop :=
  have := F.additive_of_preserves_binary_products
  hM.unop_map (by rw [op_abelian]; exact isConflationExact_abelian F) h

section Op

/-- An object of the opposite of an abelian category has a finite filtration with factors in `P.op`
if and only if the underlying object has a finite filtration with factors in `P`. -/
theorem hasFiniteFlag_abelian_op_iff {P : ObjectProperty C} {X : Cᵒᵖ} :
    (abelian Cᵒᵖ).hasFiniteFlag P.op X ↔ (abelian C).hasFiniteFlag P X.unop := by
  rw [← op_abelian, hasFiniteFlag_op_iff]

variable {ι : Type*} {Θ : ι → C}

/-- A finite filtration in an abelian category gives one in the opposite category. -/
theorem hasFiniteFlag.abelian_op {X : C}
    (hX : (abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X) :
    (abelian Cᵒᵖ).hasFiniteFlag (ObjectProperty.ofObj fun i => Opposite.op (Θ i)).isoClosure
      (Opposite.op X) := by
  rw [← ObjectProperty.op_ofObj, ← ObjectProperty.op_isoClosure]
  exact hasFiniteFlag_abelian_op_iff.mpr hX

/-- A finite filtration in the opposite of an abelian category gives one in the category. -/
theorem hasFiniteFlag.abelian_unop {Y : Cᵒᵖ}
    (hY : (abelian Cᵒᵖ).hasFiniteFlag
      (ObjectProperty.ofObj fun i => Opposite.op (Θ i)).isoClosure Y) :
    (abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure Y.unop := by
  rw [← ObjectProperty.op_ofObj, ← ObjectProperty.op_isoClosure] at hY
  exact hasFiniteFlag_abelian_op_iff.mp hY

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
  have hl (X : C) : (tensorLeft X).Additive := Functor.additive_of_preserves_binary_products _
  have hr (X : C) : (tensorRight X).Additive := Functor.additive_of_preserves_binary_products _
  have : MonoidalPreadditive C :=
    { whiskerLeft_zero := fun {X Y Z} => (tensorLeft X).map_zero Y Z
      zero_whiskerRight := fun {X Y Z} => (tensorRight X).map_zero Y Z
      whiskerLeft_add := fun {X _ _} _ _ => (tensorLeft X).map_add
      add_whiskerRight := fun {X _ _} _ _ => (tensorRight X).map_add }
  have : (abelian C).IsMonoidal :=
    ⟨fun X => isConflationExact_abelian (tensorLeft X),
      fun X => isConflationExact_abelian (tensorRight X)⟩
  exact hM.tensor h hN

end Abelian

end TauCeti.ExactStructure
