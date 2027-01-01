/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Exact.Monoidal
public import TauCeti.CategoryTheory.Filtration.FiniteFlag.Closure
import TauCeti.CategoryTheory.Monoidal.Preadditive.OfAdditive

/-!
# Finite filtrations under exact functors, dualities and tensor products

Let `E` be an exact structure and `P` a property of objects. This file shows that the objects with a
finite filtration for `E` whose factors satisfy `P` (`TauCeti.ExactStructure.hasFiniteFlag`) are
compatible with conflation-exact functors, with conflation-exact contravariant functors, and with
tensor products that are biexact for `E`. Each statement is also given for abelian categories, where
the hypothesis is that the functors preserve finite limits and finite colimits.

A covariant functor need not be exact on all conflations: it is enough that it preserves those whose
last term satisfies `P`. For example, tensoring with an arbitrary module preserves the short exact
sequences whose last term is flat.

The results state only that a filtration with factors in the given class exists. They do not
describe its individual factors or their order. (In the proofs for the opposite category, the
filtration is built from the other end, so the order of the factors is reversed there.)

For example, for finite-dimensional representations of a split reductive group over a field, duality
exchanges the filtrations by Weyl modules and those by dual Weyl modules, and a tensor product of
filtered modules is filtered as soon as the tensor products of the factors are.

## Main results

* `TauCeti.ExactStructure.hasFiniteFlag.map_of_conflation`: images under a functor that preserves
  the conflations whose last term satisfies `P`.
* `TauCeti.ExactStructure.hasFiniteFlag.map`: images under a conflation-exact functor.
* `TauCeti.ExactStructure.hasFiniteFlag_op_iff` and
  `TauCeti.ExactStructure.hasFiniteFlag_ofObj_op_iff`: filtrations in the opposite category.
* `TauCeti.ExactStructure.hasFiniteFlag.unop_map`: images under a conflation-exact contravariant
  functor.
* `TauCeti.ExactStructure.hasFiniteFlag.tensor`: tensor products.
* `TauCeti.ExactStructure.hasFiniteFlag.map_abelian_of_shortExact`,
  `TauCeti.ExactStructure.hasFiniteFlag.map_abelian`,
  `TauCeti.ExactStructure.hasFiniteFlag.unop_map_abelian`,
  `TauCeti.ExactStructure.hasFiniteFlag_abelian_op_iff`,
  `TauCeti.ExactStructure.hasFiniteFlag_abelian_ofObj_op_iff`,
  `TauCeti.ExactStructure.hasFiniteFlag.tensor_abelian`: the case of abelian categories.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TauCeti.ExactStructure

section Exact

variable {C D : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [Category* D] [Preadditive D] [HasZeroObject D] [HasBinaryBiproducts D]
  {E : ExactStructure C} {E' : ExactStructure D}

/-- A functor that preserves the conflations whose last term is in `P` maps an object with a finite
filtration with factors in `P` to an object with a finite filtration with factors in `Q`, if it maps
`P` to `Q`. See `hasFiniteFlag.map` for conflation-exact functors. -/
theorem hasFiniteFlag.map_of_conflation {F : C ⥤ D} [F.PreservesZeroMorphisms]
    {P : ObjectProperty C} {Q : ObjectProperty D}
    (hF : ∀ S : ShortComplex C, E.Conflation S → P S.X₃ → E'.Conflation (S.map F))
    (h : P ≤ Q.inverseImage F) {M : C} (hM : E.hasFiniteFlag P M) :
    E'.hasFiniteFlag Q (F.obj M) :=
  hM.induction_on (motive := fun X ↦ E'.hasFiniteFlag Q (F.obj X))
    (fun hZ ↦ ObjectProperty.prop_of_isZero _ (F.map_isZero hZ))
    fun hS h₁ h₃ ↦ (E'.isExtensionClosed_hasFiniteFlag Q).prop_X₂ (hF _ hS h₃) h₁
      (E'.le_hasFiniteFlag Q _ (h _ h₃))

/-- A conflation-exact functor maps an object with a finite filtration with factors in `P` to an
object with a finite filtration with factors in `Q`, if it maps `P` to `Q`. -/
theorem hasFiniteFlag.map {F : C ⥤ D} [F.Additive] (hF : E.IsConflationExact E' F)
    {P : ObjectProperty C} {Q : ObjectProperty D} (h : P ≤ Q.inverseImage F) {M : C}
    (hM : E.hasFiniteFlag P M) : E'.hasFiniteFlag Q (F.obj M) :=
  hM.map_of_conflation (fun _ hS _ ↦ hF.map_conflation hS) h

/-- An object of the opposite category has a finite filtration with factors in `P.op` if and only if
the underlying object has a finite filtration with factors in `P`. -/
@[simp]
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

/-- An object of `Cᵒᵖ` has a finite filtration for `E.op` whose factors are opposites of the `Θ(i)`
if and only if the underlying object has a finite filtration for `E` with factors `Θ(i)`. -/
@[simp]
theorem hasFiniteFlag_ofObj_op_iff {ι : Type*} {Θ : ι → C} {X : Cᵒᵖ} :
    E.op.hasFiniteFlag (ObjectProperty.ofObj fun i => Opposite.op (Θ i)).isoClosure X ↔
      E.hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X.unop := by
  rw [← ObjectProperty.op_ofObj, ← ObjectProperty.op_isoClosure, hasFiniteFlag_op_iff]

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

/-- A functor that preserves the short exact sequences whose last term is in `P` maps an object with
a finite filtration with factors in `P` to an object with a finite filtration with factors in `Q`,
if it maps `P` to `Q`. See `hasFiniteFlag.map_abelian` for exact functors. -/
theorem hasFiniteFlag.map_abelian_of_shortExact {P : ObjectProperty C} {Q : ObjectProperty D}
    {M : C} (hM : (abelian C).hasFiniteFlag P M) (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (hF : ∀ S : ShortComplex C, S.ShortExact → P S.X₃ → (S.map F).ShortExact)
    (h : P ≤ Q.inverseImage F) : (abelian D).hasFiniteFlag Q (F.obj M) :=
  hM.map_of_conflation (fun S hS h₃ ↦
    (abelian_conflation _).mpr (hF S ((abelian_conflation S).mp hS) h₃)) h

/-- An exact functor maps an object with a finite filtration with factors in `P` to an object with a
finite filtration with factors in `Q`, if it maps `P` to `Q`. -/
theorem hasFiniteFlag.map_abelian {P : ObjectProperty C} {Q : ObjectProperty D} {M : C}
    (hM : (abelian C).hasFiniteFlag P M) (F : C ⥤ D) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (h : P ≤ Q.inverseImage F) :
    (abelian D).hasFiniteFlag Q (F.obj M) :=
  have := F.additive_of_preserves_binary_products
  hM.map (isConflationExact_abelian F) h

/-- An exact contravariant functor maps an object with a finite filtration with factors in `P` to an
object with a finite filtration with factors in `Q`, if it maps `P` to `Q`. -/
theorem hasFiniteFlag.unop_map_abelian {P : ObjectProperty C} {Q : ObjectProperty D} {M : C}
    (hM : (abelian C).hasFiniteFlag P M) (F : C ⥤ Dᵒᵖ) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] (h : ∀ X, P X → Q (F.obj X).unop) :
    (abelian D).hasFiniteFlag Q (F.obj M).unop :=
  have := F.additive_of_preserves_binary_products
  hM.unop_map (by rw [op_abelian]; exact isConflationExact_abelian F) h

/-- An object of the opposite of an abelian category has a finite filtration with factors in `P.op`
if and only if the underlying object has a finite filtration with factors in `P`. -/
@[simp]
theorem hasFiniteFlag_abelian_op_iff {P : ObjectProperty C} {X : Cᵒᵖ} :
    (abelian Cᵒᵖ).hasFiniteFlag P.op X ↔ (abelian C).hasFiniteFlag P X.unop := by
  rw [← op_abelian, hasFiniteFlag_op_iff]

/-- An object of the opposite of an abelian category has a finite filtration whose factors are
opposites of the `Θ(i)` if and only if the underlying object has a finite filtration with factors
`Θ(i)`. -/
@[simp]
theorem hasFiniteFlag_abelian_ofObj_op_iff {ι : Type*} {Θ : ι → C} {X : Cᵒᵖ} :
    (abelian Cᵒᵖ).hasFiniteFlag (ObjectProperty.ofObj fun i => Opposite.op (Θ i)).isoClosure X ↔
      (abelian C).hasFiniteFlag (ObjectProperty.ofObj Θ).isoClosure X.unop := by
  rw [← op_abelian, hasFiniteFlag_ofObj_op_iff]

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
  have := monoidalPreadditive_of_additive C
  have : (abelian C).IsMonoidal :=
    ⟨fun X => isConflationExact_abelian (tensorLeft X),
      fun X => isConflationExact_abelian (tensorRight X)⟩
  exact hM.tensor h hN

end Abelian

end TauCeti.ExactStructure
