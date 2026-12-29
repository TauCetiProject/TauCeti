/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor
public import TauCeti.CategoryTheory.Monoidal.TensorPow.MonoidalFunctor

/-!
# Tensor generators

An object `X` with a right dual `Xᘁ` in a monoidal category with finite biproducts
*tensor-generates* the category if every object is a quotient of a subobject of a finite
direct sum of tensor words

```text
X^{⊗ a} ⊗ (Xᘁ)^{⊗ b},
```

where a tensor power with exponent zero is the tensor unit (`TauCeti.tensorPow`). Equivalently,
every object is a subquotient of `P(X, Xᘁ)` for a polynomial `P` with natural coefficients in
two variables. For the representations of an affine group scheme over a field, this is the
categorical form of the coordinate algebra being finitely generated (Deligne–Milne,
Proposition 2.20(b)).

Tensor generation is weaker than generation under finite sums and subquotients alone: the
degree-one character of `𝔾ₘ` tensor-generates its representations, but its finite sums and
subquotients only contain representations of weight one.

A property of objects which is closed under tensor products, finite products, subobjects and
quotients, and which holds for the tensor unit, `X` and `Xᘁ`, therefore holds for every object
(`TauCeti.IsTensorGenerator.eq_top`).

Tensor generation is invariant under monoidal equivalences, which lets a criterion proved for
comodules be read on any category monoidally equivalent to them.

## Main declarations

* `TauCeti.IsTensorGenerator`: the object `X` tensor-generates with its right dual, unfolded by
  `TauCeti.isTensorGenerator_iff`.
* `TauCeti.IsTensorGenerator.eq_top`: a property of objects closed under the operations of the
  definition holds everywhere once it holds for the tensor unit, `X` and `Xᘁ`.
* `CategoryTheory.Equivalence.isTensorGenerator_obj_iff` and
  `CategoryTheory.Equivalence.exists_isTensorGenerator_iff`: tensor generators correspond under a
  monoidal equivalence.

## References

* P. Deligne and J. S. Milne, *Tannakian categories*, Proposition 2.20.
-/

public section

open CategoryTheory MonoidalCategory Limits

namespace TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [HasZeroMorphisms C]
  [HasFiniteBiproducts C]

/-- An object `X` with a right dual `Xᘁ` *tensor-generates* `C` if every object of `C` is a
quotient of a subobject of a finite direct sum of tensor words `X^{⊗ a} ⊗ (Xᘁ)^{⊗ b}`; a tensor
power with exponent zero is the tensor unit. -/
def IsTensorGenerator (X : C) [HasRightDual X] : Prop :=
  ∀ Y : C, ∃ (ι : Type) (_ : Finite ι) (a b : ι → ℕ) (Z : C)
    (i : Z ⟶ ⨁ fun j ↦ tensorPow X (a j) ⊗ tensorPow Xᘁ (b j)) (p : Z ⟶ Y), Mono i ∧ Epi p

/-- Unfolding `IsTensorGenerator`: every object is a quotient of a subobject of a finite direct
sum of tensor words in `X` and `Xᘁ`. -/
theorem isTensorGenerator_iff (X : C) [HasRightDual X] :
    IsTensorGenerator X ↔ ∀ Y : C, ∃ (ι : Type) (_ : Finite ι) (a b : ι → ℕ) (Z : C)
      (i : Z ⟶ ⨁ fun j ↦ tensorPow X (a j) ⊗ tensorPow Xᘁ (b j)) (p : Z ⟶ Y), Mono i ∧ Epi p :=
  Iff.rfl

/-- **Testing a property on a tensor generator.** Let `X` tensor-generate `C`. If a property of
objects is closed under tensor products, finite products, subobjects and quotients, contains the
unit, and holds for `X` and its right dual, then it holds for every object. -/
theorem IsTensorGenerator.eq_top {X : C} [HasRightDual X] (hX : IsTensorGenerator X)
    {P : ObjectProperty C} [P.IsMonoidal] [P.IsClosedUnderFiniteProducts]
    [P.IsClosedUnderSubobjects] [P.IsClosedUnderQuotients] (h : P X) (h' : P Xᘁ) : P = ⊤ := by
  have hpow {Y : C} (hY : P Y) (n : ℕ) : P (tensorPow Y n) := by
    induction n with
    | zero => exact P.prop_unit
    | succ n ih => exact ObjectProperty.prop_tensor hY ih
  refine top_le_iff.1 fun Y _ ↦ ?_
  obtain ⟨ι, _, a, b, Z, i, p, _, _⟩ := (isTensorGenerator_iff X).1 hX Y
  exact P.prop_of_epi p <| P.prop_of_mono i <| P.prop_of_isLimit_fan (biproduct.isLimit _)
    fun j ↦ ObjectProperty.prop_tensor (hpow h (a j)) (hpow h' (b j))

end TauCeti

namespace CategoryTheory.Equivalence

open TauCeti

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (E : C ≌ D) [E.functor.Monoidal]

variable [HasZeroMorphisms C] [HasFiniteBiproducts C] [HasZeroMorphisms D] [HasFiniteBiproducts D]

/-- A monoidal equivalence sends a finite direct sum of tensor words `X^{⊗ a} ⊗ (Xᘁ)^{⊗ b}` to
the direct sum of the corresponding tensor words in the image of `X` and its right dual. -/
private noncomputable def functorObjBiproductTensorWordIso (X : C) [HasRightDual X]
    [HasRightDual (E.functor.obj X)] {ι : Type} [Finite ι] (a b : ι → ℕ) :
    E.functor.obj (⨁ fun j ↦ tensorPow X (a j) ⊗ tensorPow Xᘁ (b j)) ≅
      ⨁ fun j ↦ tensorPow (E.functor.obj X) (a j) ⊗ tensorPow (E.functor.obj X)ᘁ (b j) :=
  E.functor.mapBiproduct _ ≪≫
    biproduct.mapIso (fun j ↦ (Functor.Monoidal.μIso E.functor _ _).symm ≪≫
      (E.functor.mapTensorPowIso X (a j) ⊗ᵢ
        (E.functor.mapTensorPowIso Xᘁ (b j) ≪≫
          tensorPowMapIso (E.functor.mapRightDualIso X) (b j))))

/-- **Tensor generators under a monoidal equivalence.** An object tensor-generates with its
right dual exactly when its image under a monoidal equivalence does. -/
@[simp]
theorem isTensorGenerator_obj_iff (X : C) [HasRightDual X]
    [HasRightDual (E.functor.obj X)] :
    IsTensorGenerator (E.functor.obj X) ↔ IsTensorGenerator X := by
  constructor
  · intro h Y
    obtain ⟨ι, _, a, b, Z, i, p, _, _⟩ := h (E.functor.obj Y)
    exact ⟨ι, inferInstance, a, b, E.inverse.obj Z,
      E.inverse.map (i ≫ (E.functorObjBiproductTensorWordIso X a b).inv) ≫ E.unitInv.app _,
      E.inverse.map p ≫ E.unitInv.app Y, inferInstance, inferInstance⟩
  · intro h Y
    obtain ⟨ι, _, a, b, Z, i, p, _, _⟩ := h (E.inverse.obj Y)
    exact ⟨ι, inferInstance, a, b, E.functor.obj Z,
      E.functor.map i ≫ (E.functorObjBiproductTensorWordIso X a b).hom,
      E.functor.map p ≫ E.counit.app Y, inferInstance, inferInstance⟩

include E in
/-- A category with right duals has a tensor generator exactly when a monoidally equivalent one
has. -/
theorem exists_isTensorGenerator_iff [RightRigidCategory C] [RightRigidCategory D] :
    (∃ Y : D, IsTensorGenerator Y) ↔ ∃ X : C, IsTensorGenerator X := by
  let := E.inverseMonoidal
  exact ⟨fun ⟨Y, hY⟩ ↦ ⟨E.inverse.obj Y, (E.symm.isTensorGenerator_obj_iff Y).2 hY⟩,
    fun ⟨X, hX⟩ ↦ ⟨E.functor.obj X, (E.isTensorGenerator_obj_iff X).2 hX⟩⟩

end CategoryTheory.Equivalence
