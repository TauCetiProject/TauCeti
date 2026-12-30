/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.CategoryTheory.Monoidal.ZeroMorphisms

/-!
# Tensor-nilpotent morphisms

Let `f : I ⟶ J` be a morphism of a monoidal category with zero morphisms. It is tensor-nilpotent on
an object `X` if `X ◁ f^{⊗n} = 0` for some `n`, where `f^{⊗n} : I^{⊗n} ⟶ J^{⊗n}` is the tensor power
`TauCeti.tensorPowMap f n`. This file defines the class of these objects `X`. The class is closed
under retracts and, if left tensoring preserves zero morphisms, under left tensoring.
It contains the unit if and only if some tensor power of `f` is zero. The positive tensor powers of
a zero morphism are zero, so the functors `X ↦ X^{⊗(n+1)}` preserve zero morphisms.

## Main definitions

* `Quiver.Hom.isTensorNilpotentOn`: the objects on which a morphism is tensor-nilpotent.

## Main results

* `TauCeti.zero_tensorPowMap_succ`: the positive tensor powers of a zero morphism.
* `Quiver.Hom.isTensorNilpotentOn_unit_iff`: the criterion for the unit.
* `Quiver.Hom.isStableUnderRetracts_isTensorNilpotentOn`: closure under retracts.
* `Quiver.Hom.isTensorNilpotentOn_tensor`: closure under left tensoring.

## References

* A. Mathew, *The Galois group of a stable homotopy theory*, Adv. Math. 291 (2016),
  Proposition 3.27, for the fibre of the unit of an algebra.
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti

/-- The positive tensor powers of a zero morphism are zero. -/
@[simp]
theorem TauCeti.zero_tensorPowMap_succ {C : Type*} [Category* C] [MonoidalCategory C]
    [HasZeroMorphisms C] (X Y : C) (n : ℕ) : tensorPowMap (0 : X ⟶ Y) (n + 1) = 0 := by
  induction n with
  | zero => simp [tensorPowMap_succ]
  | succ n ih => simp [tensorPowMap_succ _ (n + 1), ih]

/-- The positive tensor powers preserve zero morphisms. -/
instance {C : Type*} [Category* C] [MonoidalCategory C] [HasZeroMorphisms C] (n : ℕ) :
    (tensorPowFunctor C (n + 1)).PreservesZeroMorphisms :=
  -- `(tensorPowFunctor C (n + 1)).map` unfolds to `tensorPowMap · (n + 1)`.
  ⟨fun X Y ↦ zero_tensorPowMap_succ X Y n⟩

namespace Quiver.Hom

variable {C : Type*} [Category* C] [MonoidalCategory C] [HasZeroMorphisms C] {I J : C}

/-- The objects `X` on which a morphism `f : I ⟶ J` is tensor-nilpotent: `X ◁ f^{⊗n} = 0` for
some `n`. -/
def isTensorNilpotentOn (f : I ⟶ J) : ObjectProperty C :=
  fun X ↦ ∃ n : ℕ, X ◁ tensorPowMap f n = 0

/-- A morphism `f` is tensor-nilpotent on `X` if and only if `X ◁ f^{⊗n} = 0` for some `n`. -/
theorem isTensorNilpotentOn_iff {f : I ⟶ J} {X : C} :
    f.isTensorNilpotentOn X ↔ ∃ n : ℕ, X ◁ tensorPowMap f n = 0 :=
  Iff.rfl

/-- A morphism is tensor-nilpotent on the unit if and only if one of its tensor powers is zero. -/
@[simp]
theorem isTensorNilpotentOn_unit_iff {f : I ⟶ J} :
    f.isTensorNilpotentOn (𝟙_ C) ↔ ∃ n : ℕ, tensorPowMap f n = 0 :=
  isTensorNilpotentOn_iff.trans <| exists_congr fun n ↦
    ⟨fun h ↦ by simpa using ((λ_ _).inv ≫= h) =≫ (λ_ _).hom, fun h ↦ by simp [h]⟩

/-- The objects on which a morphism is tensor-nilpotent are closed under retracts. -/
instance isStableUnderRetracts_isTensorNilpotentOn (f : I ⟶ J) :
    f.isTensorNilpotentOn.IsStableUnderRetracts where
  of_retract r := fun ⟨n, hn⟩ ↦
    ⟨n, by simpa using r.i.comp_whiskerRight_comp_whiskerLeft_eq_zero r.r hn⟩

/-- If left tensoring preserves zero morphisms, a morphism that is tensor-nilpotent on `X` is
tensor-nilpotent on `Y ⊗ X`. -/
theorem isTensorNilpotentOn_tensor [∀ X : C, (tensorLeft X).PreservesZeroMorphisms] {f : I ⟶ J}
    (Y : C) {X : C} (hX : f.isTensorNilpotentOn X) : f.isTensorNilpotentOn (Y ⊗ X) := by
  obtain ⟨n, hn⟩ := isTensorNilpotentOn_iff.1 hX
  exact isTensorNilpotentOn_iff.2 ⟨n, tensor_whiskerLeft_eq_zero Y hn⟩

end Quiver.Hom
