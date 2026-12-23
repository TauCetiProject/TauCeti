/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import TauCeti.CategoryTheory.Monoidal.ZeroMorphisms

/-!
# Tensor-nilpotent morphisms

Let `f : I ⟶ J` be a morphism of a monoidal category with zero morphisms. It is tensor-nilpotent on
an object `X` if `X ◁ f^{⊗n} = 0` for some `n`, where `f^{⊗n} : I^{⊗n} ⟶ J^{⊗n}` is the tensor power
`TauCeti.tensorPowMap f n`. This file defines the class of these objects `X`. The class is closed
under retracts, and it contains the unit if and only if some tensor power of `f` is zero.

## Main definitions

* `Quiver.Hom.isTensorNilpotentOn`: the objects on which a morphism is tensor-nilpotent.

## Main results

* `Quiver.Hom.isTensorNilpotentOn_unit_iff`: the criterion for the unit.
* `Quiver.Hom.isStableUnderRetracts_isTensorNilpotentOn`: closure under retracts.

## References

* A. Mathew, *The Galois group of a stable homotopy theory*, Adv. Math. 291 (2016),
  Proposition 3.27, for the fibre of the unit of an algebra.
-/

public section

open CategoryTheory MonoidalCategory Limits TauCeti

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
    ⟨n, by simpa using comp_whiskerRight_comp_whiskerLeft_eq_zero r.i r.r hn⟩

end Quiver.Hom
