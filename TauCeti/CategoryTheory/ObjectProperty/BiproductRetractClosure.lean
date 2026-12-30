/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import TauCeti.CategoryTheory.ObjectProperty.FiniteProducts.Retract
import Mathlib.Basic.Finite.Sigma
import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic
import TauCeti.CategoryTheory.ObjectProperty.Biproducts

/-!
# Retracts of finite biproducts of objects with a property

Let `P` be a property of objects of a category with zero morphisms and finite biproducts. Its
**biproduct-retract closure** `P.biproductRetractClosure` holds for the retracts of finite
biproducts of objects satisfying `P`: it is the retract closure (Mathlib's
`CategoryTheory.ObjectProperty.retractClosure`) of these biproducts. It is the smallest property of
objects that contains `P`, is stable under retracts and is closed under finite products.

The additive closure of an object (`TauCeti.additiveClosure`) and the retracts of finite biproducts
of its tensor powers (`TauCeti.tensorPowRetractHull`) are special cases.

## Main definitions

* `CategoryTheory.ObjectProperty.biproductRetractClosure`: the retracts of finite biproducts of
  objects satisfying `P`.

## Main results

* `CategoryTheory.ObjectProperty.biproductRetractClosure_iff_exists_finite`: the biproducts may be
  indexed by any finite type in `Type`.
* `CategoryTheory.ObjectProperty.biproductRetractClosure_le_iff`: if `Q` is stable under retracts
  and closed under finite products, then `P.biproductRetractClosure ≤ Q` exactly when `P ≤ Q`.
-/

public section

namespace CategoryTheory.ObjectProperty

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasFiniteBiproducts C]

/-- The **biproduct-retract closure** of a property `P` of objects: an object satisfies it when it
is a retract of a biproduct of finitely many objects satisfying `P`. -/
def biproductRetractClosure (P : ObjectProperty C) : ObjectProperty C :=
  (ofObj fun s : Σ n : ℕ, Fin n → Subtype P ↦ ⨁ fun j ↦ (s.2 j).val).retractClosure

variable (P : ObjectProperty C) {Q : ObjectProperty C}

/-- An object is in the biproduct-retract closure of `P` exactly when it is a retract of a
biproduct of objects satisfying `P`, indexed by `Fin n` for some `n`. -/
theorem biproductRetractClosure_iff {Y : C} : P.biproductRetractClosure Y ↔
    ∃ (n : ℕ) (W : Fin n → C), (∀ i, P (W i)) ∧ Nonempty (Retract Y (⨁ W)) :=
  ⟨fun ⟨_, ⟨n, W⟩, r⟩ ↦ ⟨n, fun j ↦ (W j).val, fun j ↦ (W j).property, r⟩,
    fun ⟨n, W, hW, r⟩ ↦ ⟨_, ⟨⟨n, fun j ↦ ⟨W j, hW j⟩⟩⟩, r⟩⟩

/-- An object is in the biproduct-retract closure of `P` exactly when it is a retract of a
biproduct of objects satisfying `P`, indexed by some finite type. -/
theorem biproductRetractClosure_iff_exists_finite {Y : C} : P.biproductRetractClosure Y ↔
    ∃ (ι : Type) (_ : Finite ι) (W : ι → C), (∀ i, P (W i)) ∧ Nonempty (Retract Y (⨁ W)) := by
  rw [biproductRetractClosure_iff]
  refine ⟨fun ⟨n, W, hW, r⟩ ↦ ⟨Fin n, inferInstance, W, hW, r⟩, fun ⟨ι, _, W, hW, ⟨r⟩⟩ ↦ ?_⟩
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨n, W ∘ e.symm, fun i ↦ hW _,
    ⟨r.trans (.ofIso (biproduct.whiskerEquiv e.symm fun _ ↦ .refl _).symm)⟩⟩

/-- An object satisfying `P` is in the biproduct-retract closure of `P`. -/
theorem le_biproductRetractClosure : P ≤ P.biproductRetractClosure := fun Y hY ↦
  (P.biproductRetractClosure_iff_exists_finite).2 ⟨Unit, inferInstance, fun _ ↦ Y, fun _ ↦ hY,
    ⟨.ofIso (biproductUniqueIso fun _ ↦ Y).symm⟩⟩

instance : P.biproductRetractClosure.IsStableUnderRetracts :=
  inferInstanceAs (retractClosure _).IsStableUnderRetracts

instance : P.biproductRetractClosure.IsClosedUnderFiniteProducts :=
  isClosedUnderFiniteProducts_of_prop_biproduct _ fun J _ Y hY ↦ by
    choose ι _ W hW r using fun j ↦ (P.biproductRetractClosure_iff_exists_finite).1 (hY j)
    exact (P.biproductRetractClosure_iff_exists_finite).2
      ⟨Σ j, ι j, inferInstance, fun p ↦ W p.1 p.2, fun p ↦ hW p.1 p.2,
        ⟨Retract.trans
          { i := biproduct.map fun j ↦ (r j).some.i, r := biproduct.map fun j ↦ (r j).some.r }
          (.ofIso (biproductBiproductIso (fun j ↦ ι j) W))⟩⟩

variable {P}

/-- **Universal property of the biproduct-retract closure.** If `Q` is stable under retracts and
closed under finite products, it contains the closure of `P` if and only if it contains `P`. -/
theorem biproductRetractClosure_le_iff [Q.IsStableUnderRetracts] [Q.IsClosedUnderFiniteProducts] :
    P.biproductRetractClosure ≤ Q ↔ P ≤ Q := by
  refine ⟨P.le_biproductRetractClosure.trans, fun h ↦ ?_⟩
  rw [biproductRetractClosure, retractClosure_le_iff, ofObj_le_iff]
  exact fun s ↦ Q.prop_biproduct_iff.2 fun j ↦ h _ (s.2 j).property

/-- The biproduct-retract closure is monotone. -/
theorem monotone_biproductRetractClosure (h : P ≤ Q) :
    P.biproductRetractClosure ≤ Q.biproductRetractClosure :=
  biproductRetractClosure_le_iff.2 (h.trans Q.le_biproductRetractClosure)

/-- A property that is stable under retracts and closed under finite products is equal to its
biproduct-retract closure. -/
theorem biproductRetractClosure_eq_self [P.IsStableUnderRetracts] [P.IsClosedUnderFiniteProducts] :
    P.biproductRetractClosure = P :=
  le_antisymm (biproductRetractClosure_le_iff.2 le_rfl) P.le_biproductRetractClosure

end CategoryTheory.ObjectProperty
