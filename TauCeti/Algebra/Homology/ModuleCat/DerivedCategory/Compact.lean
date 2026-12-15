/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Generator
public import TauCeti.CategoryTheory.Preadditive.Compact

import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# Compact regular stalks in derived categories of modules

The regular module in any single degree is compact in the unbounded derived category of modules.
Over the integers, a countable coproduct of copies of the regular stalk is noncompact.
-/

public section

open CategoryTheory Limits ZeroObject DerivedCategory
open scoped DirectSum

namespace TauCeti

universe u

/-- The regular module placed in a single degree is compact for coproducts in the derived
category of modules with the same morphism universe. -/
theorem isCompactForCoproducts_singleFunctor_obj_ring (R : Type u) [Ring R]
    [HasDerivedCategory.{u} (ModuleCat.{u} R)] (n : ℤ) :
    IsCompactForCoproducts ((singleFunctor (ModuleCat R) n).obj (ModuleCat.of R R)) :=
  (isCompactForCoproducts_iff_preservesColimitsOfShape _).2 fun _ ↦ inferInstance

end TauCeti

section Integers

open TauCeti

private abbrev DerivedInt := DerivedCategory (ModuleCat.{0} ℤ)

private noncomputable abbrev intStalk : DerivedInt :=
  (singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)

example : IsCompactForCoproducts (0 : DerivedInt) :=
  isCompactForCoproducts_zero

example {J : Type} (X : J → DerivedInt) :
    Subsingleton (⨁ j, ((0 : DerivedInt) ⟶ X j)) ∧ Subsingleton ((0 : DerivedInt) ⟶ ∐ X) := by
  have (Y : DerivedInt) : Subsingleton ((0 : DerivedInt) ⟶ Y) :=
    ⟨fun f g ↦ (isZero_zero DerivedInt).eq_of_src f g⟩
  exact ⟨inferInstance, inferInstance⟩

example : IsCompactForCoproducts intStalk :=
  isCompactForCoproducts_singleFunctor_obj_ring ℤ 0

example : Nonempty ((⨁ _ : ℕ, ℤ) ≃+ (intStalk ⟶ ∐ fun _ : ℕ ↦ intStalk)) := by
  let e := ((derivedModuleCatPreadditiveCoyonedaRingIso ℤ 0).app intStalk).addCommGroupIsoToAddEquiv
  let e₀ := ((forget₂ (ModuleCat ℤ) AddCommGrpCat).mapIso
    ((singleFunctorCompHomologyFunctorIso (ModuleCat ℤ) 0).app
      (ModuleCat.of ℤ ℤ))).addCommGroupIsoToAddEquiv
  exact ⟨(DFinsupp.mapRange.addEquiv fun _ : ℕ ↦ (e.trans e₀).symm).trans
    ((isCompactForCoproducts_singleFunctor_obj_ring ℤ 0).coprodComparisonAddEquiv
      (fun _ : ℕ ↦ intStalk))⟩

example : ¬ IsCompactForCoproducts (∐ fun _ : ℕ ↦ intStalk) := by
  have h : ¬ IsZero intStalk := fun hZ ↦
    not_subsingleton ℤ (ModuleCat.subsingleton_of_isZero
      (IsZero.of_full_of_faithful_of_isZero
        (singleFunctor (ModuleCat ℤ) 0) (ModuleCat.of ℤ ℤ) hZ))
  apply not_isCompactForCoproducts_coproduct
  simpa [h] using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)

end Integers
