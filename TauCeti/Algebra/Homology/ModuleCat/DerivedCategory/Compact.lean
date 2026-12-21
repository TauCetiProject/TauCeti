/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Generator
public import TauCeti.CategoryTheory.Preadditive.Compact.Basic

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Compact regular stalks in derived categories of modules

The regular module in any single degree is compact in the unbounded derived category of modules.
A finitely generated projective module is a direct summand of a finite free module, so placed in
any degree it is a direct summand of a finite coproduct of copies of the regular stalk, and is
compact as well (`ModuleCat.isCompactForCoproducts_singleFunctor_obj`).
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

namespace ModuleCat

open TauCeti

variable {A : Type u} [Ring A] [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- A finitely generated projective module placed in any degree is compact for coproducts in the
derived category of modules. -/
theorem isCompactForCoproducts_singleFunctor_obj (M : ModuleCat.{u} A) [Module.Finite A M]
    [Module.Projective A M] (n : ℤ) :
    IsCompactForCoproducts ((singleFunctor (ModuleCat A) n).obj M) := by
  -- `M` is a direct summand of a finite free module.
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' A M
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  let r : Retract M (ModuleCat.of A (Fin k → A)) :=
    ⟨ModuleCat.ofHom s, ModuleCat.ofHom f, by ext x; exact congr($hs x)⟩
  -- The finite free module is a finite coproduct of copies of `A`.
  let e : ModuleCat.of A (Fin k → A) ≅ ⨁ fun _ : Fin k ↦ ModuleCat.of A A :=
    (ModuleCat.biproductIsoPi fun _ : Fin k ↦ ModuleCat.of A A).symm
  let F := singleFunctor (ModuleCat A) n
  refine IsCompactForCoproducts.of_retract (r.map F) (IsCompactForCoproducts.of_iso ?_
    (F.mapIso e ≪≫ F.mapBiproduct _ ≪≫ biproduct.isoCoproduct _).symm)
  exact isCompactForCoproducts_sigma_of_finite _ fun _ ↦
    isCompactForCoproducts_singleFunctor_obj_ring A n

end ModuleCat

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
    ((isCompactForCoproducts_singleFunctor_obj_ring ℤ 0).sigmaComparisonAddEquiv
      (fun _ : ℕ ↦ intStalk))⟩

example : ¬ IsCompactForCoproducts (∐ fun _ : ℕ ↦ intStalk) := by
  have h : ¬ IsZero intStalk := fun hZ ↦
    not_subsingleton ℤ (ModuleCat.subsingleton_of_isZero
      (IsZero.of_full_of_faithful_of_isZero
        (singleFunctor (ModuleCat ℤ) 0) (ModuleCat.of ℤ ℤ) hZ))
  apply not_isCompactForCoproducts_sigma
  simpa [h] using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)

end Integers
