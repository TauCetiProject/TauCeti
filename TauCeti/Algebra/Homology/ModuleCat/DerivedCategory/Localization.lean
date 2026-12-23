/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.RingTheory.Localization.Defs
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.Algebra.Algebra.Epi
import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Localization
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars.Epi
import TauCeti.Algebra.Homology.DerivedCategory.Adjunction
import TauCeti.Algebra.Homology.DerivedCategory.Linear

/-!
# The derived category of a localization

Let `B` be the localization of a commutative ring `A` at a multiplicative subset `U`. Restriction of
scalars `D(B) ⥤ D(A)` is fully faithful
(`DerivedCategory.fullyFaithfulMapDerivedCategoryRestrictScalars`), and its essential image consists
of the objects of `D(A)` on which every element of `U` acts invertibly
(`DerivedCategory.essImage_mapDerivedCategory_restrictScalars_iff`). So an object of `D(A)` on which
`U` acts invertibly is, in an essentially unique way, an object of `D(B)`.

Both statements reduce to modules: `B` is flat over `A`, so extension of scalars is an exact left
adjoint of restriction of scalars, and the unit and the counit of the derived adjunction can be
tested on homology.
-/

public section

open CategoryTheory Limits ModuleCat

universe w w' v u

namespace DerivedCategory

/-- A scalar acts invertibly on an object of `D(A)` exactly when it acts bijectively on every
cohomology module. -/
theorem isIso_smul_id_iff_bijective_homology {A : Type u} [CommRing A]
    [HasDerivedCategory.{w} (ModuleCat.{v} A)] (a : A) (M : DerivedCategory (ModuleCat.{v} A)) :
    IsIso (a • 𝟙 M) ↔ ∀ n : ℤ, Function.Bijective
      fun x : (homologyFunctor (ModuleCat.{v} A) n).obj M ↦ a • x := by
  refine (isIso_iff _ _).trans (forall_congr' fun n ↦ ?_)
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, ConcreteCategory.isIso_iff_bijective]
  -- The morphism `a • 𝟙` of modules is multiplication by `a`, by definition.
  exact Iff.rfl

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] (U : Submonoid A)
  [IsLocalization U B]
  [HasDerivedCategory.{w} (ModuleCat.{u} A)] [HasDerivedCategory.{w'} (ModuleCat.{u} B)]

variable (B) in
/-- **The derived category of a localization is a full subcategory.** Restriction of scalars
`D(B) ⥤ D(A)` from a localization `B` of `A` is fully faithful. -/
noncomputable def fullyFaithfulMapDerivedCategoryRestrictScalars :
    (restrictScalars.{u} (algebraMap A B)).mapDerivedCategory.FullyFaithful :=
  haveI := preservesFiniteLimits_extendScalars_of_isLocalization (B := B) U
  haveI := IsLocalization.isEpi U B
  haveI := full_restrictScalars_of_isEpi.{u} A B
  (extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)).fullyFaithfulMapDerivedCategory

/-- **The essential image of the derived category of a localization.** Let `B` be the localization
of `A` at `U`. An object of `D(A)` is the restriction of an object of `D(B)` if and only if every
element of `U` acts invertibly on it. -/
theorem essImage_mapDerivedCategory_restrictScalars_iff (M : DerivedCategory (ModuleCat.{u} A)) :
    (restrictScalars.{u} (algebraMap A B)).mapDerivedCategory.essImage M ↔
      ∀ s ∈ U, IsIso (s • 𝟙 M) := by
  have := preservesFiniteLimits_extendScalars_of_isLocalization (B := B) U
  have hff := fullyFaithfulMapDerivedCategoryRestrictScalars.{w, w'} (A := A) B U
  have := hff.full
  have := hff.faithful
  let adj := extendRestrictScalarsAdj.{u, u, u} (algebraMap A B)
  rw [← adj.mapDerivedCategory.isIso_unit_app_iff_mem_essImage,
    adj.isIso_mapDerivedCategory_unit_app_iff]
  simp only [isIso_smul_id_iff_bijective_homology, adj]
  simp only [isIso_extendRestrictScalarsAdj_unit_app_iff.{u, u, u} U]
  exact ⟨fun h s hs n ↦ h n s hs, fun h n s hs ↦ h s hs n⟩

end DerivedCategory
