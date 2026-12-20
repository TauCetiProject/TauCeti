/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Preadditive

/-!
# Restriction of scalars for sheaves of modules

Restriction of scalars of module-valued sheaves is sectionwise restriction of the module
structures. It is a left adjoint to sectionwise coextension, by restricting the
module-category adjunction to sheaves. In conjunction with the sectionwise preservation
of finite limits, this proves that it is exact.

When the ring map is flat, sheafified extension of scalars preserves finite limits and
in particular monomorphisms. Its right adjoint, restriction of scalars, thus preserves
injective objects, which allows an injective resolution to serve as a resolution after
flat coefficient restriction.

The proofs are adapted from Paul-Lez/HodgeConjecture, PR 184, commit
8e2c6e031559b77a70734c30de60f6df95fc7eba,
`HodgeConjecture/Mathlib/Algebra/Category/ModuleCat/Sheaf/ChangeOfRings.lean`.
They use the native adjunctions and the existing Tau Ceti results about sheafified
postcomposition and flat scalar extension.
-/

public section

open CategoryTheory Limits

universe u₁ u₂ t w v

namespace CategoryTheory.Sheaf

variable {C : Type w} [Category.{v} C] (J : GrothendieckTopology C)

/-- The sectionwise restriction and coextension of scalars on sheaves are adjoint,
by restriction of the module-category adjunction. -/
noncomputable def restrictCoextendScalarsAdj {R : Type u₁} {S : Type u₂}
    [Ring R] [Ring S] (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)]
    [J.HasSheafCompose (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f)] :
    sheafCompose J (ModuleCat.restrictScalars.{max u₂ t} f) ⊣
      sheafCompose J (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f) :=
  ((ModuleCat.restrictCoextendScalarsAdj f).whiskerRight Cᵒᵖ).restrictFullyFaithful
    (fullyFaithfulSheafToPresheaf J _) (fullyFaithfulSheafToPresheaf J _)
    (Iso.refl _) (Iso.refl _)

/-- The unit on a sheaf is the sectionwise unit of the coefficient adjunction. -/
@[simp]
lemma restrictCoextendScalarsAdj_unit_app_hom
    {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)]
    [J.HasSheafCompose (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f)]
    (F : Sheaf J (ModuleCat.{max u₂ t} S)) :
    ((restrictCoextendScalarsAdj J f).unit.app F).hom =
      ((ModuleCat.restrictCoextendScalarsAdj f).whiskerRight Cᵒᵖ).unit.app F.obj := by
  change (sheafToPresheaf J _).map ((restrictCoextendScalarsAdj J f).unit.app F) = _
  rw [restrictCoextendScalarsAdj, Adjunction.map_restrictFullyFaithful_unit_app]
  simp

/-- The counit on a sheaf is the sectionwise counit of the coefficient adjunction. -/
@[simp]
lemma restrictCoextendScalarsAdj_counit_app_hom
    {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)]
    [J.HasSheafCompose (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f)]
    (F : Sheaf J (ModuleCat.{max u₂ t} R)) :
    ((restrictCoextendScalarsAdj J f).counit.app F).hom =
      ((ModuleCat.restrictCoextendScalarsAdj f).whiskerRight Cᵒᵖ).counit.app F.obj := by
  change (sheafToPresheaf J _).map ((restrictCoextendScalarsAdj J f).counit.app F) = _
  rw [restrictCoextendScalarsAdj, Adjunction.map_restrictFullyFaithful_counit_app]
  simp

/-- Restriction of scalars on module-valued sheaves is a left adjoint. In particular it
preserves colimits. -/
noncomputable instance isLeftAdjoint_sheafCompose_restrictScalars
    {R : Type u₁} {S : Type u₂} [Ring R] [Ring S] (f : R →+* S)
    [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)] :
    (sheafCompose J (ModuleCat.restrictScalars.{max u₂ t} f)).IsLeftAdjoint := by
  have : J.HasSheafCompose (ModuleCat.coextendScalars.{u₁, u₂, max u₂ t} f) :=
    hasSheafCompose_of_preservesLimitsOfSize _
  exact (restrictCoextendScalarsAdj J f).isLeftAdjoint

end CategoryTheory.Sheaf

namespace RingHom

variable {C : Type w} [Category.{v} C] {J : GrothendieckTopology C}
  {R : Type u₁} {S : Type u₂} [CommRing R] [CommRing S] (f : R →+* S)
  [HasSheafify J (ModuleCat.{max u₂ t} S)]
  [J.HasSheafCompose (ModuleCat.restrictScalars.{max u₂ t} f)]

/-- Restriction of scalars along a flat ring homomorphism preserves injective sheaves of
modules. -/
theorem preservesInjectiveObjects_sheafCompose_restrictScalars_of_flat (hf : f.Flat) :
    (sheafCompose J (ModuleCat.restrictScalars.{max u₂ t} f)).PreservesInjectiveObjects := by
  have : (ModuleCat.extendScalars.{u₁, u₂, max u₂ t} f).PreservesHomology :=
    hf.preservesHomology_extendScalars
  have : PreservesFiniteLimits (ModuleCat.extendScalars.{u₁, u₂, max u₂ t} f) :=
    Functor.preservesFiniteLimits_of_preservesHomology _
  have : PreservesFiniteLimits
      (Sheaf.composeAndSheafify J (ModuleCat.extendScalars.{u₁, u₂, max u₂ t} f)) :=
    inferInstance
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (Sheaf.adjunction J (ModuleCat.extendRestrictScalarsAdj f))

end RingHom
