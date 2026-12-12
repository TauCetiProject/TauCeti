/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Flat.Localization

/-!
# Base-ring actions on scheme-module stalks

For a scheme over `Spec R`, each module stalk is an `R`-module through the canonical
map `R → 𝒪_{X,x}`. These actions are compatible with both the local-ring action and
the section-ring action on a neighbourhood of the point.

This file combines the module-stalk structures with the scheme's base-algebra
structures without imposing the latter dependencies on `Modules.Stalk`.

On a scheme flat over `Spec R`, a module stalk that is flat over the local ring is also flat
over `R` (`AlgebraicGeometry.Scheme.Modules.flat_stalk_over_base`).
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.Scheme.Modules

section Base

variable {X : Scheme.{u}} (M : X.Modules) (x : X)
  (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

/-- A module stalk on a scheme over `Spec R` is an `R`-module through the local ring. -/
instance (priority := 900) stalkBaseModule : Module R (M.presheaf.stalk x) :=
  Module.compHom _ (X.baseRingToStalk R x)

/-- The base-ring action on a module stalk factors through its local ring. -/
instance isScalarTower_baseStalk :
    IsScalarTower R (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  IsScalarTower.of_compHom _ _ _

/-- A base-ring element acts on a module stalk through its image in the local ring. -/
lemma base_smul_stalk_def (r : R) (m : M.presheaf.stalk x) :
    r • m = X.baseRingToStalk R x r • m :=
  (rfl)

/-- The base-ring and section-ring actions on a module stalk agree. -/
lemma isScalarTower_base_section_moduleStalk {U : X.Opens} (x : U) :
    letI : Algebra R Γ(X, U) :=
      ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
    IsScalarTower R Γ(X, U) (M.presheaf.stalk x) := by
  let : Algebra R Γ(X, U) :=
    ((X.baseRingToStructurePresheaf R).app (op U)).hom.toAlgebra
  have := X.isScalarTower_base_section_stalk R x
  exact IsScalarTower.of_algebraMap_smul fun r m ↦ by
    rw [base_smul_stalk_def]
    exact congrArg (· • m)
      (IsScalarTower.algebraMap_apply R Γ(X, U) (X.presheaf.stalk x) r).symm

end Base

section Flat

/-- The action of the base stalk on a module stalk, via the stalk map of a morphism. -/
abbrev stalkModuleOver {X S : Scheme.{u}} (M : X.Modules) (f : X ⟶ S) (x : X) :
    Module (S.presheaf.stalk (f x)) (M.presheaf.stalk x) :=
  Module.compHom _ (f.stalkMap x).hom

/-- For a flat morphism, flatness over the source stalk implies flatness over the base stalk. -/
theorem flat_stalk_over_stalk {X S : Scheme.{u}} (M : X.Modules) (f : X ⟶ S) [Flat f]
    (x : X) [Module.Flat (X.presheaf.stalk x) (M.presheaf.stalk x)] :
    letI := M.stalkModuleOver f x
    Module.Flat (S.presheaf.stalk (f x)) (M.presheaf.stalk x) := by
  let := M.stalkModuleOver f x
  let : Algebra (S.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  let : IsScalarTower (S.presheaf.stalk (f x)) (X.presheaf.stalk x) (M.presheaf.stalk x) :=
    IsScalarTower.of_compHom _ _ _
  have : Module.Flat (S.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    RingHom.flat_algebraMap_iff.mp (Flat.stalkMap f x)
  exact Module.Flat.trans (S.presheaf.stalk (f x)) (X.presheaf.stalk x) (M.presheaf.stalk x)

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))] (M : X.Modules)

/-- On a scheme flat over an affine base, a stalk of a module flat over the local ring is
also flat over the base ring. -/
theorem flat_stalk_over_base [Flat (X ↘ Spec (.of R))] (x : X)
    [Module.Flat (X.presheaf.stalk x) (M.presheaf.stalk x)] :
    Module.Flat R (M.presheaf.stalk x) := by
  let f := X ↘ Spec (.of R)
  let p : PrimeSpectrum R := f x
  let e := Spec.stalkIso (.of R) p
  -- The base ring maps to the stalk through the localization at `f x` and the stalk map of `f`.
  have hmap : CommRingCat.ofHom (algebraMap R (Localization.AtPrime p.asIdeal)) ≫ e.inv ≫
      f.stalkMap x = CommRingCat.ofHom (algebraMap R (X.presheaf.stalk x)) := by
    refine (Spec.algebraMap_stalkIso_inv_assoc (R := .of R) p (f.stalkMap x)).trans
      ((_ ≫= Scheme.Hom.germ_stalkMap f ⊤ x trivial).trans ?_)
    ext r
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
      Scheme.algebraMap_stalk_eq_baseRingToStalk, Scheme.baseRingToStalk_apply,
      baseRingToGlobalSections_apply]
    rfl
  have h₁ : (algebraMap R (Localization.AtPrime p.asIdeal)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ p.asIdeal.primeCompl)
  have h₂ : e.inv.hom.Flat := RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso e.inv)
  have : Module.Flat R (X.presheaf.stalk x) := by
    rw [← RingHom.flat_algebraMap_iff, ← CommRingCat.hom_ofHom (algebraMap R _), ← hmap]
    exact (h₁.comp h₂).comp (Flat.stalkMap f x)
  exact Module.Flat.trans R (X.presheaf.stalk x) (M.presheaf.stalk x)

end Flat

end AlgebraicGeometry.Scheme.Modules
