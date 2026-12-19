/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.Localization
import TauCeti.Algebra.Category.ModuleCat.Presheaf.Stalk
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk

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

variable {X S : Scheme.{u}}

/-- A coefficient stalk over the inverse image of an affine open is flat over the chart ring
exactly when the original stalk is flat over the corresponding base local ring. -/
theorem flat_stalk_iff_flat_stalk_pullback_preimageOverAffineOpen (M : X.Modules) (f : X ⟶ S)
    {U : S.Opens} (hU : IsAffineOpen U) (x : (f ⁻¹ᵁ U).toScheme) :
    let W := f ⁻¹ᵁ U
    let := f.preimageOverAffineOpen hU
    let y := W.ι x
    letI : Module (S.presheaf.stalk (f y)) (M.presheaf.stalk y) :=
      Module.compHom _ (f.stalkMap y).hom
    Module.Flat (S.presheaf.stalk (f y)) (M.presheaf.stalk y) ↔
      Module.Flat Γ(S, U) (((Scheme.Modules.pullback W.ι).obj M).presheaf.stalk x) := by
  intro W _
  let R := Γ(S, U)
  let y : U := ⟨f (W.ι x), x.property⟩
  let A := S.presheaf.stalk (y : S)
  let B := W.toScheme.presheaf.stalk x
  let C := X.presheaf.stalk (W.ι x)
  let P := M.presheaf.stalk (W.ι x)
  let : Algebra R A := TopCat.Presheaf.algebra_section_stalk S.presheaf y
  let : Module A P := Module.compHom _ (f.stalkMap (W.ι x)).hom
  let : Module R P := Module.compHom _ ((f.stalkMap (W.ι x)).hom.comp (algebraMap R A))
  have : IsScalarTower R A P := IsScalarTower.of_compHom _ _ _
  have := hU.isLocalization_stalk y
  have hflat : Module.Flat A P ↔ Module.Flat R P :=
    Module.flat_iff_of_isLocalization A (hU.primeIdealOf y).asIdeal.primeCompl P
  let ρ : B ⟶ C := inv (W.ι.stalkMap x)
  have hρ := f.baseRingToStalk_comp_stalkIso_hom_eq_germ_comp_stalkMap hU x
  have hι : ρ = (W.stalkIso x).hom := by
    -- The inverse depends on its `IsIso` instance, so use `simp` to transport that proof.
    simpa only [W.stalkIso_inv x, ρ, B, C] using! IsIso.Iso.inv_inv (W.stalkIso x)
  let : Module B P := Module.compHom _ ρ.hom
  let N := (M.restrict W.ι).presheaf.stalk x
  let : Module R N := Module.compHom _ (W.toScheme.baseRingToStalk R x)
  have : IsScalarTower R B N := IsScalarTower.of_compHom _ _ _
  have : IsScalarTower R B P := by
    refine IsScalarTower.of_algebraMap_smul fun r m ↦ ?_
    have hR (r : R) (m : P) : r • m =
        ((f.stalkMap (W.ι x)).hom ((algebraMap R A) r)) • m :=
      MulAction.compHom_smul_def
        (((f.stalkMap (W.ι x)).hom.comp (algebraMap R A)).toMonoidHom) r m
    have hB (b : B) (m : P) : b • m = ρ b • m :=
      MulAction.compHom_smul_def ρ.hom.toMonoidHom b m
    rw [hB, hR, hι, Scheme.algebraMap_stalk_eq_baseRingToStalk,
      TopCat.Presheaf.stalk_open_algebraMap]
    have hpoint := ConcreteCategory.congr_hom hρ r
    simp only [CommRingCat.comp_apply] at hpoint
    exact congrArg (· • m) hpoint
  let eRestrict := (restrictStalkLinearEquiv W.ι M x).restrictScalars R
  let e : (((Scheme.Modules.pullback W.ι).obj M).presheaf.stalk x) ≃ₗ[B] N :=
    _root_.PresheafOfModules.stalkLinearEquivCommRing x
    ((toPresheafOfModules W.toScheme).mapIso ((restrictFunctorIsoPullback W.ι).app M).symm)
  exact hflat.trans (Module.Flat.equiv_iff ((e.restrictScalars R).trans eRestrict).symm)

end AlgebraicGeometry.Scheme.Modules
