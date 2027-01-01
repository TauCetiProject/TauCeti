/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Measures
public import TauCeti.Condensed.Light.Solid.Projective

import Mathlib.CategoryTheory.Presentable.Retracts
import TauCeti.CategoryTheory.Generator.Biproduct
import TauCeti.CategoryTheory.Generator.GeneratorCogenerator
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.CategoryTheory.Preadditive.Projective.PiComparison
import TauCeti.Condensed.Light.Monoidal
import TauCeti.Condensed.Light.Solid.Discrete
import TauCeti.Condensed.Light.Solid.Separator

/-!
# Measures on a light profinite set are compact projective light solid modules

For a light profinite set `S`, the light condensed module `lim_n R[S_n]` of measures on `S`
(`TauCeti.lightMeasures R S`) is light solid, as a limit of discrete modules
(`TauCeti.isLightSolid_lightMeasures`); write `TauCeti.lightSolidMeasures R S` for it as a light
solid module.

It is a countable product `∏_J R` of discrete copies of `R`
(`TauCeti.exists_lightMeasures_iso_pi`), hence a retract of `∏_ℕ R`: reindex along an
injection `J → ℕ`. When `R` is a quotient of `ℤ`, `∏_ℕ R` is a projective and finitely
presentable light solid module, and therefore so is `lim_n R[S_n]`
(`TauCeti.projective_lightSolidMeasures`, `TauCeti.isFinitelyPresentable_lightSolidMeasures`).
Rodríguez Camargo, *Notes on Solid Geometry*,
[Theorem 3.2.4](https://arxiv.org/abs/2603.03012v1), identifies `lim_n ℤ[S_n]` with the free
light solid module `ℤ■[S]` and proves it compact projective. That identification, the universal
property of `TauCeti.lightMeasuresUnit`, is `TauCeti.lightSolidificationFreeIso` in
`TauCeti.Condensed.Light.Solid.Free`.

The set `J` is infinite exactly when `S` is. So for a quotient `R` of `ℤ` and an infinite `S`,
`lim_n R[S_n]` is isomorphic to `∏_ℕ R`, which is a separator of light solid modules
(`TauCeti.isSeparator_lightSolidMeasures`). For finite `S` and nontrivial `R` it is not
(`TauCeti.not_isSeparator_lightSolidMeasures`): it is then a finite product of copies of the
discrete module `R`, and the cokernel of the comparison map from the discrete module on `∏_ℕ R`
to `∏_ℕ R` is a nonzero light solid module which receives no nonzero map from the discrete module
`R`. Together, `lim_n R[S_n]` is a separator exactly when `S` is infinite
(`TauCeti.isSeparator_lightSolidMeasures_iff`); this is the generator statement of
Rodríguez Camargo's Theorem 3.2.4 for the free light solid modules `ℤ■[S]`.
-/

public section

universe u

open CategoryTheory Limits LightCondensed

namespace TauCeti

variable (R : Type u) [CommRing R] (S : LightProfinite.{u})

/-- The measures on a light profinite set form a light solid module. -/
lemma isLightSolid_lightMeasures : IsLightSolid (lightMeasures R S) :=
  IsLightSolid.prop_of_isLimit (limit.isLimit _) fun _ ↦
    ModuleCat.isLightSolid_locallyConstant _

/-- The light condensed module `lim_n R[S_n]` of measures on `S`, as a light solid module. -/
noncomputable abbrev lightSolidMeasures : (IsLightSolid (R := R)).FullSubcategory :=
  ⟨_, isLightSolid_lightMeasures R S⟩

/-- The measures on `S` are a retract of `∏_ℕ R` among light solid modules. -/
private lemma nonempty_retract_lightSolidPi :
    Nonempty (Retract (lightSolidMeasures R S) (lightSolidPi R)) := by
  obtain ⟨J, _, -, ⟨e⟩⟩ := exists_lightMeasures_iso_pi R S
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat J
  have := isSplitEpi_piMap'
    (fun _ : ℕ ↦ (LightCondMod.LocallyConstant.functor R).obj (ModuleCat.of R R)) f hf
  exact ⟨{ i := ObjectProperty.homMk (e.hom ≫ section_ (Pi.map' f fun _ ↦ 𝟙 _))
           r := ObjectProperty.homMk (Pi.map' f (fun _ ↦ 𝟙 _) ≫ e.inv)
           retract := by
             ext1
             simp }⟩

/-- For a quotient `R` of `ℤ`, the measures on a light profinite set form a projective light
solid module. -/
theorem projective_lightSolidMeasures (hR : Function.Surjective (Int.cast : ℤ → R)) :
    Projective (lightSolidMeasures R S) :=
  have := projective_lightSolidPi hR
  (nonempty_retract_lightSolidPi R S).some.projective

/-- For a quotient `R` of `ℤ`, the measures on a light profinite set form a finitely
presentable light solid module. -/
theorem isFinitelyPresentable_lightSolidMeasures
    (hR : Function.Surjective (Int.cast : ℤ → R)) :
    IsFinitelyPresentable.{u} (lightSolidMeasures R S) :=
  have := isFinitelyPresentable_lightSolidPi hR
  (nonempty_retract_lightSolidPi R S).some.isCardinalPresentable _

section Separator

local notation "D" => LightCondMod.LocallyConstant.functor R

/-- When `R` is a quotient of `ℤ` and `S` is infinite, the measures on `S` form a separator of
light solid modules. -/
theorem isSeparator_lightSolidMeasures (hR : Function.Surjective (Int.cast : ℤ → R))
    [Infinite S] : IsSeparator (lightSolidMeasures R S) := by
  -- The measures are a product `∏_J R` with `J` countably infinite, hence isomorphic to `∏_ℕ R`.
  obtain ⟨J, _, hJ, ⟨e⟩⟩ := exists_lightMeasures_iso_pi R S
  have := hJ.mp ‹_›
  obtain ⟨_⟩ := nonempty_denumerable J
  exact IsSeparator.of_iso (isSeparator_lightSolidPi hR)
    (ObjectProperty.isoMk _ (e ≪≫ Pi.reindex (Denumerable.eqv J) fun _ ↦ (D).obj (.of R R))).symm

/-- When `R` is nontrivial and `S` is finite, the measures on `S` do not form a separator of light
solid modules. -/
theorem not_isSeparator_lightSolidMeasures [Nontrivial R] [Finite S] :
    ¬ IsSeparator (lightSolidMeasures R S) := by
  intro hG
  -- The cokernel `M` of the comparison map from the discrete module on `∏_ℕ R` to `∏_ℕ R` is
  -- light solid and nonzero, but receives no nonzero map from the discrete module `R`.
  let M : (IsLightSolid (R := R)).FullSubcategory :=
    ⟨cokernel (piComparison D fun _ : ℕ ↦ ModuleCat.of R R),
      (IsLightSolid (R := R)).prop_of_isColimit_cokernelCofork (colimit.isColimit _)
        (ModuleCat.isLightSolid_locallyConstant _) (isLightSolid_pi_locallyConstant R _)⟩
  obtain ⟨J, -, hJ, ⟨e⟩⟩ := exists_lightMeasures_iso_pi R S
  have : Finite J := not_infinite_iff_finite.mp (hJ.not.mp (not_infinite_iff_finite.mpr ‹_›))
  have hM : ¬ IsZero M := fun h ↦
    not_epi_piComparison_locallyConstant R <| Abelian.epi_of_cokernel_π_eq_zero _ <|
      ((IsLightSolid (R := R)).ι.map_isZero h).eq_of_tgt _ _
  -- The measures are a finite biproduct of discrete modules `R`. As they form a separator, some
  -- summand `R` has a nonzero map to `M`.
  let P (_ : J) : (IsLightSolid (R := R)).FullSubcategory :=
    ⟨(D).obj (.of R R), ModuleCat.isLightSolid_locallyConstant _⟩
  let ι := (IsLightSolid (R := R)).ι
  have := HasBiproduct.of_hasProduct P
  have := HasBiproduct.of_hasProduct fun _ : J ↦ (D).obj (.of R R)
  obtain ⟨_, f, hf⟩ := hG.exists_hom_ne_zero_of_iso_biproduct (P := P)
    (ι.preimageIso (e ≪≫ (biproduct.isoProduct _).symm ≪≫ (ι.mapBiproduct P).symm)) hM
  exact hf (ι.map_eq_zero_iff.mp (hom_cokernel_piComparison_eq_zero (F := D) (ι.map f)))

/-- For a nontrivial quotient `R` of `ℤ`, the measures on a light profinite set `S` form a
separator of light solid modules exactly when `S` is infinite. -/
theorem isSeparator_lightSolidMeasures_iff [Nontrivial R]
    (hR : Function.Surjective (Int.cast : ℤ → R)) :
    IsSeparator (lightSolidMeasures R S) ↔ Infinite S := by
  refine ⟨fun h ↦ ?_, fun _ ↦ isSeparator_lightSolidMeasures R S hR⟩
  by_contra hS
  have := not_infinite_iff_finite.mp hS
  exact not_isSeparator_lightSolidMeasures R S h

end Separator

end TauCeti
