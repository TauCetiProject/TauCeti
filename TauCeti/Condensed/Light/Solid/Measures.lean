/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Measures
public import TauCeti.Condensed.Light.Solid.Projective

import Mathlib.CategoryTheory.Presentable.Retracts
import TauCeti.CategoryTheory.Limits.Shapes.Products
import TauCeti.Condensed.Light.Solid.Discrete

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

end TauCeti
