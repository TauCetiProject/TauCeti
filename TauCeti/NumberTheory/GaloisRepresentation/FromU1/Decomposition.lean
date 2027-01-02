/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.FromU1.Local
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Decomposition
import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Completion

/-!
# Characters that come from `U(1)` on decomposition and inertia groups

Let `E` be a CM field, `S`, `I` sets of finite places of `E`, and `χ : G_E → C` a character that
comes from `U(1)` for `S`, `I` (`TauCeti.GaloisRep.IsFromU1`). This file translates the local
vanishing results of `TauCeti/NumberTheory/GaloisRepresentation/FromU1/Local.lean` (stated for the
images of `G_{E_v}` and `TauCeti.inertiaSubgroup E_v`) to the decomposition and inertia groups
`TauCeti.GaloisRep.decompositionGroup E Q` and `TauCeti.GaloisRep.inertiaGroup E Q` of a prime `Q`
of the integral closure of `𝓞 E` in `E^alg` lying over `v`, using
`IsDedekindDomain.HeightOneSpectrum.exists_range_decompositionMap_eq`.

## Main results

* `TauCeti.GaloisRep.IsFromU1.apply_eq_one_of_mem_decompositionGroup`: for `v ∈ S ∪ conj S` and
  `Q` over `v`, `χ` is trivial on `decompositionGroup E Q`.
* `TauCeti.GaloisRep.IsFromU1.apply_eq_one_of_mem_inertiaGroup`: for `v ∉ I ∪ conj I` and `Q` over
  `v`, `χ` is trivial on `inertiaGroup E Q`.

## Provenance

The two statements follow `New.IsFromU1.eq_one_of_mem_decompGroup` and
`New.IsFromU1.eq_one_of_mem_inertiaAbove` in `grh/src/Lib/ClassField/Global/CMSplittingCharacters`
of grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), stated for
Tau Ceti's `decompositionGroup` and `inertiaGroup` at a prime ideal `Q` above `v`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.GaloisRep.IsFromU1

variable {E : Type} [Field E] [NumberField E] [IsCMField E] {C : Type*} [CommMonoid C]
  {S I : Set (HeightOneSpectrum (𝓞 E))} {χ : Field.absoluteGaloisGroup E →* C}

/-- **A character that comes from `U(1)` is trivial on decomposition groups above `S`.** For
`v ∈ S ∪ conj S`, a prime `Q` of the integral closure of `𝓞 E` in `E^alg` lying over `v`, and
`g ∈ decompositionGroup E Q`, a character `χ` that comes from `U(1)` for `S`, `I` satisfies
`χ g = 1`. -/
theorem apply_eq_one_of_mem_decompositionGroup (h : IsFromU1 S I χ)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∈ S ∪ HeightOneSpectrum.conjPlace ⁻¹' S)
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime] [Q.LiesOver v.asIdeal]
    {g : Field.absoluteGaloisGroup E} (hg : g ∈ decompositionGroup E Q) :
    χ g = 1 := by
  obtain ⟨τ, hD, -⟩ := v.exists_range_decompositionMap_eq Q
  rw [← hD] at hg
  obtain ⟨σ, rfl⟩ := hg
  obtain ⟨σ, rfl⟩ := (absoluteGaloisGroupRestrictEquiv _).surjective σ
  simpa [HeightOneSpectrum.decompositionMap_apply] using
    h.apply_absoluteGaloisGroupMap_eq_one hv τ σ

/-- **A character that comes from `U(1)` is trivial on inertia groups outside `I ∪ conj I`.** For
`v ∉ I ∪ conj I`, a prime `Q` of the integral closure of `𝓞 E` in `E^alg` lying over `v`, and
`g ∈ inertiaGroup E Q`, a character `χ` that comes from `U(1)` for `S`, `I` satisfies
`χ g = 1`. -/
theorem apply_eq_one_of_mem_inertiaGroup (h : IsFromU1 S I χ)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∉ I ∪ HeightOneSpectrum.conjPlace ⁻¹' I)
    {Q : Ideal (integralClosure (𝓞 E) (AlgebraicClosure E))} [Q.IsPrime] [Q.LiesOver v.asIdeal]
    {g : Field.absoluteGaloisGroup E} (hg : g ∈ inertiaGroup E Q) :
    χ g = 1 := by
  obtain ⟨τ, -, hI, -⟩ := v.exists_range_decompositionMap_eq Q
  rw [← hI, separableClosureInertiaSubgroup_def] at hg
  obtain ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩ := hg
  simpa [HeightOneSpectrum.decompositionMap_apply] using
    h.apply_absoluteGaloisGroupMap_eq_one_of_mem_inertiaSubgroup hv τ hσ

end TauCeti.GaloisRep.IsFromU1
