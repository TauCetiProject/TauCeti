/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Tame.Unit
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Basic

/-!
# The tame unit at a place of an algebraic closure

Let `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` be the place of `Ω` given by `e : Ω →+* ℚ_pᵃˡᵍ`, above the place `v` of
the number field `K`. A tame generator `γ ∈ D_A` in the sense of
`ValuationSubring.IsTameGeneratorAt` comes from an element `τ` of the inertia subgroup of
`G_{K_v}` whose tame character topologically generates, by the comparison of tame generators in
`TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Basic`. By the local result
`TauCeti.ClassFieldTheory.exists_zpowers_residue_eq_top_and_geometricArtinMap_eq`, the class of
`γ` is then `Art_A(u)` for a unit `u` of `𝒪_{K_v}` whose residue generates the multiplicative
group of the residue field.

## Main results

* `TauCeti.PadicAlgCl.exists_zpowers_residue_eq_top_and_geometricArtinMapAt_eq`: the class of a
  tame generator at `A` is `Art_A(u)` for a unit `u` of `𝒪_{K_v}` whose residue generates the
  multiplicative group of the residue field.

## Provenance

This is the counterpart of `New.IsPlaceOver.exists_isTameUnit` and of the predicate
`New.IsPlaceOver.IsTameUnit` in `grh/src/Lib/ClassField/Local/ArtinMap.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). The statement there concerns one chosen tame generator;
here it is proved for every tame generator at `A`.

## References

* J.-P. Serre, *Local Fields*, Chapter XIV, Section 3.
-/

public section

noncomputable section

open IsDedekindDomain IsLocalRing NumberField PadicAlgCl
open scoped ValuativeRel

namespace TauCeti.PadicAlgCl

attribute [local instance] HeightOneSpectrum.finitePadicExtensionOfLiesOver

variable {p : ℕ} [Fact p.Prime] (K : Type) [Field K] [NumberField K] {Ω : Type*} [Field Ω]
  [Algebra K Ω] [Normal K Ω] [IsAlgClosed Ω] (e : Ω →+* PadicAlgCl p)

local notation "Kᵥ" =>
  HeightOneSpectrum.adicCompletion K (RingHom.padicPrime (RingHom.comp e (algebraMap K Ω)) p)

/-- **Tame units at a place.** Let `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` be the place of `Ω` given by
`e : Ω →+* ℚ_pᵃˡᵍ`, above the place `v` of `K`. For every tame generator `γ ∈ D_A` at `A`, there
is a unit `u` of the valuation ring of `K_v` whose residue generates the multiplicative group of
the residue field and such that `Art_A(u)` is the class of `γ`. -/
theorem exists_zpowers_residue_eq_top_and_geometricArtinMapAt_eq
    {γ : ((integerValuationSubring p).comap e).decompositionSubgroup K}
    (hgen : ((integerValuationSubring p).comap e).IsTameGeneratorAt
      ((e.comp (algebraMap K Ω)).padicPrime p) (γ : Ω ≃ₐ[K] Ω)) :
    ∃ u : 𝒪[Kᵥ]ˣ, Subgroup.zpowers (Units.map (residue 𝒪[Kᵥ] : 𝒪[Kᵥ] →* 𝓀[Kᵥ]) u) = ⊤ ∧
      geometricArtinMapAt K e (Units.map (algebraMap 𝒪[Kᵥ] Kᵥ : 𝒪[Kᵥ] →* Kᵥ) u) =
        (γ : TopologicalAbelianization _) := by
  set τ := (absoluteGaloisGroupEquivDecompositionSubgroup K e).symm γ
  have hτγ : absoluteGaloisGroupEquivDecompositionSubgroup K e τ = γ :=
    MulEquiv.apply_symm_apply _ γ
  rw [← hτγ] at hgen ⊢
  obtain ⟨hτ, htop⟩ :=
    exists_topologicalClosure_zpowers_inertiaTameCharacter_eq_top_of_isTameGeneratorAt K e hgen
  obtain ⟨u, hu, hArt⟩ :=
    ClassFieldTheory.exists_zpowers_residue_eq_top_and_geometricArtinMap_eq Kᵥ htop
  exact ⟨u, hu, geometricArtinMapAt_eq_mk K e hArt.symm⟩

end TauCeti.PadicAlgCl
