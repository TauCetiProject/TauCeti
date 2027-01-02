/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.Tame.Unit
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.ArtinMap
public import TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Basic

/-!
# Tame units at a place of an algebraic closure

Let `A = e⁻¹(𝒪_{ℚ_pᵃˡᵍ})` be the place of `Ω` given by `e : Ω →+* ℚ_pᵃˡᵍ`, above the place `v` of
the number field `K`. A tame generator `γ ∈ D_A` in the sense of
`ValuationSubring.IsTameGeneratorAt` comes from an element `τ` of the inertia subgroup of
`G_{K_v}` whose tame character topologically generates, by the comparison of tame generators in
`TauCeti.NumberTheory.NumberField.AbsoluteGaloisGroup.Place.Padic.Tame.Basic`. By the local result
`TauCeti.ClassFieldTheory.exists_zpowers_residue_eq_top_and_geometricArtinMap_eq`, the class of
`γ` is then `Art_A(u)` for a unit `u` of `𝒪_{K_v}` whose residue generates the multiplicative
group of the residue field.

The local module also describes how the geometric Artin symbol of a unit acts on a `(q - 1)`-st root
of a uniformizer, where `q` is the cardinality of the residue field. This file restates that at `A`:
for a `(q - 1)`-st root `z ∈ Ω` of an element of `K` that is a uniformizer at `v`, the Artin symbol
`s` of a unit `u` sends `z` to `ζ z`, where `ζ` is a root of unity with `ζ u⁻¹` a principal unit.
It is the input for reading residues off tame exponents (`Tame/Artin/Value.lean`).

## Main results

* `TauCeti.PadicAlgCl.exists_zpowers_residue_eq_top_and_geometricArtinMapAt_eq`: the class of a
  tame generator at `A` is `Art_A(u)` for a unit `u` of `𝒪_{K_v}` whose residue generates the
  multiplicative group of the residue field.
* `TauCeti.PadicAlgCl.exists_rootsOfUnity_mul_inv_mem_unitFiltration_one_of_geometricArtinMapAt_eq`:
  the action of the Artin symbol of a unit on a `(q - 1)`-st root of a uniformizer.

## Provenance

The first result is the counterpart of `New.IsPlaceOver.exists_isTameUnit` and of the predicate
`New.IsPlaceOver.IsTameUnit` in `grh/src/Lib/ClassField/Local/ArtinMap.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC). The statement there concerns one chosen tame generator;
here it is proved for every tame generator at `A`.

The second result is adapted from `New.IsPlaceOver.valuation_sub_lt_one_iff_of_localArtin_eq` in
`src/Lib/ClassField/Local/ArtinMap.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).

## References

* J.-P. Serre, *Local Fields*, Chapter XIV, Section 3.
-/

public section

noncomputable section

open IsDedekindDomain IsLocalRing NumberField PadicAlgCl ValuativeRel TauCeti.ClassFieldTheory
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

local notation "D" => ValuationSubring.decompositionSubgroup K
  (ValuationSubring.comap (PadicAlgCl.integerValuationSubring p) e)

/-- On a `(q - 1)`-st root `z ∈ Ω` of a global element inducing a local uniformizer, the
geometric Artin symbol `s` of a unit `u` acts through a root of unity `ζ` with `ζ u⁻¹` a
principal unit: `e (s z / z)` is the image of `ζ`. -/
theorem exists_rootsOfUnity_mul_inv_mem_unitFiltration_one_of_geometricArtinMapAt_eq
    {u : Kᵥˣ} (hu : u ∈ unitFiltration Kᵥ 0) (s : D)
    (hs : geometricArtinMapAt K e u = (s : TopologicalAbelianization _))
    {π : Kᵥˣ} (hπ : IsUniformizer Kᵥ π) {x : K} (hx : algebraMap K Kᵥ x = π) {z : Ω}
    (hz : z ^ (Nat.card 𝓀[Kᵥ] - 1) = algebraMap K Ω x) :
    ∃ ζ : rootsOfUnity (Nat.card 𝓀[Kᵥ] - 1) Kᵥ,
      ((e.comp (algebraMap K Ω)).adicCompletionAlgHom p)
        ((ζ : Kᵥˣ) : Kᵥ) = e (s.val z / z) ∧
        (ζ : Kᵥˣ) * u⁻¹ ∈ unitFiltration Kᵥ 1 := by
  set τ := (absoluteGaloisGroupEquivDecompositionSubgroup K e).symm s
  have hj : absoluteGaloisGroupEquivDecompositionSubgroup K e τ = s :=
    ContinuousMulEquiv.apply_symm_apply _ s
  have hτ : (τ : Field.absoluteGaloisGroupAbelianization Kᵥ) =
      ClassFieldTheory.geometricArtinMap Kᵥ u :=
    (geometricArtinMapAt_eq_mk_iff K e).1 (by rwa [hj])
  set α := toAlgebraicClosureAdicCompletion K e z with hαdef
  have hα : α ^ (Nat.card 𝓀[Kᵥ] - 1) = algebraMap Kᵥ (AlgebraicClosure Kᵥ) (π : Kᵥ) := by
    rw [← map_pow, hz, AlgHom.commutes,
      IsScalarTower.algebraMap_apply K Kᵥ (AlgebraicClosure Kᵥ), hx]
  obtain ⟨ζ, hζ, hζu⟩ :=
    exists_rootsOfUnity_mul_inv_mem_unitFiltration_one_of_geometricArtinMap_eq Kᵥ hu hτ hπ hα
  refine ⟨ζ, ?_, hζu⟩
  rw [← algebraicClosureEquiv_algebraMap, hζ, map_div₀, map_div₀, hαdef,
    toAlgebraicClosureAdicCompletion_apply, AlgEquiv.apply_symm_apply,
    ← apply_absoluteGaloisGroupEquivDecompositionSubgroup_apply K e τ z, hj]

end TauCeti.PadicAlgCl
