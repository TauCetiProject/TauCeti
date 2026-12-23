/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.GeometricArtinMap
public import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Tame
import TauCeti.Algebra.CharP.LocalRing
import TauCeti.NumberTheory.LocalField.NormResidueSymbol.Steinberg
import TauCeti.NumberTheory.LocalField.RootsOfUnity.Torsion

/-!
# Tame local Artin symbols of units

Adapted from `New.IsPlaceOver.valuation_sub_lt_one_iff_of_localArtin_eq` in
`src/Lib/ClassField/Local/ArtinMap.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open IsLocalRing ValuativeRel
open scoped ValuativeRel

namespace TauCeti.ClassFieldTheory

variable (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- On a `(q - 1)`-st root of a uniformizer, a geometric Artin representative of `u` acts by
a root of unity whose quotient by `u` is a principal unit. -/
theorem exists_rootsOfUnity_mul_inv_mem_unitFiltration_one_of_geometricArtinMap_eq
    {u : Kˣ} (hu : u ∈ unitFiltration K 0) {σ : Field.absoluteGaloisGroup K}
    (hσ : (σ : Field.absoluteGaloisGroupAbelianization K) = geometricArtinMap K u)
    {π : Kˣ} (hπ : IsUniformizer K π) {α : AlgebraicClosure K}
    (hα : α ^ (Nat.card 𝓀[K] - 1) = algebraMap K (AlgebraicClosure K) (π : K)) :
    ∃ ζ : rootsOfUnity (Nat.card 𝓀[K] - 1) K,
      algebraMap K (AlgebraicClosure K) ((ζ : Kˣ) : K) =
        DFunLike.coe (F := AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) σ α / α ∧
        (ζ : Kˣ) * u⁻¹ ∈ unitFiltration K 1 := by
  have hσ' : (σ : Field.absoluteGaloisGroupAbelianization K) = artinMap K u⁻¹ := by
    rw [hσ, geometricArtinMap_apply, map_inv]
  have hp : ¬ ringChar 𝓀[K] ∣ Nat.card 𝓀[K] - 1 := by
    simpa using isUnit_natCast_iff_not_dvd.mp (isUnit_natCast_natCard_pow_sub_one K one_ne_zero)
  let ζ := normResidueSymbol K (Nat.card 𝓀[K] - 1) π u
  refine ⟨ζ, ?_, ?_⟩
  · rw [← algebraMap_normResidueSymbol u⁻¹ π σ hσ' hα, normResidueSymbol_swap π u⁻¹,
      normResidueSymbol_inv_right, inv_inv]
  · have h := normResidueSymbol_mul_inv_zpow_mem_unitFiltration_one hp π hu
    rwa [(isUniformizer_def π).1 hπ, toAdd_ofAdd, one_mul,
      Nat.div_self (Nat.pos_of_ne_zero (NeZero.ne _)), Nat.cast_one, zpow_one] at h

/-- A unit with trivial geometric Artin symbol is a principal unit. -/
theorem mem_unitFiltration_one_of_geometricArtinMap_eq_one
    {u : Kˣ} (hu : u ∈ unitFiltration K 0) (h : geometricArtinMap K u = 1) :
    u ∈ unitFiltration K 1 := by
  obtain ⟨π, hπ⟩ := exists_isUniformizer K
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) (π : K))
    (Nat.pos_of_ne_zero (NeZero.ne (Nat.card 𝓀[K] - 1)))
  have hα₀ : α ≠ 0 := by
    intro heq
    apply (map_ne_zero (algebraMap K (AlgebraicClosure K))).mpr (Units.ne_zero π)
    simpa [heq, zero_pow (NeZero.ne (Nat.card 𝓀[K] - 1))] using hα.symm
  obtain ⟨ζ, hζ, hζu⟩ :=
    exists_rootsOfUnity_mul_inv_mem_unitFiltration_one_of_geometricArtinMap_eq K
      hu (σ := 1) (by simpa using h.symm) hπ hα
  have hζ₁ : (ζ : Kˣ) = 1 := by
    apply Units.ext
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [hζ, Units.val_one, map_one]
    change α / α = 1
    exact div_self hα₀
  rw [hζ₁, one_mul, inv_mem_iff] at hζu
  exact hζu

end TauCeti.ClassFieldTheory
