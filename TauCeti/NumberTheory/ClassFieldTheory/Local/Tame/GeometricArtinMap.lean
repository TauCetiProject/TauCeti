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

end TauCeti.ClassFieldTheory
