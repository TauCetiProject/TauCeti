/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Local.ExplicitCyclotomicSymbol.ArtinMap
public import TauCeti.NumberTheory.LocalField.Norm.LogDeriv
public import TauCeti.NumberTheory.Padics.UnitsCharacter
public import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified

/-!
# Finite inertia and powers of the local norm

The image of inertia under a continuous abelian character of a local Galois group equals
the image of the units under its pullback by local reciprocity. Thus finite inertia image
is equivalent to triviality on an open subgroup of the units.

For a finite extension `K / ℚ_p` we use the arithmetic normalization of the Artin map.
On units the cyclotomic character `χ` then pulls back to the inverse norm. Consequently
`ρ χ^k` has finite inertia image exactly when the pullback of `ρ` has logarithmic derivative
`k` times the trace, or equivalently agrees with `N_{K/ℚ_p}^k` on an open subgroup of the
units. The criterion imposes no condition on the value at a uniformizer.

The reciprocity inputs are `TauCeti.ClassFieldTheory.map_artinMap_unitFiltration_zero`
and `TauCeti.ClassFieldTheory.localCyclotomicCharacter_artinMap_unit`. For the local
character argument see J. S. Milne, *Class Field Theory*, Chapter I, §1, and B. Lawrence
and A. Venkatesh, *Diophantine problems and p-adic period mappings*, §2.4.
-/

public section

open TauCeti TauCeti.ClassFieldTheory

namespace ContinuousMonoidHom

variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

variable {p : ℕ} [Fact p.Prime]
  (ρ : Field.absoluteGaloisGroup K →ₜ* ℚ_[p]ˣ) (k : ℤ)

local notation "χ" => ContinuousMonoidHom.comp (padicIntUnitsInclusion p)
  (continuousLocalCyclotomicCharacter p K)

section Cyclotomic

variable [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

/-- Twisting by the `k`-th power of the cyclotomic character multiplies the arithmetic
Artin pullback on the units by the inverse of the `k`-th power of the norm. -/
theorem lift_mul_cyclotomic_artinMap_unit (u : unitFiltration K 0) :
    TopologicalAbelianization.lift (ρ * (χ) ^ k) (artinMap K u.val) =
      TopologicalAbelianization.lift ρ (artinMap K u.val) *
        (Algebra.normUnits ℚ_[p] u.val ^ k)⁻¹ := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (artinMap K u.val)
  have he : (χ) σ = (Algebra.normUnits ℚ_[p] u.val)⁻¹ := by
    rw [ContinuousMonoidHom.coe_comp, Function.comp_apply, continuousLocalCyclotomicCharacter_apply,
      padicIntUnitsInclusion_apply, Algebra.normUnits_apply]
    exact localCyclotomicCharacter_artinMap_unit p K u.val
      ((mem_unitFiltration_zero u.val).mp u.property) σ hσ
  simp only [← hσ, TopologicalAbelianization.lift_mk, mul_apply, ContinuousMonoidHom.zpow_apply,
    he, inv_zpow]

/-- The cyclotomic twist `ρ χ^k` has finite image on inertia exactly when the arithmetic
Artin pullback of `ρ` agrees with the `k`-th power of the norm on an open subgroup of units. -/
theorem finite_map_inertiaSubgroup_mul_cyclotomic_iff :
    ((inertiaSubgroup K).map (ρ * (χ) ^ k).toMonoidHom : Set ℚ_[p]ˣ).Finite ↔
      ∃ U : OpenSubgroup (unitFiltration K 0),
        ∀ u ∈ U, TopologicalAbelianization.lift ρ (artinMap K u.val) =
          Algebra.normUnits ℚ_[p] u.val ^ k := by
  rw [finite_map_inertiaSubgroup_iff]
  simp only [lift_mul_cyclotomic_artinMap_unit, mul_inv_eq_one]

end Cyclotomic

variable [FinitePadicExtension K p]

/-- The cyclotomic twist `ρ χ^k` has finite image on inertia exactly when the logarithmic
derivative of the arithmetic Artin pullback of `ρ` is `k` times the trace. -/
theorem finite_map_inertiaSubgroup_mul_cyclotomic_iff_logDeriv_eq_zsmul_trace :
    ((inertiaSubgroup K).map (ρ * (χ) ^ k).toMonoidHom : Set ℚ_[p]ˣ).Finite ↔
      ((TopologicalAbelianization.lift ρ).toMonoidHom.comp (artinMap K)).logDeriv p =
        k • Algebra.trace ℚ_[p] K := by
  let δ : Kˣ →ₜ* ℚ_[p]ˣ := (TopologicalAbelianization.lift ρ).comp
    ⟨artinMap K, continuous_artinMap K⟩
  rw [finite_map_inertiaSubgroup_mul_cyclotomic_iff]
  exact (δ.logDeriv_eq_zsmul_trace_iff k).symm

end ContinuousMonoidHom
