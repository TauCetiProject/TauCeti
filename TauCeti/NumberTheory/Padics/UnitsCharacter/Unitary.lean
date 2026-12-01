/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.UnitsCharacter.Basic
public import TauCeti.Topology.Algebra.ValuativeRel.ContinuousRingHom

/-!
# Unitary continuous characters of `ℚ_pˣ`

A continuous character `δ : ℚ_[p]ˣ →ₜ* Lˣ` with values in a valuated field `L` is **unitary**
(`TauCeti.PadicUnitsCharacter.IsUnitary`) when `valuation L (δ x : L) = 1` for every `x ∈ ℚ_[p]ˣ`.
When `L` is a nonarchimedean local field, every continuous homomorphism from a compact monoid into
`Lˣ` takes values of valuation `1` by `ContinuousMonoidHom.valuation_apply_eq_one`, so in
particular `δ` maps `ℤ_[p]ˣ` into units of valuation `1`
(`TauCeti.PadicUnitsCharacter.valuation_apply_padicIntUnitsInclusion_eq_one`), and `δ` is unitary
if and only if `valuation L (δ (padicPrimeUnit p) : L) = 1`
(`TauCeti.PadicUnitsCharacter.isUnitary_iff_valuation_padicPrimeUnit_eq_one`).

On the other hand, the algebra-map character `padicAlgebraMapCharacter p L h` into any
nonarchimedean local field `L` equipped with a continuous `ℚ_[p]`-algebra structure is not unitary
(`TauCeti.not_isUnitary_padicAlgebraMapCharacter`), because `valuation L (p : L) < 1`.

## Main definitions

* `TauCeti.PadicUnitsCharacter.IsUnitary`: unitarity predicate
  `∀ x : ℚ_[p]ˣ, valuation L (δ x : L) = 1`.

## Main results

* `TauCeti.PadicUnitsCharacter.isUnitary_iff_forall_valuation_eq_one`,
  `TauCeti.PadicUnitsCharacter.isUnitary_one`, `TauCeti.PadicUnitsCharacter.isUnitary_mul`,
  `TauCeti.PadicUnitsCharacter.isUnitary_inv`, `TauCeti.PadicUnitsCharacter.isUnitary_inv_iff`:
  basic properties of unitary characters.
* `TauCeti.PadicUnitsCharacter.valuation_apply_padicIntUnitsInclusion_eq_one`: `δ(ℤ_[p]ˣ)` has
  valuation `1` in any nonarchimedean local field.
* `TauCeti.PadicUnitsCharacter.isUnitary_iff_valuation_padicPrimeUnit_eq_one`: characterization of
  unitarity by `v_L(δ(p)) = 1` for a nonarchimedean local field `L`.
* `TauCeti.not_isUnitary_padicAlgebraMapCharacter`: `x ↦ algebraMap ℚ_[p] L x` is not unitary.
-/

public section

noncomputable section

open ValuativeRel IsNonarchimedeanLocalField

namespace TauCeti

section UnitaryBasic

variable {p : ℕ} [Fact p.Prime]
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]

/-- A continuous character `δ : ℚ_[p]ˣ →ₜ* Lˣ` with values in a valuated field `L` is
**unitary** if `v_L(δ(x)) = 1` for every `x ∈ ℚ_[p]ˣ`. When `L` is a nonarchimedean local field,
`δ(ℤ_[p]ˣ)` automatically lies in `U(L, 0)`, so this is equivalent to `v_L(δ(p)) = 1`
(`isUnitary_iff_valuation_padicPrimeUnit_eq_one`). -/
def PadicUnitsCharacter.IsUnitary (δ : PadicUnitsCharacter p L) : Prop :=
  ∀ x : ℚ_[p]ˣ, valuation L (δ x : L) = 1

/-- Unfolding `δ.IsUnitary` as `∀ x : ℚ_[p]ˣ, valuation L (δ x : L) = 1`. -/
theorem PadicUnitsCharacter.isUnitary_iff_forall_valuation_eq_one (δ : PadicUnitsCharacter p L) :
    δ.IsUnitary ↔ ∀ x : ℚ_[p]ˣ, valuation L (δ x : L) = 1 :=
  Iff.rfl

/-- The trivial character is unitary. -/
@[simp]
theorem PadicUnitsCharacter.isUnitary_one : (1 : PadicUnitsCharacter p L).IsUnitary := by
  simp [IsUnitary]

/-- The product of two unitary characters is unitary. -/
theorem PadicUnitsCharacter.isUnitary_mul [ContinuousMul L] {δ₁ δ₂ : PadicUnitsCharacter p L}
    (h₁ : δ₁.IsUnitary) (h₂ : δ₂.IsUnitary) : (δ₁ * δ₂).IsUnitary := fun x ↦ by
  simp only [ContinuousMonoidHom.mul_apply, Units.val_mul, map_mul]
  rw [h₁ x, h₂ x, mul_one]

/-- The inverse of a unitary character is unitary. -/
theorem PadicUnitsCharacter.isUnitary_inv [ContinuousMul L] {δ : PadicUnitsCharacter p L}
    (h : δ.IsUnitary) : δ⁻¹.IsUnitary := fun x ↦ by
  rw [show (δ⁻¹ x : Lˣ) = (δ x)⁻¹ from rfl, Units.val_inv_eq_inv_val, map_inv₀, h x, inv_one]

/-- An inverse character `δ⁻¹` is unitary if and only if `δ` is unitary. -/
@[simp]
theorem PadicUnitsCharacter.isUnitary_inv_iff [ContinuousMul L] (δ : PadicUnitsCharacter p L) :
    δ⁻¹.IsUnitary ↔ δ.IsUnitary :=
  ⟨fun h ↦ inv_inv δ ▸ PadicUnitsCharacter.isUnitary_inv h, PadicUnitsCharacter.isUnitary_inv⟩

end UnitaryBasic

end TauCeti

namespace TauCeti

section UnitaryLocalField

variable {p : ℕ} [Fact p.Prime]
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- Every continuous character `δ : ℚ_[p]ˣ →ₜ* Lˣ` into a nonarchimedean local field `L` sends
all of `ℤ_[p]ˣ` into units of valuation `1`. -/
@[simp]
theorem PadicUnitsCharacter.valuation_apply_padicIntUnitsInclusion_eq_one
    (δ : PadicUnitsCharacter p L) (u : ℤ_[p]ˣ) :
    valuation L (δ (padicIntUnitsInclusion p u) : L) = 1 :=
  (δ.comp (padicIntUnitsInclusion p)).valuation_apply_eq_one u

/-- For a nonarchimedean local field `L`, `δ : ℚ_[p]ˣ →ₜ* Lˣ` is unitary if and only if
`valuation L (δ (padicPrimeUnit p) : L) = 1`. -/
theorem PadicUnitsCharacter.isUnitary_iff_valuation_padicPrimeUnit_eq_one
    (δ : PadicUnitsCharacter p L) :
    δ.IsUnitary ↔ valuation L (δ (padicPrimeUnit p) : L) = 1 := by
  refine ⟨fun h ↦ h (padicPrimeUnit p), fun h x ↦ (normalizedValuation_eq_one_iff _).mp ?_⟩
  have hhom : (normalizedValuation L).comp δ.toMonoidHom = 1 :=
    padicUnits_hom_ext ((normalizedValuation_eq_one_iff _).mpr h) fun u ↦
      (normalizedValuation_eq_one_iff _).mpr (δ.valuation_apply_padicIntUnitsInclusion_eq_one u)
  exact DFunLike.congr_fun hhom x

/-- The character `x ↦ algebraMap ℚ_[p] L x` into any nonarchimedean local field `L` with a
continuous `ℚ_[p]`-algebra structure (including `ℚ_[p]` itself and its finite extensions) is not
unitary, because `v_L(p) < 1`. -/
theorem not_isUnitary_padicAlgebraMapCharacter (p : ℕ) [Fact p.Prime] (L : Type*) [Field L]
    [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra ℚ_[p] L]
    (h : Continuous (algebraMap ℚ_[p] L)) :
    ¬ (padicAlgebraMapCharacter p L h).IsUnitary := by
  rw [PadicUnitsCharacter.isUnitary_iff_valuation_padicPrimeUnit_eq_one,
    coe_padicAlgebraMapCharacter_padicPrimeUnit]
  have : ValuativeExtension ℚ_[p] L := ValuativeExtension.of_continuous_algebraMap h
  have hlt : valuation L (p : L) < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p, ValuativeExtension.valuation_algebraMap_lt_one_iff]
    exact _root_.Padic.valuation_p_lt_one _
  exact hlt.ne

end UnitaryLocalField

end TauCeti
