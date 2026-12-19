/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.Similitude.Antidiagonal
public import TauCeti.LinearAlgebra.RootSystem.Weyl.DotAction
public import TauCeti.NumberTheory.HigherColeman.SiegelThreefold
public import TauCeti.NumberTheory.HigherColeman.Slope
import TauCeti.NumberTheory.HigherColeman.BundleWeight

/-!
# Compatible strata and slope bounds of the Siegel threefold

This file continues `TauCeti.NumberTheory.HigherColeman.SiegelThreefold` with its conventions: the
rational root datum `TauCeti.SiegelThreefold.rootPairing` of `GSp₄` with the base of Boxer and
Pilloni, the Siegel Levi `{e₁ - e₂}` with `w₀,M = s₀`, Kostant's representatives
`1, s₁, s₁s₀, s₁s₀s₁`, and lattice weights `(m, u)` of the torus `diag(z₁, z₂, t/z₁, t/z₂)`, with
derived coordinates `(u₁, u₂)` and central coordinate `2m + u₁ + u₂`.

## Torus weights and compatible strata

On the stratum of the representative of length `r`, the torus weight
`ν_w(κ) = -w⁻¹ w₀,M (κ + ρ) - ρ` of a lattice weight `κ` is the lattice weight
`TauCeti.SiegelThreefold.torusWeight r κ`, the inverse of `TauCeti.SiegelThreefold.bundleWeight r`.
In derived coordinates

* `ν₀(κ) = (3 - κ₂, 3 - κ₁)`, `ν₁(κ) = (κ₂ - 1, 3 - κ₁)`,
* `ν₂(κ) = (2 - κ₁, κ₂)`, `ν₃(κ) = (κ₁, κ₂)`,

and the central coordinate of `ν_w(κ)` is that of `κ` negated. As `ν + ρ` is dominant exactly when
`ν₂ ≤ ν₁ + 1` and `ν₁ ≤ 1`, this decides which strata are compatible with `κ`. For `ν = (0, -2)`
the weight `ν + ρ = (-1, -4)` is strictly dominant, so regular, and each of the four weights
`κ_r(ν)` is compatible with exactly one stratum for each theory: the one of length `r` for the
`+` supports, and the one of length `3 - r` for the `-` supports.

## Slope bounds

On a stratum `w` outside `C_κ⁺`, Boxer and Pilloni bound the slopes by the weight
`A_w = w⁻¹ w₀,M (κ + ρ) + ρ`, which is the lattice weight `-ν_w(κ)`, and before the comparison
with the ordinary theory by the two weights `a_w = w⁻¹ w₀,M κ` and `a_w + w⁻¹ 2ρ_nc`. These bounds
are evaluated on two cocharacters `(e, s)` of the torus, where `(e, s)` sends `p` to the element
with `zᵢ = p^{eᵢ}` and `t = p^s`:

* `t₁ = ((-1, -2), -2)` (`TauCeti.SiegelThreefold.klingenSlopeCocharacter`), with value
  `diag(p⁻¹, p⁻², 1, p⁻¹)` in the antidiagonal symplectic basis, which commutes with the Klingen
  Levi;
* `t₂ = ((-1, -1), -1)` (`TauCeti.SiegelThreefold.siegelSlopeCocharacter`), with value
  `diag(p⁻¹, p⁻¹, 1, 1)`, which commutes with the Siegel Levi.

Boxer and Pilloni write them `(0, -1; -1)` and `(-1/2, -1/2; -1/2)`, where `(a₁, a₂; a)` is the
cocharacter `p ↦ diag(p^{a + a₁}, p^{a + a₂}, p^{a - a₂}, p^{a - a₁})` of the antidiagonal basis.
Both are dominant, so pairing with them is monotone for the order of the positive root cone. For
the weights `κ = (k₁, k₂; -k₁ - k₂)` of Boxer and Pilloni, that is `(m, u) = (-k₁ - k₂, (k₁, k₂))`,
the four bounds `A_w` take the values `3, k₂ + 1, k₂ + 1, k₁ + k₂` on `t₂` and
`k₂ + 3, k₂ + 3, k₁ + 2k₂, k₁ + 2k₂` on `t₁`. When `k₁ + 1 ≥ k₂ > 2` the strata outside `C_κ⁺`
are the three of positive length, so a `t₂`-slope `s` lies below all their bounds `A_w` exactly
when `s < k₂ + 1`, and below one of the two bounds `a_w`, `a_w + w⁻¹ 2ρ_nc` of each exactly when
`s < k₂`. For slopes shifted by `3`, as for an operator renormalized by `p⁻³`, the first condition
reads `s < k₂ - 2`. As pairing with `t₂` is monotone, the two conditions are tests for the
small-slope regions `TauCeti.plusSmallSlopeRegion` and `TauCeti.plusStronglySmallSlopeRegion`,
already when `k₂ ≤ k₁ + 1`: a slope `λ` with `⟨λ, t₂⟩ < k₂ + 1` lies in the first, and one with
`⟨λ, t₂⟩ < k₂` in the second.

In the antidiagonal basis `GSp₄` is the group of similitudes of the antidiagonal form, and a
diagonal matrix lies in it exactly when the products of its first and last entries and of its two
middle entries agree, the common value being its multiplier
(`TauCeti.ConstantFormSimilitude.mk_diagonal_mem_pointsSubgroup_JAntidiag_two_iff`). The values of
all cocharacters lie in it, `t₁(p)` with multiplier `p⁻²`, while `diag(p⁻¹, p⁻², 1, p)` does not
unless `p² = 1`.

## Main definitions

* `TauCeti.SiegelThreefold.torusWeight`: the four torus weights `ν_w(κ)` on the character lattice.
* `TauCeti.SiegelThreefold.klingenSlopeCocharacter` and
  `TauCeti.SiegelThreefold.siegelSlopeCocharacter`: the cocharacters `t₁` and `t₂`.
* `TauCeti.SiegelThreefold.klingenSlope` and `TauCeti.SiegelThreefold.siegelSlope`: the linear
  forms `λ ↦ ⟨λ, t₁⟩` and `λ ↦ ⟨λ, t₂⟩` on the rational weight space.

## Main results

* `TauCeti.SiegelThreefold.stratumTorusWeight_kostantRep`: `ν_w(κ)` is the displayed weight, and
  `TauCeti.SiegelThreefold.inv_kostantRep_mul_shortReflection_smul_add_weylVector`: `A_w` is its
  negative.
* `TauCeti.SiegelThreefold.kostantRep_mem_plusCompatibleStrata_iff`: when a stratum is compatible
  with `κ` for the `+` supports.
* `TauCeti.SiegelThreefold.one_tmul_zero_neg_two_add_weylVector_mem_openDominantChamber`,
  `TauCeti.SiegelThreefold.isRegularWeight_one_tmul_zero_neg_two_add_weylVector`: `(0, -2) + ρ` is
  strictly dominant and regular, and
  `TauCeti.SiegelThreefold.plusCompatibleStrata_bundleWeight_zero_neg_two`,
  `TauCeti.SiegelThreefold.minusCompatibleStrata_bundleWeight_zero_neg_two`: the compatible strata
  of the four weights `κ_r(0, -2)` are those of lengths `r` and `3 - r`.
* `TauCeti.SiegelThreefold.klingenSlope_le_of_rootConeLE`,
  `TauCeti.SiegelThreefold.siegelSlope_le_of_rootConeLE`: the slopes along `t₁` and `t₂` are
  monotone for cone dominance.
* `TauCeti.SiegelThreefold.siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector`,
  `TauCeti.SiegelThreefold.klingenSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector`:
  the values of the bounds `A_w` on `t₂` and `t₁`.
* `TauCeti.SiegelThreefold.forall_lt_siegelSlope_iff`,
  `TauCeti.SiegelThreefold.forall_add_three_lt_siegelSlope_iff`: the strict slope conditions from
  the bounds `A_w`, and `TauCeti.SiegelThreefold.forall_lt_or_lt_siegelSlope_iff`: the condition
  from the bounds `a_w` and `a_w + w⁻¹ 2ρ_nc`.
* `TauCeti.SiegelThreefold.siegelSlope_shortReflection_smul_dotAction_shortReflection`: the value
  `-m - k₁ - k₂` on `t₂` of the bound `a_1(s₀ · κ)` at the dot translate `s₀ · κ`.
* `TauCeti.SiegelThreefold.mem_plusSmallSlopeRegion_of_siegelSlope_lt` and
  `TauCeti.SiegelThreefold.mem_plusStronglySmallSlopeRegion_of_siegelSlope_lt`: the `t₂`-slope
  tests for the small-slope regions.
* `TauCeti.SiegelThreefold.mk_diagonal_zpow_mem_pointsSubgroup`: the values of the cocharacters
  lie in `GSp₄`, the similitudes of the antidiagonal form, and
  `TauCeti.SiegelThreefold.mk_diagonal_notMem_pointsSubgroup_of_sq_ne_one`:
  `diag(p⁻¹, p⁻², 1, p)` does not, unless `p² = 1`.
* For `κ = (5, 3; -8)`: the bounds `A_w` and their values on `t₁`, on `t₂` and on the cocharacter
  `((-1, -2), -1)`; the bounds `a_w` and `a_w + w⁻¹ 2ρ_nc`; and the slope conditions `s < 4`,
  `s < 1` after the shift by `3`, and `s < 3` from the bounds `a_w` and `a_w + w⁻¹ 2ρ_nc`
  (`TauCeti.SiegelThreefold.forall_lt_siegelSlope_five_three`,
  `TauCeti.SiegelThreefold.forall_add_three_lt_siegelSlope_five_three`,
  `TauCeti.SiegelThreefold.forall_lt_or_lt_siegelSlope_five_three`).

## References

* G. Boxer and V. Pilloni, *Higher Coleman theory*, §5.9, §5.11 and §5.14.3.
* G. Boxer and V. Pilloni, *Higher Hida theory for Siegel modular forms*, §§5.6 and 6.1–6.2.
-/

public section

open TensorProduct Matrix

namespace TauCeti.SiegelThreefold

open GLSymplecticFin SymplecticSimilitude RootPairing

/-! ### The torus weights -/

/-- **The four torus weights** `ν_r(κ)` of the Siegel threefold on the character lattice of `GSp₄`:
the torus weight `ν_w(κ)` of the weight `κ = (m, u)` on the stratum of Kostant's representative `w`
of length `r` (`TauCeti.SiegelThreefold.stratumTorusWeight_kostantRep`), inverse to
`TauCeti.SiegelThreefold.bundleWeight r`. In derived coordinates they are `(3 - κ₂, 3 - κ₁)`,
`(κ₂ - 1, 3 - κ₁)`, `(2 - κ₁, κ₂)` and `(κ₁, κ₂)`, and the central coordinate is negated
(`TauCeti.SiegelThreefold.centralDegree_torusWeight`). -/
def torusWeight (r : Fin 4) (κ : Weight 2) : Weight 2 :=
  ![(-κ.1 - 3, ![3 - κ.2 1, 3 - κ.2 0]),
    (-κ.1 - κ.2 1 - 1, ![κ.2 1 - 1, 3 - κ.2 0]),
    (-κ.1 - κ.2 1 - 1, ![2 - κ.2 0, κ.2 1]),
    (-κ.1 - κ.2 0 - κ.2 1, κ.2)] r

/-- `ν₀(m, u) = (-m - 3, (3 - u₂, 3 - u₁))`. -/
@[simp]
theorem torusWeight_zero (κ : Weight 2) :
    torusWeight 0 κ = (-κ.1 - 3, ![3 - κ.2 1, 3 - κ.2 0]) :=
  (rfl)

/-- `ν₁(m, u) = (-m - u₂ - 1, (u₂ - 1, 3 - u₁))`. -/
@[simp]
theorem torusWeight_one (κ : Weight 2) :
    torusWeight 1 κ = (-κ.1 - κ.2 1 - 1, ![κ.2 1 - 1, 3 - κ.2 0]) :=
  (rfl)

/-- `ν₂(m, u) = (-m - u₂ - 1, (2 - u₁, u₂))`. -/
@[simp]
theorem torusWeight_two (κ : Weight 2) :
    torusWeight 2 κ = (-κ.1 - κ.2 1 - 1, ![2 - κ.2 0, κ.2 1]) :=
  (rfl)

/-- `ν₃(m, u) = (-m - u₁ - u₂, u)`. -/
@[simp]
theorem torusWeight_three (κ : Weight 2) :
    torusWeight 3 κ = (-κ.1 - κ.2 0 - κ.2 1, κ.2) :=
  (rfl)

/-- `κ_r(ν_r(κ)) = κ`. -/
@[simp↓]
theorem bundleWeight_torusWeight (r : Fin 4) (κ : Weight 2) :
    bundleWeight r (torusWeight r κ) = κ := by
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp
  all_goals ring

/-- `ν_r(κ_r(ν)) = ν`. -/
@[simp↓]
theorem torusWeight_bundleWeight (r : Fin 4) (ν : Weight 2) :
    torusWeight r (bundleWeight r ν) = ν := by
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp
  all_goals ring

/-- **The central coordinate of `ν_r(κ)` is that of `κ` negated.** -/
@[simp↓]
theorem centralDegree_torusWeight (r : Fin 4) (κ : Weight 2) :
    centralDegree 2 (torusWeight r κ) = -centralDegree 2 κ := by
  rw [← neg_eq_iff_eq_neg, ← centralDegree_bundleWeight, bundleWeight_torusWeight]

/-- **The torus weights of the Siegel threefold**: on the stratum of Kostant's representative of
length `r`, the torus weight `ν_w(κ) = -w⁻¹ w₀,M (κ + ρ) - ρ` of a lattice weight `κ` is the
lattice weight `TauCeti.SiegelThreefold.torusWeight r κ`. -/
theorem stratumTorusWeight_kostantRep (r : Fin 4) (κ : Weight 2) :
    stratumTorusWeight rootPairing base shortReflection (kostantRep r)
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 κ) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (torusWeight r κ) := by
  have h := stratumTorusWeight_bundleWeight r (torusWeight r κ)
  rwa [bundleWeight_torusWeight] at h

/-- **The bound `A_w = w⁻¹ w₀,M (κ + ρ) + ρ` is a lattice weight**: on the stratum of Kostant's
representative of length `r` it is `-ν_r(κ)`. -/
theorem inv_kostantRep_mul_shortReflection_smul_add_weylVector (r : Fin 4) (κ : Weight 2) :
    ((kostantRep r)⁻¹ * shortReflection) •
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 κ + weylVector rootPairing base) +
        weylVector rootPairing base =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-torusWeight r κ) := by
  rw [map_neg, tmul_neg, ← stratumTorusWeight_kostantRep, stratumTorusWeight_def]
  abel

/-! ### Compatible strata -/

/-- **Compatibility in coordinates**: the stratum of Kostant's representative of length `r` is
compatible with `κ` for the `+` supports exactly when `ν = ν_r(κ)` has `ν₂ ≤ ν₁ + 1` and
`ν₁ ≤ 1`, that is, when `ν + ρ` is dominant. -/
theorem kostantRep_mem_plusCompatibleStrata_iff (r : Fin 4) (κ : Weight 2) :
    kostantRep r ∈ plusCompatibleStrata rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 κ) ↔
      (torusWeight r κ).2 1 ≤ (torusWeight r κ).2 0 + 1 ∧ (torusWeight r κ).2 0 ≤ 1 := by
  rw [mem_plusCompatibleStrata_iff_stratumTorusWeight, stratumTorusWeight_kostantRep,
    one_tmul_add_weylVector, tmul_mem_dominantChamber_iff (invOf_pos.2 two_pos),
    and_iff_right (isMinimalCosetRep_kostantRep_inv r)]
  simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp
  omega

/-- **The weight `ν = (0, -2)` is strictly dominant after the shift by `ρ`**: both simple coroots
are positive on `ν + ρ = (-1, -4)`, whatever the central coordinate. -/
theorem one_tmul_zero_neg_two_add_weylVector_mem_openDominantChamber (m : ℤ) :
    (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![0, -2]) + weylVector rootPairing base ∈
      openDominantChamber rootPairing base := by
  rw [one_tmul_add_weylVector, mem_openDominantChamber]
  intro i hi
  rcases (mem_base_support i).1 hi with rfl | rfl
  · rw [baseChange_coroot'_tmul, coroot'_difference_toGspCharacterLattice]
    norm_num
  · rw [baseChange_coroot'_tmul, coroot'_negativeLong_toGspCharacterLattice]
    norm_num

/-- **The weight `ν = (0, -2)` is regular**: `ν + ρ = (-1, -4)` lies on no wall, whatever the
central coordinate. -/
theorem isRegularWeight_one_tmul_zero_neg_two_add_weylVector (m : ℤ) :
    IsRegularWeight rootPairing
      ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![0, -2]) + weylVector rootPairing base) :=
  isRegularWeight_of_mem_openDominantChamber rootPairing base
    (one_tmul_zero_neg_two_add_weylVector_mem_openDominantChamber m)

/-- **The compatible strata of the weights of `ν = (0, -2)` for the `+` supports**: the weight
`κ_r(ν)` is compatible with the stratum of length `r` only. -/
theorem plusCompatibleStrata_bundleWeight_zero_neg_two (m : ℤ) (r : Fin 4) :
    plusCompatibleStrata rootPairing base leviSet shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (bundleWeight r (m, ![0, -2]))) =
      {kostantRep r} := by
  rw [← stratumBundleWeight_kostantRep]
  exact plusCompatibleStrata_stratumBundleWeight shortReflection_mul_self
    (isMinimalCosetRep_kostantRep_inv r)
    (one_tmul_zero_neg_two_add_weylVector_mem_openDominantChamber m)

/-- **The compatible strata of the weights of `ν = (0, -2)` for the `-` supports**: the weight
`κ_r(ν)` is compatible with the stratum of length `3 - r` only. -/
theorem minusCompatibleStrata_bundleWeight_zero_neg_two (m : ℤ) (r : Fin 4) :
    minusCompatibleStrata rootPairing base leviSet
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (bundleWeight r (m, ![0, -2]))) =
      {kostantRep r.rev} := by
  rw [← plusCompatibleStrata_serreDualWeight shortReflection_mem_parabolic
    (fun _ hv ↦ length_le_length_shortReflection hv), ← stratumBundleWeight_kostantRep,
    serreDualWeight_stratumBundleWeight_kostantRep, stratumBundleWeight_kostantRep]
  simpa using plusCompatibleStrata_bundleWeight_zero_neg_two (-m + 2) r.rev

/-! ### The cocharacters `t₁` and `t₂` -/

/-- **The cocharacter `t₁`**, `z₁ = p⁻¹`, `z₂ = p⁻²`, `t = p⁻²`: its value at `p` is
`diag(p⁻¹, p⁻², 1, p⁻¹)` in the antidiagonal symplectic basis. Boxer and Pilloni write it
`(0, -1; -1)`. -/
def klingenSlopeCocharacter : (ULift.{0} (Fin 2) → ℤ) × ℤ :=
  (fun i ↦ ![-1, -2] i.down, -2)

/-- **The cocharacter `t₂`**, `z₁ = z₂ = t = p⁻¹`: its value at `p` is `diag(p⁻¹, p⁻¹, 1, 1)` in
the antidiagonal symplectic basis. Boxer and Pilloni write it `(-1/2, -1/2; -1/2)`. -/
def siegelSlopeCocharacter : (ULift.{0} (Fin 2) → ℤ) × ℤ :=
  (fun _ ↦ -1, -1)

/-- The exponents of `z₁` and `z₂` in `t₁` are `-1` and `-2`. -/
@[simp]
theorem klingenSlopeCocharacter_fst_apply (i : ULift.{0} (Fin 2)) :
    klingenSlopeCocharacter.1 i = ![-1, -2] i.down :=
  (rfl)

/-- The exponent of `t` in `t₁` is `-2`. -/
@[simp]
theorem klingenSlopeCocharacter_snd : klingenSlopeCocharacter.2 = -2 :=
  (rfl)

/-- The exponents of `z₁` and `z₂` in `t₂` are `-1`. -/
@[simp]
theorem siegelSlopeCocharacter_fst_apply (i : ULift.{0} (Fin 2)) :
    siegelSlopeCocharacter.1 i = -1 :=
  (rfl)

/-- The exponent of `t` in `t₂` is `-1`. -/
@[simp]
theorem siegelSlopeCocharacter_snd : siegelSlopeCocharacter.2 = -1 :=
  (rfl)

/-- `t₁` is dominant for the base of Boxer and Pilloni: both simple roots are nonnegative on it. -/
theorem one_tmul_klingenSlopeCocharacter_mem_dominantChamber :
    (1 : ℚ) ⊗ₜ[ℤ] klingenSlopeCocharacter ∈ dominantChamber rootPairing.flip base.flip := by
  rw [tmul_mem_dominantChamber_flip_iff one_pos]
  simp

/-- `t₂` is dominant for the base of Boxer and Pilloni: both simple roots are nonnegative on it. -/
theorem one_tmul_siegelSlopeCocharacter_mem_dominantChamber :
    (1 : ℚ) ⊗ₜ[ℤ] siegelSlopeCocharacter ∈ dominantChamber rootPairing.flip base.flip := by
  rw [tmul_mem_dominantChamber_flip_iff one_pos]
  simp

/-- **The slope along `t₁`**: the linear form `λ ↦ ⟨λ, t₁⟩` on the rational weight space. -/
noncomputable def klingenSlope : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ) →ₗ[ℚ] ℚ :=
  rootPairing.toLinearMap.flip ((1 : ℚ) ⊗ₜ[ℤ] klingenSlopeCocharacter)

/-- **The slope along `t₂`**: the linear form `λ ↦ ⟨λ, t₂⟩` on the rational weight space. -/
noncomputable def siegelSlope : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ) →ₗ[ℚ] ℚ :=
  rootPairing.toLinearMap.flip ((1 : ℚ) ⊗ₜ[ℤ] siegelSlopeCocharacter)

/-- The slope along `t₁` is the pairing with `t₁`. -/
theorem klingenSlope_apply (x : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)) :
    klingenSlope x = rootPairing.toLinearMap x ((1 : ℚ) ⊗ₜ[ℤ] klingenSlopeCocharacter) :=
  (rfl)

/-- The slope along `t₂` is the pairing with `t₂`. -/
theorem siegelSlope_apply (x : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)) :
    siegelSlope x = rootPairing.toLinearMap x ((1 : ℚ) ⊗ₜ[ℤ] siegelSlopeCocharacter) :=
  (rfl)

/-- The slope of `a ⊗ (m, u)` along `t₁` is `a (-2m - u₁ - 2u₂)`. -/
@[simp]
theorem klingenSlope_tmul (a : ℚ) (wt : Weight 2) :
    klingenSlope (a ⊗ₜ[ℤ] toGspCharacterLattice 2 wt) =
      a * (-2 * wt.1 - wt.2 0 - 2 * wt.2 1 : ℤ) := by
  rw [klingenSlope_apply, toLinearMap_tmul_tmul, mul_one]
  congr 2
  simp
  ring

/-- The slope of `a ⊗ (m, u)` along `t₂` is `a (-m - u₁ - u₂)`. -/
@[simp]
theorem siegelSlope_tmul (a : ℚ) (wt : Weight 2) :
    siegelSlope (a ⊗ₜ[ℤ] toGspCharacterLattice 2 wt) = a * (-wt.1 - wt.2 0 - wt.2 1 : ℤ) := by
  rw [siegelSlope_apply, toLinearMap_tmul_tmul, mul_one]
  congr 2
  simp
  ring

/-- **The slope along `t₁` is monotone for cone dominance**, since `t₁` is nonnegative on the
simple roots. -/
theorem klingenSlope_le_of_rootConeLE {x y : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)}
    (h : rootPairing.rootConeLE base x y) : klingenSlope x ≤ klingenSlope y :=
  rootPairing.toLinearMap_apply_le_of_rootConeLE base h
    (by simpa using one_tmul_klingenSlopeCocharacter_mem_dominantChamber)

/-- **The slope along `t₂` is monotone for cone dominance**, since `t₂` is nonnegative on the
simple roots. -/
theorem siegelSlope_le_of_rootConeLE {x y : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)}
    (h : rootPairing.rootConeLE base x y) : siegelSlope x ≤ siegelSlope y :=
  rootPairing.toLinearMap_apply_le_of_rootConeLE base h
    (by simpa using one_tmul_siegelSlopeCocharacter_mem_dominantChamber)

/-! ### The sharp bounds -/

/-- **The bounds `A_w` on `t₂`**: for `κ = (m, (k₁, k₂))` the four weights
`A_w = w⁻¹ w₀,M (κ + ρ) + ρ` take the values `3 - m - k₁ - k₂, 1 - m - k₁, 1 - m - k₁, -m` on
`t₂`; for `m = -k₁ - k₂` these are `3, k₂ + 1, k₂ + 1, k₁ + k₂`. -/
theorem siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector
    (r : Fin 4) (m k₁ k₂ : ℤ) :
    siegelSlope (((kostantRep r)⁻¹ * shortReflection) •
            ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂]) + weylVector rootPairing base) +
          weylVector rootPairing base) =
      (![3 - m - k₁ - k₂, 1 - m - k₁, 1 - m - k₁, -m] r : ℤ) := by
  rw [inv_kostantRep_mul_shortReflection_smul_add_weylVector,
    siegelSlope_tmul, one_mul]
  congr 1
  fin_cases r <;> simp <;> ring

/-- **The bounds `A_w` on `t₁`**: for `κ = (m, (k₁, k₂))` the four weights
`A_w = w⁻¹ w₀,M (κ + ρ) + ρ` take the values `3 - 2m - 2k₁ - k₂` (twice) and `-2m - k₁` (twice)
on `t₁`; for `m = -k₁ - k₂` these are `k₂ + 3, k₂ + 3, k₁ + 2k₂, k₁ + 2k₂`. -/
theorem klingenSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector
    (r : Fin 4) (m k₁ k₂ : ℤ) :
    klingenSlope (((kostantRep r)⁻¹ * shortReflection) •
            ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂]) + weylVector rootPairing base) +
          weylVector rootPairing base) =
      (![3 - 2 * m - 2 * k₁ - k₂, 3 - 2 * m - 2 * k₁ - k₂, -2 * m - k₁, -2 * m - k₁] r : ℤ) := by
  rw [inv_kostantRep_mul_shortReflection_smul_add_weylVector,
    klingenSlope_tmul, one_mul]
  congr 1
  fin_cases r <;> simp <;> ring

/-- **The stratum of length `1` is not compatible with `κ = (m, (k₁, k₂))` when `k₂ > 2`**, for the
`+` supports: the first derived coordinate `k₂ - 1` of `ν₁(κ)` is then greater than `1`. -/
theorem kostantRep_one_notMem_plusCompatibleStrata {k₁ k₂ : ℤ} (h₂ : 2 < k₂) (m : ℤ) :
    kostantRep 1 ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
      ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) := by
  rw [kostantRep_mem_plusCompatibleStrata_iff]
  simp
  omega

/-- **The strict slope condition from the bounds `A_w`**: for `κ = (m, (k₁, k₂))` with
`k₁ + 1 ≥ k₂ > 2`, a `t₂`-slope `s` lies strictly below the value on `t₂` of the bound `A_w` of
every stratum `w` that is not compatible with `κ` for the `+` supports exactly when
`s < 1 - m - k₁`; for `m = -k₁ - k₂` this is `s < k₂ + 1`. -/
theorem forall_lt_siegelSlope_iff {k₁ k₂ : ℤ} (h₁ : k₂ ≤ k₁ + 1)
    (h₂ : 2 < k₂) (m : ℤ) (s : ℚ) :
    (∀ w : rootPairing.weylGroup,
        (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ →
        w ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) →
        s < siegelSlope ((w⁻¹ * shortReflection) •
              ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂]) +
                weylVector rootPairing base) + weylVector rootPairing base)) ↔
      s < (1 - m - k₁ : ℤ) := by
  refine ⟨fun h ↦ ?_, fun hs w hw hwC ↦ ?_⟩
  · have := h (kostantRep 1) (isMinimalCosetRep_kostantRep_inv 1)
      (kostantRep_one_notMem_plusCompatibleStrata h₂ m)
    rwa [siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector] at this
  · obtain ⟨r, rfl⟩ := isMinimalCosetRep_inv_iff.1 hw
    rw [kostantRep_mem_plusCompatibleStrata_iff] at hwC
    rw [siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector]
    refine hs.trans_le (Int.cast_le.2 ?_)
    fin_cases r <;> simp at hwC ⊢ <;> omega

/-- **The strict slope condition after a shift by `3`**: under the hypotheses of
`TauCeti.SiegelThreefold.forall_lt_siegelSlope_iff`, `s + 3` lies strictly
below the value on `t₂` of the bound `A_w` of every stratum not compatible with `κ` for the `+`
supports exactly when `s < -2 - m - k₁`; for `m = -k₁ - k₂` this is `s < k₂ - 2`. -/
theorem forall_add_three_lt_siegelSlope_iff {k₁ k₂ : ℤ}
    (h₁ : k₂ ≤ k₁ + 1) (h₂ : 2 < k₂) (m : ℤ) (s : ℚ) :
    (∀ w : rootPairing.weylGroup,
        (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ →
        w ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) →
        s + 3 < siegelSlope ((w⁻¹ * shortReflection) •
              ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂]) +
                weylVector rootPairing base) + weylVector rootPairing base)) ↔
      s < (-2 - m - k₁ : ℤ) := by
  rw [forall_lt_siegelSlope_iff h₁ h₂]
  push_cast
  constructor <;> intro h <;> linarith

/-! ### The bounds before the comparison -/

/-- **The weights `a_w = w⁻¹ w₀,M κ`**: on the strata of lengths `0, 1, 2, 3`, the lattice weight
`κ = (m, u)` gives `(u₂, u₁)`, `(-u₂, u₁)`, `(u₁, -u₂)` and `(-u₁, -u₂)` in derived coordinates,
with the central coordinate of `κ`. -/
theorem inv_kostantRep_mul_shortReflection_smul_tmul (r : Fin 4) (κ : Weight 2) :
    ((kostantRep r)⁻¹ * shortReflection) • (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 κ =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![(κ.1, ![κ.2 1, κ.2 0]), (κ.1 + κ.2 1, ![-κ.2 1, κ.2 0]),
          (κ.1 + κ.2 1, ![κ.2 0, -κ.2 1]), (κ.1 + κ.2 0 + κ.2 1, ![-κ.2 0, -κ.2 1])] r) := by
  have h₀ := inv_kostantRep_mul_shortReflection_smul_add_weylVector r 0
  rw [map_zero, tmul_zero, zero_add] at h₀
  have h := inv_kostantRep_mul_shortReflection_smul_add_weylVector r κ
  rw [smul_add, add_assoc, h₀, ← eq_sub_iff_add_eq, ← tmul_sub, ← map_sub] at h
  rw [h]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp
  all_goals ring

/-- **The shifts `w⁻¹ 2ρ_nc`**: on the strata of lengths `0, 1, 2, 3` they are `(-3, -3)`,
`(3, -3)`, `(-3, 3)` and `(3, 3)` in derived coordinates, of central coordinate `0`. -/
theorem inv_kostantRep_smul_twoParabolicWeylVector (r : Fin 4) :
    (kostantRep r)⁻¹ • twoParabolicWeylVector rootPairing base leviSet =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![3, 0, 0, -3] r, ![![-3, -3], ![3, -3], ![-3, 3], ![3, 3]] r) := by
  rw [← smul_twoParabolicWeylVector rootPairing base leviSet shortReflection_mem_parabolic,
    ← mul_smul, twoParabolicWeylVector_base, inv_kostantRep_mul_shortReflection_smul_tmul]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp

/-- **The bounds `a_w` on `t₂`**: for `κ = (m, (k₁, k₂))` the four weights `a_w = w⁻¹ w₀,M κ`
take the values `-m - k₁ - k₂, -m - k₁, -m - k₁, -m` on `t₂`; for `m = -k₁ - k₂` these are
`0, k₂, k₂, k₁ + k₂`. -/
theorem siegelSlope_inv_kostantRep_mul_shortReflection_smul (r : Fin 4) (m k₁ k₂ : ℤ) :
    siegelSlope (((kostantRep r)⁻¹ * shortReflection) •
          (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) =
      (![-m - k₁ - k₂, -m - k₁, -m - k₁, -m] r : ℤ) := by
  rw [inv_kostantRep_mul_shortReflection_smul_tmul, siegelSlope_tmul, one_mul]
  congr 1
  fin_cases r <;> simp <;> ring

/-- **The shifts `w⁻¹ 2ρ_nc` on `t₂`**: on the strata of lengths `0, 1, 2, 3` the weights
`w⁻¹ 2ρ_nc` take the values `3, 0, 0, -3` on `t₂`. -/
theorem siegelSlope_inv_kostantRep_smul_twoParabolicWeylVector (r : Fin 4) :
    siegelSlope ((kostantRep r)⁻¹ • twoParabolicWeylVector rootPairing base leviSet) =
      (![3, 0, 0, -3] r : ℤ) := by
  rw [inv_kostantRep_smul_twoParabolicWeylVector, siegelSlope_tmul, one_mul]
  congr 1
  fin_cases r <;> simp

/-- **The threshold `a_1(s₀ · κ)` on `t₂`**: for `κ = (m, (k₁, k₂))`, the weight `s₀ (s₀ · κ)`,
the algebraic bound at the dot translate `s₀ · κ` on the stratum of length `0`, takes the value
`-m - k₁ - k₂` on `t₂`, the same as `κ`: it differs from `κ` by the root `e₁ - e₂` of the Siegel
Levi, which pairs trivially with `t₂`. -/
theorem siegelSlope_shortReflection_smul_dotAction_shortReflection (m k₁ k₂ : ℤ) :
    siegelSlope (shortReflection • dotAction rootPairing base shortReflection
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂]))) = (-m - k₁ - k₂ : ℤ) := by
  rw [dotAction_def, smul_sub, smul_smul, shortReflection_mul_self, one_smul, map_sub, map_add,
    weylVector_base, shortReflection_smul_tmul, siegelSlope_tmul, siegelSlope_tmul,
    siegelSlope_tmul]
  simp

/-- **The slope condition from the bounds `a_w` and `a_w + w⁻¹ 2ρ_nc`**: for `κ = (m, (k₁, k₂))`
with `k₁ + 1 ≥ k₂ > 2`, a `t₂`-slope `s` lies strictly below the value on `t₂` of one of `a_w`
and `a_w + w⁻¹ 2ρ_nc` for every stratum `w` that is not compatible with `κ` for the `+` supports
exactly when `s < -m - k₁`; for `m = -k₁ - k₂` this is `s < k₂`, one less than the condition
`TauCeti.SiegelThreefold.forall_lt_siegelSlope_iff` from the bounds
`A_w`. -/
theorem forall_lt_or_lt_siegelSlope_iff {k₁ k₂ : ℤ} (h₁ : k₂ ≤ k₁ + 1)
    (h₂ : 2 < k₂) (m : ℤ) (s : ℚ) :
    (∀ w : rootPairing.weylGroup,
        (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ →
        w ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) →
        s < siegelSlope ((w⁻¹ * shortReflection) •
            (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) ∨
          s < siegelSlope ((w⁻¹ * shortReflection) •
              (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂]) +
            w⁻¹ • twoParabolicWeylVector rootPairing base leviSet)) ↔
      s < (-m - k₁ : ℤ) := by
  simp only [map_add]
  refine ⟨fun h ↦ ?_, fun hs w hw hwC ↦ ?_⟩
  · have := h (kostantRep 1) (isMinimalCosetRep_kostantRep_inv 1)
      (kostantRep_one_notMem_plusCompatibleStrata h₂ m)
    rw [siegelSlope_inv_kostantRep_mul_shortReflection_smul,
      siegelSlope_inv_kostantRep_smul_twoParabolicWeylVector] at this
    simpa using this
  · obtain ⟨r, rfl⟩ := isMinimalCosetRep_inv_iff.1 hw
    rw [kostantRep_mem_plusCompatibleStrata_iff] at hwC
    rw [siegelSlope_inv_kostantRep_mul_shortReflection_smul,
      siegelSlope_inv_kostantRep_smul_twoParabolicWeylVector]
    left
    refine hs.trans_le (Int.cast_le.2 ?_)
    fin_cases r <;> simp at hwC ⊢ <;> omega

/-! ### The slope tests -/

/-- **The `t₂`-slope test for the small-slope region**: for `κ = (m, (k₁, k₂))` with
`k₂ ≤ k₁ + 1`, every slope `λ` whose value on `t₂` is less than `1 - m - k₁` lies in the
small-slope region of `κ` for the `+` supports. For `m = -k₁ - k₂` the test reads
`⟨λ, t₂⟩ < k₂ + 1`. -/
theorem mem_plusSmallSlopeRegion_of_siegelSlope_lt {k₁ k₂ : ℤ} (h : k₂ ≤ k₁ + 1) {m : ℤ}
    {s : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)} (hs : siegelSlope s < (1 - m - k₁ : ℤ)) :
    s ∈ plusSmallSlopeRegion rootPairing base leviSet shortReflection
      ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) := by
  rw [mem_plusSmallSlopeRegion]
  intro w hw hwC hle
  obtain ⟨r, rfl⟩ := isMinimalCosetRep_inv_iff.1 hw
  rw [kostantRep_mem_plusCompatibleStrata_iff] at hwC
  have hA := (siegelSlope_le_of_rootConeLE hle).trans_lt hs
  rw [siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector, Int.cast_lt] at hA
  fin_cases r <;> simp at hwC hA <;> omega

/-- **The `t₂`-slope test for the strongly small-slope region**: for `κ = (m, (k₁, k₂))` with
`k₂ ≤ k₁ + 1`, every slope `λ` whose value on `t₂` is less than `-m - k₁` lies in the strongly
small-slope region of `κ` for the `+` supports. For `m = -k₁ - k₂` the test reads
`⟨λ, t₂⟩ < k₂`. -/
theorem mem_plusStronglySmallSlopeRegion_of_siegelSlope_lt {k₁ k₂ : ℤ} (h : k₂ ≤ k₁ + 1) {m : ℤ}
    {s : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)} (hs : siegelSlope s < (-m - k₁ : ℤ)) :
    s ∈ plusStronglySmallSlopeRegion rootPairing base leviSet shortReflection
      ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) := by
  rw [mem_plusStronglySmallSlopeRegion]
  rintro w hw hwC ⟨ha, hb⟩
  obtain ⟨r, rfl⟩ := isMinimalCosetRep_inv_iff.1 hw
  rw [kostantRep_mem_plusCompatibleStrata_iff] at hwC
  have ha' := (siegelSlope_le_of_rootConeLE ha).trans_lt hs
  have hb' := (siegelSlope_le_of_rootConeLE hb).trans_lt hs
  rw [siegelSlope_inv_kostantRep_mul_shortReflection_smul, Int.cast_lt] at ha'
  rw [map_add, siegelSlope_inv_kostantRep_mul_shortReflection_smul,
    siegelSlope_inv_kostantRep_smul_twoParabolicWeylVector, ← Int.cast_add, Int.cast_lt] at hb'
  fin_cases r <;> simp at hwC ha' hb' <;> omega

/-! ### The cocharacters in the antidiagonal basis -/

/-- **The values of the cocharacters lie in `GSp₄`**: the value at a unit `p` of the cocharacter
`(e, s)`, the matrix `diag(p^{e₁}, p^{e₂}, p^{s - e₂}, p^{s - e₁})` in the antidiagonal symplectic
basis, is a similitude of the antidiagonal form with multiplier `p^s`. For `t₁` this is
`diag(p⁻¹, p⁻², 1, p⁻¹)`, with multiplier `p⁻²`. -/
theorem mk_diagonal_zpow_mem_pointsSubgroup {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (t : (ULift.{0} (Fin 2) → ℤ) × ℤ) (p : Aˣ) :
    (GeneralLinearGroup.diagonal (![p ^ t.1 ⟨0⟩, p ^ t.1 ⟨1⟩, p ^ (t.2 - t.1 ⟨1⟩),
        p ^ (t.2 - t.1 ⟨0⟩)] : Fin (2 + 2) → Aˣ), p ^ t.2) ∈
      ConstantFormSimilitude.pointsSubgroup R (2 + 2) (JAntidiag 2 R) A := by
  rw [ConstantFormSimilitude.mk_diagonal_mem_pointsSubgroup_JAntidiag_two_iff,
    ← _root_.zpow_add, ← _root_.zpow_add, add_sub_cancel, add_sub_cancel]
  exact ⟨rfl, rfl⟩

/-- **`diag(p⁻¹, p⁻², 1, p)` is not in `GSp₄`** unless `p² = 1`: it is a similitude of the
antidiagonal form for no multiplier `c`, since the products `p⁻¹ · p = 1` and `p⁻² · 1` of its
paired entries differ. -/
theorem mk_diagonal_notMem_pointsSubgroup_of_sq_ne_one {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {p : Aˣ} (hp : p ^ 2 ≠ 1) (c : Aˣ) :
    (GeneralLinearGroup.diagonal (![p⁻¹, p⁻¹ ^ 2, 1, p] : Fin (2 + 2) → Aˣ), c) ∉
      ConstantFormSimilitude.pointsSubgroup R (2 + 2) (JAntidiag 2 R) A := by
  rw [ConstantFormSimilitude.mk_diagonal_mem_pointsSubgroup_JAntidiag_two_iff, inv_mul_cancel,
    mul_one, inv_pow]
  rintro ⟨rfl, h⟩
  exact hp (inv_eq_one.1 h)

/-! ### The weight `(5, 3; -8)` -/

/-- **The bounds `A_w` of `κ = (5, 3; -8)`**: `κ + ρ = (4, 1)` and `w₀,M (κ + ρ) = (1, 4)` in
derived coordinates, and on the strata of lengths `0, 1, 2, 3` the bounds are
`(0, 2), (-2, 2), (3, -3), (-5, -3)` in derived coordinates, all of central coordinate `-8`. -/
theorem inv_kostantRep_mul_shortReflection_smul_add_weylVector_five_three (r : Fin 4) :
    ((kostantRep r)⁻¹ * shortReflection) •
        ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) + weylVector rootPairing base) +
        weylVector rootPairing base =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![-5, -4, -4, 0] r, ![![0, 2], ![-2, 2], ![3, -3], ![-5, -3]] r) := by
  rw [inv_kostantRep_mul_shortReflection_smul_add_weylVector]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp

/-- **The values on `t₁` of the bounds `A_w` of `κ = (5, 3; -8)`** are `6, 6, 11, 11` on the
strata of lengths `0, 1, 2, 3`. -/
theorem klingenSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector_five_three
    (r : Fin 4) :
    klingenSlope (((kostantRep r)⁻¹ * shortReflection) •
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) + weylVector rootPairing base) +
        weylVector rootPairing base) = (![6, 6, 11, 11] r : ℤ) := by
  rw [klingenSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector]
  fin_cases r <;> norm_num

/-- **The values on `t₂` of the bounds `A_w` of `κ = (5, 3; -8)`** are `3, 4, 4, 8` on the
strata of lengths `0, 1, 2, 3`. -/
theorem siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector_five_three
    (r : Fin 4) :
    siegelSlope (((kostantRep r)⁻¹ * shortReflection) •
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) + weylVector rootPairing base) +
        weylVector rootPairing base) = (![3, 4, 4, 8] r : ℤ) := by
  rw [siegelSlope_inv_kostantRep_mul_shortReflection_smul_add_weylVector]
  fin_cases r <;> norm_num

/-- **The bounds `A_w` of `κ = (5, 3; -8)` on the cocharacter `((-1, -2), -1)`** are
`1, 2, 7, 11` on the strata of lengths `0, 1, 2, 3`, not the values `6, 6, 11, 11` they take on
`t₁`. This cocharacter is what one gets by reading `diag(p⁻¹, p⁻², 1, p)` as
`diag(z₁, z₂, t/z₁, t/z₂)`, in the order of the basis of `JFin` instead of the antidiagonal one. -/
theorem toLinearMap_inv_kostantRep_mul_shortReflection_smul_add_weylVector_five_three
    (r : Fin 4) :
    rootPairing.toLinearMap
        (((kostantRep r)⁻¹ * shortReflection) •
            ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) + weylVector rootPairing base) +
          weylVector rootPairing base)
        ((1 : ℚ) ⊗ₜ[ℤ] ((fun i ↦ ![-1, -2] i.down, -1) : (ULift.{0} (Fin 2) → ℤ) × ℤ)) =
      (![1, 2, 7, 11] r : ℤ) := by
  rw [inv_kostantRep_mul_shortReflection_smul_add_weylVector_five_three, toLinearMap_tmul_tmul]
  fin_cases r <;> simp

/-- **The bounds `a_w` of `κ = (5, 3; -8)`**: on the strata of lengths `0, 1, 2, 3` the weights
`a_w = w⁻¹ w₀,M κ` are `(3, 5), (-3, 5), (5, -3), (-5, -3)` in derived coordinates, all of central
coordinate `-8`. -/
theorem inv_kostantRep_mul_shortReflection_smul_five_three (r : Fin 4) :
    ((kostantRep r)⁻¹ * shortReflection) • (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![-8, -5, -5, 0] r, ![![3, 5], ![-3, 5], ![5, -3], ![-5, -3]] r) := by
  rw [inv_kostantRep_mul_shortReflection_smul_tmul]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp

/-- **The bounds `a_w + w⁻¹ 2ρ_nc` of `κ = (5, 3; -8)`**: on the strata of lengths `0, 1, 2, 3` the
weights `w⁻¹ w₀,M κ + w⁻¹ 2ρ_nc` are `(0, 2), (0, 2), (2, 0), (-2, 0)` in derived coordinates, all
of central coordinate `-8`. -/
theorem
  inv_kostantRep_mul_shortReflection_smul_add_inv_kostantRep_smul_twoParabolicWeylVector_five_three
    (r : Fin 4) :
    ((kostantRep r)⁻¹ * shortReflection) • (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) +
        (kostantRep r)⁻¹ • twoParabolicWeylVector rootPairing base leviSet =
      (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2
        (![-5, -5, -5, -3] r, ![![0, 2], ![0, 2], ![2, 0], ![-2, 0]] r) := by
  rw [inv_kostantRep_mul_shortReflection_smul_five_three,
    inv_kostantRep_smul_twoParabolicWeylVector, ← tmul_add, ← map_add]
  congr 2
  fin_cases r <;> ext i <;> try fin_cases i
  all_goals simp

/-- **The shifted slope condition at `κ = (5, 3; -8)`** is `s < 1`. The stratum of length `0`, with
shifted bound `0`, is compatible with `κ` and so excluded; the other strata have the shifted bounds
`1, 1, 5`. So the slope `0` is admitted and the slope `1` is not. -/
theorem forall_add_three_lt_siegelSlope_five_three (s : ℚ) :
    (∀ w : rootPairing.weylGroup,
        (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ →
        w ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3])) →
        s + 3 < siegelSlope ((w⁻¹ * shortReflection) •
              ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) +
                weylVector rootPairing base) + weylVector rootPairing base)) ↔
      s < 1 := by
  rw [forall_add_three_lt_siegelSlope_iff (by norm_num) (by norm_num)]
  norm_num

/-- **The slope condition from the bounds `A_w` at `κ = (5, 3; -8)`** is `s < 4`: the stratum of
length `0`, with bound `3`, is compatible with `κ` and so excluded, and the other strata have the
bounds `4, 4, 8`. -/
theorem forall_lt_siegelSlope_five_three (s : ℚ) :
    (∀ w : rootPairing.weylGroup,
        (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ →
        w ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3])) →
        s < siegelSlope ((w⁻¹ * shortReflection) •
              ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) +
                weylVector rootPairing base) + weylVector rootPairing base)) ↔
      s < 4 := by
  rw [forall_lt_siegelSlope_iff (by norm_num) (by norm_num)]
  norm_num

/-- **The slope condition from the bounds `a_w` and `a_w + w⁻¹ 2ρ_nc` at `κ = (5, 3; -8)`** is
`s < 3`: on `t₂`, `a_{s₁} = (-3, 5)` and `a_{s₁} + s₁ 2ρ_nc = (0, 2)` both have the value `3`, one
less than `A_{s₁} = (-2, 2)`, so the slope `3` is admitted by the bounds `A_w` only. -/
theorem forall_lt_or_lt_siegelSlope_five_three (s : ℚ) :
    (∀ w : rootPairing.weylGroup,
        (weylCoxeterSystem rootPairing base).IsMinimalCosetRep leviSet w⁻¹ →
        w ∉ plusCompatibleStrata rootPairing base leviSet shortReflection
          ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3])) →
        s < siegelSlope ((w⁻¹ * shortReflection) •
            (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3])) ∨
          s < siegelSlope ((w⁻¹ * shortReflection) •
              (1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (-8, ![5, 3]) +
            w⁻¹ • twoParabolicWeylVector rootPairing base leviSet)) ↔
      s < 3 := by
  rw [forall_lt_or_lt_siegelSlope_iff (by norm_num) (by norm_num)]
  norm_num

end TauCeti.SiegelThreefold
