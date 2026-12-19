/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HigherColeman.BGGExclusion
public import TauCeti.NumberTheory.HigherColeman.SiegelThreefold.SlopeBound

/-!
# The BGG exclusion region of the Siegel threefold

This file evaluates the BGG exclusion region `TauCeti.plusBGGSafeRegion` on the Siegel threefold,
with the conventions of `TauCeti.NumberTheory.HigherColeman.SiegelThreefold`: the Siegel Levi has
Weyl group `W_M = {1, s₀}` with `w₀,M = s₀`, so the BGG spectral sequence has one nonidentity
column, that of `v = s₀`.

On the stratum `w = 1` of length `0`, the two thresholds of this column are the algebraic bounds
`a_1(s₀ · κ) = s₀ (s₀ · κ)` and `a_1(s₀ · κ) + 2ρ_nc` at the dot translate. For a lattice weight
`κ = (m, (k₁, k₂))` they take the values `-m - k₁ - k₂` and `3 - m - k₁ - k₂` on the cocharacter
`t₂ = diag(p⁻¹, p⁻¹, 1, 1)`, since `t₂` pairs trivially with the root `e₁ - e₂` of the Levi; for
`m = -k₁ - k₂` these are `0` and `3`. So a slope `λ` with `⟨λ, t₂⟩ < 3 - m - k₁ - k₂` lies in the
`+` BGG exclusion region of `κ` on this stratum
(`TauCeti.SiegelThreefold.mem_plusBGGSafeRegion_kostantRep_zero_of_siegelSlope_lt`); for
`m = -k₁ - k₂` the test reads `⟨λ, t₂⟩ < 3`, which is the value on `t₂` of the sharp bound `A_1` of
the identity stratum.

## Main results

* `TauCeti.SiegelThreefold.siegelSlope_shortReflection_smul_dotAction_shortReflection`: the value
  `-m - k₁ - k₂` of `a_1(s₀ · κ)` on `t₂`.
* `TauCeti.SiegelThreefold.mem_plusBGGSafeRegion_kostantRep_zero_of_siegelSlope_lt`: the
  `t₂`-slope test for the `+` BGG exclusion region on the stratum of length `0`.

## References

* G. Boxer and V. Pilloni, *Higher Coleman theory*, §5.14.3, Theorem 6.8.3 and Corollary 6.8.4.
-/

public section

open TensorProduct

namespace TauCeti.SiegelThreefold

open GLSymplecticFin SymplecticSimilitude RootPairing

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

/-- **The `t₂`-slope test for the BGG exclusion region** on the stratum of length `0`: for
`κ = (m, (k₁, k₂))`, every slope `λ` whose value on `t₂` is less than `3 - m - k₁ - k₂` lies in
the `+` BGG exclusion region of `κ` on this stratum, as it fails the second threshold
`a_1(s₀ · κ) + 2ρ_nc` of the column `s₀`. For `m = -k₁ - k₂` the test reads `⟨λ, t₂⟩ < 3`. -/
theorem mem_plusBGGSafeRegion_kostantRep_zero_of_siegelSlope_lt {m k₁ k₂ : ℤ}
    {s : ℚ ⊗[ℤ] ((ULift.{0} (Fin 2) →₀ ℤ) × ℤ)} (hs : siegelSlope s < (3 - m - k₁ - k₂ : ℤ)) :
    s ∈ plusBGGSafeRegion rootPairing base leviSet shortReflection (kostantRep 0)
      ((1 : ℚ) ⊗ₜ[ℤ] toGspCharacterLattice 2 (m, ![k₁, k₂])) := by
  rw [mem_plusBGGSafeRegion_iff_smul_dotAction shortReflection_mul_self]
  rintro v hv hv1 ⟨-, h⟩
  obtain rfl := (eq_one_or_eq_shortReflection_of_mem_parabolic hv).resolve_left hv1
  have h' := (siegelSlope_le_of_rootConeLE h).trans_lt hs
  rw [map_add, siegelSlope_inv_kostantRep_smul_twoParabolicWeylVector, kostantRep_zero, inv_one,
    one_mul, siegelSlope_shortReflection_smul_dotAction_shortReflection, ← Int.cast_add,
    Int.cast_lt] at h'
  simp at h'
  omega

end TauCeti.SiegelThreefold
