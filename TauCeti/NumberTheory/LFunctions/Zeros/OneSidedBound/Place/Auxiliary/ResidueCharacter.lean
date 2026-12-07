/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
import TauCeti.NumberTheory.NumberField.Ideal.ResidueCharacter.Basic

/-!
# Residue characters at the auxiliary places

Let `D` be admissible data, `E` its cyclotomic host and `πM` the stored quadratic norm witness
of the principal level `p₀ p₁`. The auxiliary places are the finite places of `E` containing
the conjugate of `πM` (`TauCeti.OneSidedBound.AdmissibleData.auxiliaryPrimePlaces`). Because
`p₀` and `p₁` are `1` modulo `q₂²`, each auxiliary residue field carries a character of order
`q₂²`. This file fixes one such family, principal at the other finite places, and its `q₂`th
power `ω`.

## Main definitions

* `TauCeti.OneSidedBound.AdmissibleData.auxiliaryResidueCharSq`: residue characters of order
  `q₂²` at the auxiliary places and principal elsewhere.
* `TauCeti.OneSidedBound.AdmissibleData.auxiliaryResidueChar`: their `q₂`th powers `ω`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.orderOf_auxiliaryResidueChar`: `ω` has order `q₂` at
  every auxiliary place, and `auxiliaryResidueChar_of_notMem`: it is principal elsewhere.
* `TauCeti.OneSidedBound.AdmissibleData.auxiliaryResidueChar_pow_q₂`: `ω ^ q₂ = 1` at every
  place.
* `TauCeti.OneSidedBound.AdmissibleData.auxiliaryResidueChar_apply_eq_one_of_pow_q₁_eq_one`:
  `ω` is trivial on the `q₁`-torsion of every residue field, because `q₁` divides `q₂`.

## Provenance

The characters follow `New.Data.chiMLocal`, `New.Data.orderOf_chiMLocal`,
`New.Data.chiMLocal_apply_eq_one_of_pow_q₁_eq_one` (the torsion argument) and
`New.Data.chiMLocal_zpow_mul_pow_eq_one` in `New/Derivatives/Field/ChosenPlaces.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit `72fead1` (Apache 2.0,
Copyright 2026 Anthropic, PBC), restated on the auxiliary places of the actual host.
-/

public noncomputable section

open Ideal IsDedekindDomain NumberField
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

private theorem q₂_ne_zero : P.q₂ (22 * D.e) ≠ 0 := by
  rw [P.q₂_def]
  exact pow_ne_zero _ (Nat.mul_ne_zero P.q₀_pos.ne' P.prime_d.ne_zero)

/-- The principal level `p₀ p₁` lies in the ideal of the auxiliary level factor. -/
private theorem natCast_level_mem_span :
    ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) ∈ span {D.auxiliaryLevelFactor} :=
  mem_span_singleton.mpr ⟨_, by rw [Nat.cast_mul, ← D.auxiliaryLevelFactor_mul]⟩

/-- Every rational prime dividing the principal level `p₀ p₁` is `1` modulo `q₂²`. -/
private theorem sq_q₂_dvd_sub_one {p : ℕ} (hp : p.Prime) (hpM : p ∣ D.p₀ * D.p₁) :
    1 * P.q₂ (22 * D.e) ^ 2 ∣ p - 1 := by
  rw [one_mul]
  rcases hp.dvd_mul.mp hpM with h | h
  · rw [(Nat.prime_dvd_prime_iff_eq hp D.prime_p₀).mp h]
    exact (Nat.modEq_iff_dvd' D.prime_p₀.one_le).mp D.p₀_modEq.symm
  · rw [(Nat.prime_dvd_prime_iff_eq hp D.prime_p₁).mp h]
    exact (Nat.modEq_iff_dvd' D.prime_p₁.one_le).mp D.p₁_modEq.symm

private theorem exists_auxiliaryResidueCharSq :
    ∃ ω : (v : HeightOneSpectrum (𝓞 E)) → MulChar (𝓞 E ⧸ v.asIdeal) ℂ,
      (∀ v, span {D.auxiliaryLevelFactor} ≤ v.asIdeal → orderOf (ω v) = P.q₂ (22 * D.e) ^ 2) ∧
      (∀ v, ¬ span {D.auxiliaryLevelFactor} ≤ v.asIdeal → ω v = 1) ∧
      ∀ v (u : (𝓞 E ⧸ v.asIdeal)ˣ), u ^ 1 = 1 → ω v u = 1 :=
  exists_residueCharacterFamily (span {D.auxiliaryLevelFactor}) D.natCast_level_mem_span
    fun _ hp hpM ↦ D.sq_q₂_dvd_sub_one hp hpM

/-- A fixed family of complex residue characters of order `q₂²` at the auxiliary places,
principal at the other finite places of the host. -/
def auxiliaryResidueCharSq (w : HeightOneSpectrum (𝓞 E)) : MulChar (𝓞 E ⧸ w.asIdeal) ℂ :=
  D.exists_auxiliaryResidueCharSq.choose w

/-- At an auxiliary place, `auxiliaryResidueCharSq` has order `q₂²`. -/
theorem orderOf_auxiliaryResidueCharSq {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.auxiliaryPrimePlaces) :
    orderOf (D.auxiliaryResidueCharSq w) = P.q₂ (22 * D.e) ^ 2 :=
  D.exists_auxiliaryResidueCharSq.choose_spec.1 w
    ((span_singleton_le_iff_mem _).mpr (D.mem_auxiliaryPrimePlaces_iff.mp hw))

/-- Away from the auxiliary places, `auxiliaryResidueCharSq` is principal. -/
@[simp]
theorem auxiliaryResidueCharSq_of_notMem {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ D.auxiliaryPrimePlaces) : D.auxiliaryResidueCharSq w = 1 :=
  D.exists_auxiliaryResidueCharSq.choose_spec.2.1 w fun h ↦
    hw (D.mem_auxiliaryPrimePlaces_iff.mpr ((span_singleton_le_iff_mem _).mp h))

/-- The residue characters `ω`: the `q₂`th powers of `auxiliaryResidueCharSq`. -/
def auxiliaryResidueChar (w : HeightOneSpectrum (𝓞 E)) : MulChar (𝓞 E ⧸ w.asIdeal) ℂ :=
  D.auxiliaryResidueCharSq w ^ P.q₂ (22 * D.e)

/-- Unfolding `auxiliaryResidueChar`. -/
theorem auxiliaryResidueChar_def (w : HeightOneSpectrum (𝓞 E)) :
    D.auxiliaryResidueChar w = D.auxiliaryResidueCharSq w ^ P.q₂ (22 * D.e) := (rfl)

/-- At an auxiliary place, `ω` has order `q₂`. -/
theorem orderOf_auxiliaryResidueChar {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.auxiliaryPrimePlaces) : orderOf (D.auxiliaryResidueChar w) = P.q₂ (22 * D.e) := by
  have hq := D.q₂_ne_zero
  rw [auxiliaryResidueChar_def, orderOf_pow_of_dvd hq, D.orderOf_auxiliaryResidueCharSq hw, sq,
    Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hq)]
  rw [D.orderOf_auxiliaryResidueCharSq hw]
  exact dvd_pow_self _ two_ne_zero

/-- Away from the auxiliary places, `ω` is principal. -/
@[simp]
theorem auxiliaryResidueChar_of_notMem {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∉ D.auxiliaryPrimePlaces) : D.auxiliaryResidueChar w = 1 := by
  rw [auxiliaryResidueChar_def, D.auxiliaryResidueCharSq_of_notMem hw, one_pow]

/-- `ω ^ q₂` is principal at every finite place. -/
theorem auxiliaryResidueChar_pow_q₂ (w : HeightOneSpectrum (𝓞 E)) :
    D.auxiliaryResidueChar w ^ P.q₂ (22 * D.e) = 1 := by
  by_cases hw : w ∈ D.auxiliaryPrimePlaces
  · rw [← orderOf_auxiliaryResidueChar D hw, pow_orderOf_eq_one]
  · rw [D.auxiliaryResidueChar_of_notMem hw, one_pow]

/-- `ω` is trivial on the `q₁`-torsion of every residue field: since `q₁` divides `q₂`, the
value `ω (u) = χ (u) ^ q₂ = χ (u ^ q₂)` is `χ (1) = 1`. -/
theorem auxiliaryResidueChar_apply_eq_one_of_pow_q₁_eq_one (w : HeightOneSpectrum (𝓞 E))
    {u : (𝓞 E ⧸ w.asIdeal)ˣ} (hu : u ^ P.q₁ (22 * D.e) = 1) : D.auxiliaryResidueChar w u = 1 := by
  have hq : P.q₁ (22 * D.e) ∣ P.q₂ (22 * D.e) :=
    (dvd_mul_right _ _).trans (P.q₁_mul_d_dvd_q₂ _)
  have hpow : u ^ P.q₂ (22 * D.e) = 1 := orderOf_dvd_iff_pow_eq_one.mp
    ((orderOf_dvd_iff_pow_eq_one.mpr hu).trans hq)
  calc D.auxiliaryResidueChar w u = D.auxiliaryResidueCharSq w ↑(u ^ P.q₂ (22 * D.e)) := by
        rw [auxiliaryResidueChar_def, MulChar.pow_apply_coe, Units.val_pow_eq_pow_val, map_pow]
    _ = 1 := by rw [hpow, Units.val_one, map_one]

end TauCeti.OneSidedBound.AdmissibleData
