/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
import TauCeti.Data.ZMod.LocalRing
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# Logarithmic labels of decorated graphs

Koymans and Pagano, *Two-step nilpotent extensions are not anabelian*, Definitions 2.1
and 3.1, prescribe the labels from the first distinguished vertex by a normalized
logarithm. We use the principal unit group at depth one for odd primes and depth two
at the prime two. The filtration calculation works for every group isomorphism,
including the analytic normalization `unitsPrincipalLogEquiv`.

`logLabel_cast_eq_zero_iff` computes the exact depth of the label. This controls the
order of the cup product with the first distinguished character.
-/

public section

namespace TauCeti

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime]

variable (ℓ) in
/-- A choice of logarithm on the torsion-free principal units. -/
abbrev LogNormalization :=
  unitsPrincipal ℓ (padicUnitsDepth ℓ) ≃* Multiplicative ℤ_[ℓ]

/-- The normalized analytic logarithm supplies such a choice at every prime. -/
theorem LogNormalization.nonempty : Nonempty (LogNormalization ℓ) :=
  ⟨(unitsPrincipalLogEquiv ℓ).toMulEquiv⟩

namespace DecoratedGraph

variable (L : LogNormalization ℓ) {n : ℕ}

/-- The principal unit whose logarithm gives a level-`n` label. -/
noncomputable def logLabelUnit (hn : padicUnitsDepth ℓ ≤ n) (a : (ZMod (ℓ ^ n))ˣ) :
    unitsPrincipal ℓ (padicUnitsDepth ℓ) :=
  unitsPrincipalMk (padicUnitsDepth_pos ℓ).ne'
    (v := 1 + ((a : ZMod (ℓ ^ n)).val : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ n) (by
      rw [add_sub_cancel_left]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ hn) _)

@[simp]
theorem coe_logLabelUnit (hn : padicUnitsDepth ℓ ≤ n) (a : (ZMod (ℓ ^ n))ˣ) :
    ((logLabelUnit hn a : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) =
      1 + ((a : ZMod (ℓ ^ n)).val : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ n := by
  simp [logLabelUnit]

/-- The prescribed label from the first infinite vertex. The proof argument
excludes the free label at level one for the prime two. -/
noncomputable def logLabel (hn : padicUnitsDepth ℓ ≤ n) (a : (ZMod (ℓ ^ n))ˣ) :
    ZMod (ℓ ^ n) :=
  PadicInt.toZModPow n (L (logLabelUnit hn a)).toAdd

theorem logLabel_def (hn : padicUnitsDepth ℓ ≤ n) (a : (ZMod (ℓ ^ n))ˣ) :
    logLabel L hn a = PadicInt.toZModPow n (L (logLabelUnit hn a)).toAdd := (rfl)

private theorem pow_dvd_log_iff (u : unitsPrincipal ℓ (padicUnitsDepth ℓ)) (k : ℕ) :
    (ℓ : ℤ_[ℓ]) ^ k ∣ (L u).toAdd ↔
      (ℓ : ℤ_[ℓ]) ^ (padicUnitsDepth ℓ + k) ∣ ((u : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 :=
  (L.pow_dvd_toAdd_iff_mem_unitsPrincipal u k).trans mem_unitsPrincipal_iff

/-- The label has exact valuation `n - padicUnitsDepth ℓ`, expressed by its
vanishing at every lower level. -/
theorem logLabel_cast_eq_zero_iff (hn : padicUnitsDepth ℓ ≤ n)
    (a : (ZMod (ℓ ^ n))ˣ) {k : ℕ} (hk : k ≤ n) :
    (ZMod.cast (logLabel L hn a) : ZMod (ℓ ^ k)) = 0 ↔ padicUnitsDepth ℓ + k ≤ n := by
  have hp := (padicUnitsDepth_pos ℓ).trans_le hn
  have ha := PadicInt.isUnit_natCast_of_coprime
    ((ZMod.val_coe_unit_coprime a).symm.of_dvd_left (dvd_pow_self ℓ hp.ne'))
  rw [logLabel_def, PadicInt.cast_toZModPow _ _ hk, PadicInt.toZModPow_eq_zero_iff_dvd,
    pow_dvd_log_iff]
  rw [coe_logLabelUnit, add_sub_cancel_left,
    ha.dvd_mul_left, pow_dvd_pow_iff (by exact_mod_cast hℓ.out.ne_zero)
      (by simp [PadicInt.isUnit_natCast_iff])]

/-- A logarithmic label is a unit exactly at the initial depth. -/
theorem isUnit_logLabel_iff (hn : padicUnitsDepth ℓ ≤ n) (a : (ZMod (ℓ ^ n))ˣ) :
    IsUnit (logLabel L hn a) ↔ n = padicUnitsDepth ℓ := by
  have hp := (padicUnitsDepth_pos ℓ).trans_le hn
  have h := logLabel_cast_eq_zero_iff L hn a (k := 1) hp
  rw [ZMod.isUnit_prime_pow_iff_castHom_ne_zero _ _ hp.ne', ZMod.castHom_apply]
  rw [pow_one] at h
  rw [ne_eq, h]
  omega

/-- Every prescribed logarithmic label is nonzero. -/
theorem logLabel_ne_zero (hn : padicUnitsDepth ℓ ≤ n) (a : (ZMod (ℓ ^ n))ˣ) :
    logLabel L hn a ≠ 0 := by
  have hd := padicUnitsDepth_pos ℓ
  simpa using (logLabel_cast_eq_zero_iff L hn a le_rfl).not.mpr (by omega)

private theorem pow_dvd_logLabelUnit_div_iff (hn : padicUnitsDepth ℓ ≤ n)
    (a b : (ZMod (ℓ ^ n))ˣ) :
    (ℓ : ℤ_[ℓ]) ^ n ∣ (L (logLabelUnit hn b / logLabelUnit hn a)).toAdd ↔
      (ℓ : ℤ_[ℓ]) ^ padicUnitsDepth ℓ ∣
        ((b : ZMod (ℓ ^ n)).val : ℤ_[ℓ]) - (a : ZMod (ℓ ^ n)).val := by
  have hdiv (x y : ℤ_[ℓ]ˣ) (c : ℤ_[ℓ]) :
      c ∣ (↑(y / x) : ℤ_[ℓ]) - 1 ↔ c ∣ (y : ℤ_[ℓ]) - x := by
    rw [← (x⁻¹).isUnit.dvd_mul_right (b := (y : ℤ_[ℓ]) - x), sub_mul, Units.mul_inv,
      div_eq_mul_inv, Units.val_mul]
  rw [pow_dvd_log_iff, Subgroup.coe_div, hdiv]
  simp only [coe_logLabelUnit, add_sub_add_left_eq_sub, ← sub_mul, pow_add]
  exact mul_dvd_mul_iff_right (pow_ne_zero n (by exact_mod_cast hℓ.out.ne_zero))

/-- Two generators give the same label exactly when they have the same residue
modulo the principal modulus (four at the prime two). -/
theorem logLabel_eq_logLabel_iff (hn : padicUnitsDepth ℓ ≤ n) (a b : (ZMod (ℓ ^ n))ˣ) :
    logLabel L hn a = logLabel L hn b ↔
      (ZMod.cast (a : ZMod (ℓ ^ n)) : ZMod (ℓ ^ padicUnitsDepth ℓ)) =
        ZMod.cast (b : ZMod (ℓ ^ n)) := by
  simp only [logLabel_def]
  rw [PadicInt.toZModPow_eq_iff_dvd_sub, ← toAdd_div, ← map_div,
    pow_dvd_logLabelUnit_div_iff, ← PadicInt.toZModPow_eq_iff_dvd_sub]
  simp only [map_natCast]
  simp only [ZMod.natCast_val]

end DecoratedGraph

end TauCeti
