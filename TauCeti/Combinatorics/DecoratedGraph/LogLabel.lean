/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm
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

/-- Under any normalization the principal unit filtration corresponds to the
power filtration shifted by the initial depth. -/
theorem LogNormalization.pow_dvd_iff (L : LogNormalization ℓ)
    (u : unitsPrincipal ℓ (padicUnitsDepth ℓ)) (k : ℕ) :
    (ℓ : ℤ_[ℓ]) ^ k ∣ (L u).toAdd ↔
      (u : ℤ_[ℓ]ˣ) ∈ unitsPrincipal ℓ (padicUnitsDepth ℓ + k) := by
  have hd := padicUnitsDepth_pos ℓ
  constructor
  · rintro ⟨x, hx⟩
    let v := L.symm (.ofAdd x)
    have hu : u = v ^ ℓ ^ k := by
      apply L.injective
      apply Multiplicative.toAdd.injective
      rw [hx, map_pow, toAdd_pow, nsmul_eq_mul, Nat.cast_pow]
      simp [v]
    rw [hu, Subgroup.coe_pow]
    exact pow_pow_mem_unitsPrincipal hd v.property k
  · induction k generalizing u with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, ← map_powMonoidHom_unitsPrincipal (Nat.add_pos_left hd k)
        (fun h => (two_le_padicUnitsDepth h).trans (Nat.le_add_right _ _))]
      rintro ⟨v, hv, he⟩
      let w : unitsPrincipal ℓ (padicUnitsDepth ℓ) :=
        ⟨v, unitsPrincipal_antitone ℓ (Nat.le_add_right _ k) hv⟩
      have hu : u = w ^ ℓ := Subtype.ext he.symm
      rw [hu, map_pow, toAdd_pow, nsmul_eq_mul, pow_succ']
      exact mul_dvd_mul_left _ (ih w hv)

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

/-- The label has exact valuation `n - padicUnitsDepth ℓ`, expressed by its
vanishing at every lower level. -/
theorem logLabel_cast_eq_zero_iff (hn : padicUnitsDepth ℓ ≤ n)
    (a : (ZMod (ℓ ^ n))ˣ) {k : ℕ} (hk : k ≤ n) :
    (ZMod.cast (logLabel L hn a) : ZMod (ℓ ^ k)) = 0 ↔ padicUnitsDepth ℓ + k ≤ n := by
  have hp := (padicUnitsDepth_pos ℓ).trans_le hn
  have ha := PadicInt.isUnit_natCast_of_coprime
    ((ZMod.val_coe_unit_coprime a).symm.of_dvd_left (dvd_pow_self ℓ hp.ne'))
  rw [logLabel_def, PadicInt.cast_toZModPow _ _ hk, PadicInt.toZModPow_eq_zero_iff_dvd,
    L.pow_dvd_iff, mem_unitsPrincipal_iff, coe_logLabelUnit, add_sub_cancel_left,
    ha.dvd_mul_left, pow_dvd_pow_iff (by exact_mod_cast hℓ.out.ne_zero)
      (by simp [PadicInt.isUnit_natCast_iff])]

/-- Every prescribed logarithmic label is nonzero. -/
theorem logLabel_ne_zero (hn : padicUnitsDepth ℓ ≤ n) (a : (ZMod (ℓ ^ n))ˣ) :
    logLabel L hn a ≠ 0 := by
  have hd := padicUnitsDepth_pos ℓ
  simpa using (logLabel_cast_eq_zero_iff L hn a le_rfl).not.mpr (by omega)

/-- Two generators give the same label exactly when they have the same residue
modulo the principal modulus (four at the prime two). -/
theorem logLabel_eq_iff (hn : padicUnitsDepth ℓ ≤ n) (a b : (ZMod (ℓ ^ n))ˣ) :
    logLabel L hn a = logLabel L hn b ↔
      (ZMod.cast (a : ZMod (ℓ ^ n)) : ZMod (ℓ ^ padicUnitsDepth ℓ)) =
        ZMod.cast (b : ZMod (ℓ ^ n)) := by
  have hdiv (x y : ℤ_[ℓ]ˣ) : (↑(y / x) : ℤ_[ℓ]) - 1 =
      ((y : ℤ_[ℓ]) - x) * ↑x⁻¹ := by
    rw [div_eq_mul_inv, Units.val_mul, sub_mul, Units.mul_inv]
  rw [logLabel_def, logLabel_def, PadicInt.toZModPow_eq_iff_dvd_sub,
    ← toAdd_div, ← map_div, L.pow_dvd_iff, mem_unitsPrincipal_iff, Subgroup.coe_div,
    hdiv, ((logLabelUnit hn a : ℤ_[ℓ]ˣ)⁻¹).isUnit.dvd_mul_right,
    coe_logLabelUnit, coe_logLabelUnit, add_sub_add_left_eq_sub, ← sub_mul, pow_add,
    mul_dvd_mul_iff_right (pow_ne_zero n (by exact_mod_cast hℓ.out.ne_zero)),
    ← PadicInt.toZModPow_eq_iff_dvd_sub, map_natCast, map_natCast,
    ZMod.natCast_val, ZMod.natCast_val]

end DecoratedGraph

end TauCeti
