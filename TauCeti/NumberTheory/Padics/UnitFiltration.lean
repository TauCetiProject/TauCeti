/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic
public import TauCeti.NumberTheory.Padics.PrincipalUnits
import TauCeti.NumberTheory.Padics.PadicInt.Basic

/-!
# The `p`-adic unit filtration in terms of the norm

For `i ≥ 1`, the unit filtration `U(ℚ_p,i)` of the local field `ℚ_[p]`, whose absolute
ramification index is one, is the closed disc `‖x - 1‖ ≤ p ^ (-i)` about `1` for Mathlib's
`p`-adic norm. Together with the results of `TauCeti.NumberTheory.Padics.Exp.Disc`, this is
the input for the logarithm on the principal units `1 + qℤ_p`, with `q = p` for odd `p` and
`q = 4` for `p = 2`, in `TauCeti.NumberTheory.Padics.UnitsDecomposition.Logarithm`.

When the depth `i` satisfies `1 < (p - 1) * i`, that is, `i ≥ 1` for odd `p` and `i ≥ 2` for
`p = 2`, this disc lies inside the open disc of radius `p ^ (-1 / (p - 1))`
(`TauCeti.zpow_neg_lt_amiceRadius_zero`). The norm, inverse and homomorphism identities of the
exponential and logarithm on these discs are therefore the cases of
`TauCeti.norm_exp_sub_one_of_norm_lt`, `TauCeti.norm_log_of_norm_sub_one_lt`,
`TauCeti.log_exp_of_norm_lt`, `TauCeti.exp_log_of_norm_sub_one_lt` and
`TauCeti.log_mul_of_norm_sub_one_lt` given by that inequality.

The depth-zero step `U(ℚ_p,0)`, the image of `ℤ_pˣ` in `ℚ_pˣ`, is the unit circle `‖x‖ = 1`.

## Main results

* `Padic.mem_unitFiltration_iff_norm_sub_one_le`: the unit filtration `U(ℚ_p,i)` is the disc
  `‖x - 1‖ ≤ p ^ (-i)`.
* `Padic.mem_unitFiltration_zero_iff_norm_eq_one`: the depth-zero step `U(ℚ_p,0)` consists of
  the units of norm one.
* `Padic.padicPrimeUnit_zpow_mem_unitFiltration_zero_iff`: the power `p ^ n` is in `U(ℚ_p,0)` only
  for `n = 0`.
* `Padic.padicPrimeUnit_notMem_unitFiltration_zero`: the prime `p` is not in `U(ℚ_p,0)`.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter II, Proposition (5.5).
-/

public section

open ValuativeRel

namespace Padic

variable {p : ℕ} [hp : Fact p.Prime]

/-- A unit of `ℚ_[p]` lies in the unit filtration `U(ℚ_p,i)`, `i ≥ 1`, exactly when
`‖x - 1‖ ≤ p ^ (-i)`. -/
theorem mem_unitFiltration_iff_norm_sub_one_le {i : ℕ} (hi : i ≠ 0) {x : ℚ_[p]ˣ} :
    x ∈ TauCeti.unitFiltration ℚ_[p] i ↔ ‖(x : ℚ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(i : ℤ)) := by
  rw [TauCeti.mem_unitFiltration_iff_valuation_sub_one_le hi
    (TauCeti.Padic.irreducible_natCast_self p), valuation_le_valuation_natCast_pow_iff]

/-- A unit of `ℚ_[p]` lies in the depth-zero step `U(ℚ_p,0)` of the unit filtration, that is, is
a unit of `ℤ_[p]`, exactly when it has norm one. -/
theorem mem_unitFiltration_zero_iff_norm_eq_one {x : ℚ_[p]ˣ} :
    x ∈ TauCeti.unitFiltration ℚ_[p] 0 ↔ ‖(x : ℚ_[p])‖ = 1 := by
  rw [TauCeti.mem_unitFiltration_zero, ← map_one (ValuativeRel.valuation ℚ_[p]),
    valuation_eq_valuation_iff_norm_eq, norm_one]

/-- For an integer `n`, the power `p ^ n` of the prime `p` is a unit of `ℤ_[p]` exactly when
`n = 0`. -/
theorem padicPrimeUnit_zpow_mem_unitFiltration_zero_iff {n : ℤ} :
    TauCeti.padicPrimeUnit p ^ n ∈ TauCeti.unitFiltration ℚ_[p] 0 ↔ n = 0 := by
  rw [mem_unitFiltration_zero_iff_norm_eq_one, Units.val_zpow_eq_zpow_val,
    TauCeti.coe_padicPrimeUnit, norm_p_zpow,
    zpow_eq_one_iff_right₀ (Nat.cast_nonneg p) (mod_cast (Fact.out : p.Prime).ne_one), neg_eq_zero]

variable (p) in
/-- The prime `p`, as a unit of `ℚ_[p]`, is not a unit of `ℤ_[p]`. -/
theorem padicPrimeUnit_notMem_unitFiltration_zero :
    TauCeti.padicPrimeUnit p ∉ TauCeti.unitFiltration ℚ_[p] 0 := by
  rw [mem_unitFiltration_zero_iff_norm_eq_one, TauCeti.coe_padicPrimeUnit]
  exact norm_p_lt_one.ne

end Padic

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

/-- Under the inclusion of integral units in `ℚ_pˣ`, the level-`n` principal units
are exactly the local-field unit filtration at depth `n`, including depth zero. -/
theorem map_unitsPrincipal_eq_unitFiltration (n : ℕ) :
    (unitsPrincipal p n).map (Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom) =
      unitFiltration ℚ_[p] n := by
  have hmem (u : ℤ_[p]ˣ) :
      Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom u ∈ unitFiltration ℚ_[p] n ↔
        u ∈ unitsPrincipal p n := by
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Padic.mem_unitFiltration_zero_iff_norm_eq_one, unitsPrincipal_zero]
      simp only [Subgroup.mem_top, iff_true]
      exact (PadicInt.norm_coe _).trans (PadicInt.norm_units u)
    · rw [Padic.mem_unitFiltration_iff_norm_sub_one_le hn, mem_unitsPrincipal_iff_norm,
        PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_one]
      rfl
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun u hu ↦ (hmem u).2 hu) fun x hx ↦ ?_
  have hnorm := Padic.mem_unitFiltration_zero_iff_norm_eq_one.mp
    (unitFiltration_antitone (Nat.zero_le n) hx)
  have heq : Units.map (algebraMap ℤ_[p] ℚ_[p]).toMonoidHom (PadicInt.mkUnits hnorm) = x :=
    PadicInt.units_map_coe_ringHom_mkUnits hnorm
  exact ⟨PadicInt.mkUnits hnorm, (hmem _).1 (heq.symm ▸ hx), heq⟩

end TauCeti
