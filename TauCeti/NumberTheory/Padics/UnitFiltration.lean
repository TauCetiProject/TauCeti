/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Padic
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Basic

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

## Main results

* `Padic.mem_unitFiltration_iff_norm_sub_one_le`: the unit filtration `U(ℚ_p,i)` is the disc
  `‖x - 1‖ ≤ p ^ (-i)`.
* `TauCeti.unitFiltrationZeroPadicEquiv`: the topological group isomorphism
  `unitFiltration ℚ_[p] 0 ≃ₜ* ℤ_[p]ˣ`, specializing `TauCeti.unitFiltrationZeroEquivIntegerUnits`.
* `TauCeti.padicIntUnitsInclusion_mem_unitFiltration_zero`,
  `TauCeti.range_padicIntUnitsInclusion`,
  `TauCeti.mem_unitFiltration_zero_iff_exists_padicIntUnitsInclusion`: identification of the
  image of `padicIntUnitsInclusion p : ℤ_pˣ → ℚ_pˣ` with `U(ℚ_[p], 0)`.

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

end Padic

namespace TauCeti

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- Every unit of `ℤ_[p]` lies in the depth-zero unit filtration `U(ℚ_[p], 0)`. -/
theorem padicIntUnitsInclusion_mem_unitFiltration_zero (u : ℤ_[p]ˣ) :
    padicIntUnitsInclusion p u ∈ unitFiltration ℚ_[p] 0 := by
  rw [← ker_normalizedValuation, MonoidHom.mem_ker, normalizedValuation_padicIntUnitsInclusion]

variable (p)

/-- Underlying algebraic isomorphism `U(ℚ_[p], 0) ≃* ℤ_[p]ˣ`. -/
private def unitFiltrationZeroPadicMulEquiv : unitFiltration ℚ_[p] 0 ≃* ℤ_[p]ˣ :=
  (unitFiltrationZeroEquivIntegerUnits (K := ℚ_[p])).trans
    (Units.mapEquiv (_root_.Padic.integerRingEquiv p).toMulEquiv)

private theorem unitFiltrationZeroPadicMulEquiv_symm_apply (u : ℤ_[p]ˣ) :
    (unitFiltrationZeroPadicMulEquiv p).symm u =
      ⟨padicIntUnitsInclusion p u, padicIntUnitsInclusion_mem_unitFiltration_zero u⟩ :=
  Subtype.ext <| Units.ext <| by
    rw [unitFiltrationZeroPadicMulEquiv, MulEquiv.symm_trans_apply, Units.mapEquiv_symm,
      coe_unitFiltrationZeroEquivIntegerUnits_symm, Units.coe_mapEquiv,
      coe_padicIntUnitsInclusion_apply]
    exact _root_.Padic.coe_integerRingEquiv_symm_apply p (u : ℤ_[p])

/-- The depth-zero unit filtration `U(ℚ_[p], 0)` is topologically isomorphic to `ℤ_[p]ˣ`,
specializing and refining `TauCeti.unitFiltrationZeroEquivIntegerUnits` along
`Padic.integerRingEquiv`. -/
def unitFiltrationZeroPadicEquiv : unitFiltration ℚ_[p] 0 ≃ₜ* ℤ_[p]ˣ :=
  let e := unitFiltrationZeroPadicMulEquiv p
  have hinv : Continuous e.symm :=
    ((padicIntUnitsInclusion p).continuous.subtype_mk _).congr fun u ↦
      (unitFiltrationZeroPadicMulEquiv_symm_apply p u).symm
  ContinuousMulEquiv.mk e (hinv.continuous_symm_of_equiv_compact_to_t2 (f := e.symm.toEquiv)) hinv

/-- `unitFiltrationZeroPadicEquiv p` preserves the underlying `p`-adic number. -/
@[simp]
theorem coe_unitFiltrationZeroPadicEquiv_apply (u : unitFiltration ℚ_[p] 0) :
    ((unitFiltrationZeroPadicEquiv p u : ℤ_[p]) : ℚ_[p]) = ((u : ℚ_[p]ˣ) : ℚ_[p]) := by
  change (((unitFiltrationZeroPadicMulEquiv p u : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p]) = _
  rw [unitFiltrationZeroPadicMulEquiv, MulEquiv.trans_apply, Units.coe_mapEquiv]
  exact (_root_.Padic.coe_integerRingEquiv_apply p _).trans
    (coe_unitFiltrationZeroEquivIntegerUnits u)

/-- The inverse of `unitFiltrationZeroPadicEquiv p` is `padicIntUnitsInclusion p` into
`U(ℚ_[p], 0)`. -/
@[simp]
theorem coe_unitFiltrationZeroPadicEquiv_symm_apply (u : ℤ_[p]ˣ) :
    ((unitFiltrationZeroPadicEquiv p).symm u : ℚ_[p]ˣ) = padicIntUnitsInclusion p u :=
  congrArg Subtype.val (unitFiltrationZeroPadicMulEquiv_symm_apply p u)

/-- The range of `padicIntUnitsInclusion p` is the depth-zero unit filtration `U(ℚ_[p], 0)`. -/
theorem range_padicIntUnitsInclusion :
    (padicIntUnitsInclusion p : ℤ_[p]ˣ →* ℚ_[p]ˣ).range = unitFiltration ℚ_[p] 0 := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨unitFiltrationZeroPadicEquiv p ⟨x, hx⟩, ?_⟩⟩
  · rintro ⟨u, rfl⟩
    exact padicIntUnitsInclusion_mem_unitFiltration_zero u
  · have h := congrArg Subtype.val
      ((unitFiltrationZeroPadicEquiv p).symm_apply_apply ⟨x, hx⟩)
    rwa [coe_unitFiltrationZeroPadicEquiv_symm_apply] at h

variable {p} in
/-- An element of `ℚ_[p]ˣ` lies in the depth-zero unit filtration `U(ℚ_[p], 0)` exactly when it
lies in the image of `padicIntUnitsInclusion p`. -/
theorem mem_unitFiltration_zero_iff_exists_padicIntUnitsInclusion {x : ℚ_[p]ˣ} :
    x ∈ unitFiltration ℚ_[p] 0 ↔ ∃ u : ℤ_[p]ˣ, padicIntUnitsInclusion p u = x := by
  rw [← range_padicIntUnitsInclusion p, MonoidHom.mem_range]
  rfl

end

end TauCeti
