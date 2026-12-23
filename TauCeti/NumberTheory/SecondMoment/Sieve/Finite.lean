/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.ENorm
import Mathlib.Tactic.GCongr

/-!
# The normalized finite-place mass bound

Let `z` be the value of the floor-zero form with the trivial twist.
The volumes of the full integral group, the intermediate subgroup, and the
principal congruence subgroup are `full`, `subgroup`, and `level`, respectively.
The intermediate and full groups have mass integrals `subgroupIntegral` and `fullIntegral`.
The squared unipotent mass multiplies the extended norm of `z` in the floor-zero
estimate. The saving enters the comparison of the two group mass integrals.
The full-group integral has bound `full * level * ENNReal.ofReal base`.

Dividing the form by the common mass `subgroup * level / unipotent ^ 2`
gives the bound `base / saving`. This is the shape of the bottom-form
hypothesis `hbottom` of `TauCeti.SieveSystem.of_floor_descent`.

Adapted from `norm_floorForm_zero_div_massRatio_le` in
`New/Spanning/MainTerm/FiniteSieveSystem.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6`, from lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.SecondMoment

/-- The floor-zero estimate, the relative saving of the intermediate group, and the full-group
mass bound give the normalized floor-zero bound `base / saving`. -/
theorem norm_div_toReal_mul_div_sq_le_of_enorm_mul_le {𝕜 : Type*} [RCLike 𝕜]
    {z : 𝕜} {full subgroup level subgroupIntegral fullIntegral : ℝ≥0∞}
    {unipotent : ℝ≥0} {base saving : ℝ} (hfull : full ≠ 0) (hfull' : full ≠ ∞)
    (hbase : 0 ≤ base) (hsaving : 0 < saving)
    (hzero : ‖z‖ₑ * (unipotent : ℝ≥0∞) ^ 2 ≤ subgroupIntegral)
    (hsubgroup : subgroupIntegral * full * ENNReal.ofReal saving ≤ fullIntegral * subgroup)
    (hintegral : fullIntegral ≤ full * level * ENNReal.ofReal base) :
    ‖z / ((subgroup * level / (unipotent : ℝ≥0∞) ^ 2).toReal : 𝕜)‖ ≤ base / saving := by
  by_cases hunipotent : unipotent = 0
  · subst unipotent
    simpa [ENNReal.toReal_div] using div_nonneg hbase hsaving.le
  let U := (unipotent : ℝ≥0∞) ^ 2
  let D := ENNReal.ofReal saving
  let B := ENNReal.ofReal base
  let m := subgroup * level
  have hU : U ≠ 0 := by simpa [U] using hunipotent
  have hU' : U ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hD : D ≠ 0 := (ENNReal.ofReal_pos.mpr hsaving).ne'
  have hD' : D ≠ ∞ := ENNReal.ofReal_ne_top
  have hcleared : ‖z‖ₑ * (D * U) ≤ B * m := by
    rw [← ENNReal.mul_le_mul_iff_left hfull hfull']
    calc
      ‖z‖ₑ * (D * U) * full = ‖z‖ₑ * U * full * D := by ac_rfl
      _ ≤ subgroupIntegral * full * D := by gcongr
      _ ≤ fullIntegral * subgroup := hsubgroup
      _ ≤ (full * level * B) * subgroup := by gcongr
      _ = (B * m) * full := by dsimp only [m]; ac_rfl
  have hnorm : ‖z‖ₑ ≤ (B / D) * (m / U) := by
    rw [← ENNReal.mul_div_mul_comm (Or.inl hD) (Or.inl hD')]
    exact (ENNReal.le_div_iff_mul_le (.inl (mul_ne_zero hD hU))
      (.inl (ENNReal.mul_ne_top hD' hU'))).2 hcleared
  rw [← ENNReal.ofReal_div_of_pos hsaving] at hnorm
  simpa only [ENNReal.toReal_ofReal (div_nonneg hbase hsaving.le)] using
    norm_div_toReal_le_of_enorm_le_mul ENNReal.ofReal_ne_top hnorm

end TauCeti.SecondMoment
