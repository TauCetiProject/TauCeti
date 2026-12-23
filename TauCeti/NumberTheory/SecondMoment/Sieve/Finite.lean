/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.ENorm
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# The normalized finite-place mass bound

Let `z` be the value of the floor-zero form with the trivial twist.
The volumes of the full integral group, the intermediate subgroup, and the
principal congruence subgroup are `full`, `subgroup`, and `level`, respectively.
The full group's mass integral is `integral`, and `unipotent` is the product of the
unipotent floor moduli below the top floor. The forms are divided by the common
mass `subgroup * level / unipotent ^ 2`. After dividing, the norm bound has the
shape of the bottom-form hypothesis `hbottom` of
`TauCeti.SieveSystem.of_floor_descent`.

Adapted from `norm_floorForm_zero_div_massRatio_le` in
`New/Spanning/MainTerm/FiniteSieveSystem.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6`, from lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.SecondMoment

/-- If `‖z‖ₑ * full ≤ integral * subgroup` and `integral ≤ full * level * (base / saving)`,
then `z` divided by the real value of `subgroup * level / unipotent²` has norm at most
`base * unipotent² / saving`. The mass `full` is finite and nonzero. -/
theorem norm_div_toReal_mul_div_sq_le_of_enorm_mul_le {𝕜 : Type*} [RCLike 𝕜]
    {z : 𝕜} {full subgroup level integral : ℝ≥0∞}
    {unipotent : ℝ≥0} {base saving : ℝ} (hfull : full ≠ 0) (hfull' : full ≠ ∞)
    (hbase : 0 ≤ base) (hsaving : 0 ≤ saving)
    (hzero : ‖z‖ₑ * full ≤ integral * subgroup)
    (hintegral : integral ≤ full * level * ENNReal.ofReal (base / saving)) :
    ‖z / ((subgroup * level / (unipotent : ℝ≥0∞) ^ 2).toReal : 𝕜)‖ ≤
      base * (unipotent : ℝ) ^ 2 / saving := by
  by_cases hunipotent : unipotent = 0
  · subst unipotent
    simp [ENNReal.toReal_div]
  have hbound : ‖z‖ₑ ≤ ENNReal.ofReal (base / saving) * (subgroup * level) := by
    rw [← ENNReal.mul_le_mul_iff_left hfull hfull']
    calc
      ‖z‖ₑ * full ≤ integral * subgroup := hzero
      _ ≤ (full * level * ENNReal.ofReal (base / saving)) * subgroup :=
        by gcongr
      _ = ENNReal.ofReal (base / saving) * (subgroup * level) * full := by ac_rfl
  have hu : (unipotent : ℝ≥0∞) ^ 2 ≠ 0 := by simpa using hunipotent
  have hm : (unipotent : ℝ≥0∞) ^ 2 ≠ ∞ :=
    ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hcancel := ENNReal.div_mul_cancel (b := subgroup * level) hu hm
  have hnormalized : ‖z‖ₑ ≤ ENNReal.ofReal (base / saving) * (unipotent : ℝ≥0∞) ^ 2 *
      (subgroup * level / (unipotent : ℝ≥0∞) ^ 2) := by
    rw [mul_assoc, mul_comm ((unipotent : ℝ≥0∞) ^ 2), hcancel]
    exact hbound
  have hreal := norm_div_toReal_le_of_enorm_le_mul
    (ne_of_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_ne le_top hm))) hnormalized
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hbase hsaving),
    ENNReal.toReal_pow, ENNReal.coe_toReal] at hreal
  convert hreal using 1
  ring

end TauCeti.SecondMoment
