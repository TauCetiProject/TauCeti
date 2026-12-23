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
unipotent floor moduli below the top floor. The norm of `z` times `unipotent ^ 2` is at most
the subgroup's mass integral, and the subgroup saves the factor `saving`, so this product
times `saving` is at most `integral * subgroup / full`. The full mass integral is at most
`full * level * base`.
The forms are divided by the common mass `subgroup * level / unipotent ^ 2`, and then `z`
has norm at most `base / saving`. This has the shape of the bottom-form hypothesis
`hbottom` of `TauCeti.SieveSystem.of_floor_descent`.

Adapted from `norm_floorForm_zero_div_massRatio_le` in
`New/Spanning/MainTerm/FiniteSieveSystem.lean` of leanprover-community/riemann-hypothesis
at `bc0e48a9c6`, from lsernau/grh-lean (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped ENNReal NNReal

namespace TauCeti.SecondMoment

/-- If `‖z‖ₑ * unipotent² * full * saving ≤ integral * subgroup` and
`integral ≤ full * level * base`, then `z` divided by the real value of
`subgroup * level / unipotent²` has norm at most `base / saving`. The mass `full` is finite and
nonzero, and the saving `saving` is positive. -/
theorem norm_div_toReal_mul_div_sq_le_of_enorm_mul_le {𝕜 : Type*} [RCLike 𝕜]
    {z : 𝕜} {full subgroup level integral : ℝ≥0∞}
    {unipotent : ℝ≥0} {base saving : ℝ} (hfull : full ≠ 0) (hfull' : full ≠ ∞)
    (hbase : 0 ≤ base) (hsaving : 0 < saving)
    (hzero : ‖z‖ₑ * (unipotent : ℝ≥0∞) ^ 2 * full * ENNReal.ofReal saving ≤
      integral * subgroup)
    (hintegral : integral ≤ full * level * ENNReal.ofReal base) :
    ‖z / ((subgroup * level / (unipotent : ℝ≥0∞) ^ 2).toReal : 𝕜)‖ ≤ base / saving := by
  by_cases hunipotent : unipotent = 0
  · subst unipotent
    simpa [ENNReal.toReal_div] using div_nonneg hbase hsaving.le
  have hbound : ‖z‖ₑ * (ENNReal.ofReal saving * (unipotent : ℝ≥0∞) ^ 2) ≤
      ENNReal.ofReal base * (subgroup * level) := by
    rw [← ENNReal.mul_le_mul_iff_left hfull hfull']
    calc
      ‖z‖ₑ * (ENNReal.ofReal saving * (unipotent : ℝ≥0∞) ^ 2) * full =
          ‖z‖ₑ * (unipotent : ℝ≥0∞) ^ 2 * full * ENNReal.ofReal saving := by ac_rfl
      _ ≤ integral * subgroup := hzero
      _ ≤ (full * level * ENNReal.ofReal base) * subgroup := by gcongr
      _ = ENNReal.ofReal base * (subgroup * level) * full := by ac_rfl
  have hu : (unipotent : ℝ≥0∞) ^ 2 ≠ 0 := by simpa using hunipotent
  have hm : (unipotent : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  have hnormalized : ‖z‖ₑ ≤ ENNReal.ofReal (base / saving) *
      (subgroup * level / (unipotent : ℝ≥0∞) ^ 2) := by
    rw [ENNReal.ofReal_div_of_pos hsaving,
      ← ENNReal.mul_div_mul_comm (.inr hm) (.inl ENNReal.ofReal_ne_top)]
    exact ENNReal.le_div_iff_mul_le (.inl (mul_ne_zero (by simpa using hsaving) hu))
      (.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm)) |>.2 hbound
  exact (norm_div_toReal_le_of_enorm_le_mul ENNReal.ofReal_ne_top hnormalized).trans_eq
    (ENNReal.toReal_ofReal (div_nonneg hbase hsaving.le))

end TauCeti.SecondMoment
