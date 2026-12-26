/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic

/-!
# Multiples of the logarithm of the distance to a point

For `c ≥ 0` and a point `a` of a normed group, this file bounds the extended-real functions
`x ↦ c * log ‖x - a‖ₑ`, read with the value `-∞` at `a` (`ENNReal.log`), whose real parts are
`c * log ‖x - a‖`. On the closed ball of radius `ρ` about `a` they are at most `c * log ρ`, and,
in a nontrivial real normed space, for `ρ > 0` this bound is their supremum, attained on the
sphere. Hence `k * log ‖x - a‖ₑ` tends to `-∞` uniformly on each compact subset of the open unit
ball about `a`.

## Main results

* `TauCeti.toReal_coe_mul_log_eNorm_sub`: the real part of `c * log ‖x - a‖ₑ` is
  `c * log ‖x - a‖`.
* `TauCeti.coe_mul_log_eNorm_sub_le`: the bound `c * log ρ` on the closed ball of radius `ρ`,
  and `TauCeti.coe_mul_log_eNorm_sub_nonpos`: the bound `0` on the closed unit ball.
* `TauCeti.iSup_closedBall_coe_mul_log_eNorm_sub`: in a nontrivial real normed space, for
  `ρ > 0` the supremum over the closed ball is `c * log ρ`.
* `TauCeti.forall_eventually_natCast_mul_log_eNorm_sub_lt`: the functions `k * log ‖x - a‖ₑ` tend
  to `-∞` uniformly on each compact subset of the open unit ball about `a`.
-/

public section

namespace TauCeti

open Metric Set Filter

variable {E : Type*} [NormedAddCommGroup E] {a x : E} {c ρ : ℝ}

/-- The real part of `c * log ‖x - a‖ₑ` is `c * log ‖x - a‖`, also at `x = a`, where both
vanish. -/
theorem toReal_coe_mul_log_eNorm_sub (c : ℝ) :
    ((c : EReal) * ENNReal.log ‖x - a‖ₑ).toReal = c * Real.log ‖x - a‖ := by
  rw [EReal.toReal_mul, EReal.toReal_coe, ENNReal.toReal_log, toReal_eNorm]

/-- On the sphere of radius `ρ > 0` about `a`, the function `c * log ‖x - a‖ₑ` is the constant
`c * log ρ`. -/
theorem coe_mul_log_eNorm_sub_of_mem_sphere (hρ : 0 < ρ) (hx : x ∈ sphere a ρ) :
    (c : EReal) * ENNReal.log ‖x - a‖ₑ = ((c * Real.log ρ : ℝ) : EReal) := by
  rw [← ofReal_norm, ← dist_eq_norm, mem_sphere.1 hx, ENNReal.log_ofReal_of_pos hρ,
    EReal.coe_mul]

/-- For `c ≥ 0`, on the closed ball of radius `ρ` about `a`, the function `c * log ‖x - a‖ₑ` is
at most `c * log ρ`. For `ρ = 0` the ball is `{a}`, where the function is `-∞` or, for `c = 0`,
`0 = c * log 0`. -/
theorem coe_mul_log_eNorm_sub_le (hc : 0 ≤ c) (hx : x ∈ closedBall a ρ) :
    (c : EReal) * ENNReal.log ‖x - a‖ₑ ≤ ((c * Real.log ρ : ℝ) : EReal) := by
  rcases (dist_nonneg.trans (mem_closedBall.1 hx)).eq_or_lt with rfl | hρ
  · rw [closedBall_zero, mem_singleton_iff] at hx
    rw [hx, sub_self, eNorm_zero, ENNReal.log_zero, Real.log_zero, mul_zero, EReal.coe_zero]
    rcases hc.eq_or_lt with rfl | hc
    · simp
    · rw [EReal.coe_mul_bot_of_pos hc]
      exact bot_le
  have hle : ‖x - a‖ₑ ≤ ENNReal.ofReal ρ := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (mem_closedBall_iff_norm.1 hx)
  calc (c : EReal) * ENNReal.log ‖x - a‖ₑ ≤ (c : EReal) * ENNReal.log (ENNReal.ofReal ρ) :=
        TauCeti.ENNReal.coe_mul_log_monotone ⟨c, hc⟩ hle
    _ = ((c * Real.log ρ : ℝ) : EReal) := by
        rw [ENNReal.log_ofReal_of_pos hρ, EReal.coe_mul]

/-- For `c ≥ 0`, the function `c * log ‖x - a‖ₑ` is at most `0` on the closed unit ball about
`a`: the multiples of `log ‖x - a‖ₑ` are uniformly bounded above there. -/
theorem coe_mul_log_eNorm_sub_nonpos (hc : 0 ≤ c) (hx : x ∈ closedBall a 1) :
    (c : EReal) * ENNReal.log ‖x - a‖ₑ ≤ 0 := by
  simpa using coe_mul_log_eNorm_sub_le hc hx

/-- **The supremum on a closed ball.** For `c ≥ 0` and `ρ > 0`, the supremum of
`c * log ‖x - a‖ₑ` over the closed ball of radius `ρ` about `a` is `c * log ρ`, attained on the
boundary sphere. -/
theorem iSup_closedBall_coe_mul_log_eNorm_sub [NormedSpace ℝ E] [Nontrivial E] (hc : 0 ≤ c)
    (hρ : 0 < ρ) :
    ⨆ x ∈ closedBall a ρ, (c : EReal) * ENNReal.log ‖x - a‖ₑ = ((c * Real.log ρ : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun x hx ↦ coe_mul_log_eNorm_sub_le hc hx) ?_
  obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (x := a)).2 hρ.le
  rw [← coe_mul_log_eNorm_sub_of_mem_sphere hρ hy]
  exact le_iSup₂_of_le y (sphere_subset_closedBall hy) le_rfl

/-- **Uniform divergence to `-∞` on compact sets.** The functions `k * log ‖x - a‖ₑ` tend to `-∞`
uniformly on each compact subset of the open unit ball about `a`: on such a set they are at most
`k * log ρ` for some `ρ < 1`. -/
theorem forall_eventually_natCast_mul_log_eNorm_sub_lt :
    ∀ K ⊆ ball a 1, IsCompact K → ∀ M : ℝ,
      ∀ᶠ k : ℕ in atTop, ∀ x ∈ K, ((k : ℝ) : EReal) * ENNReal.log ‖x - a‖ₑ < M := by
  intro K hKU hK M
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact Eventually.of_forall fun _ _ hx ↦ hx.elim
  -- `K` lies in a closed ball of radius `ρ ∈ (0, 1)`, on which `log ρ < 0`.
  obtain ⟨y, hyK, hy⟩ := hK.exists_isMaxOn hne (continuous_id.dist continuous_const).continuousOn
  set ρ : ℝ := max (dist y a) (1 / 2)
  have hρ : 0 < ρ := lt_max_of_lt_right one_half_pos
  have hρ1 : ρ < 1 := max_lt (mem_ball.1 (hKU hyK)) one_half_lt_one
  have hKρ : K ⊆ closedBall a ρ := fun x hx ↦ (hy hx).trans (le_max_left _ _)
  have hlog : Real.log ρ < 0 := Real.log_neg hρ hρ1
  filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg hlog).eventually_lt_atBot M]
    with k hk x hx
  exact (coe_mul_log_eNorm_sub_le k.cast_nonneg (hKρ hx)).trans_lt (EReal.coe_lt_coe_iff.2 hk)

end TauCeti
