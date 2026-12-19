/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Analysis.SpecialFunctions.Complex.Arg

/-!
# The argument of a nonzero complex number, modulo `2π`, is smooth

Mathlib's argument `Complex.arg` takes values in `(-π, π]` and jumps along the negative real
axis. Its class `[arg z]` in the circle `AddCircle (2π)`, which carries the smooth structure whose
charts are local real lifts (`AddCircle.instIsManifold`), has no jump: this file shows that
`z ↦ [arg z]` is `C^n` at every `z ≠ 0`, for every smoothness exponent `n`
(`Complex.contMDiffAt_coe_arg`). On the slit plane this is the smoothness of `arg`
(`Complex.contDiffAt_arg`). Near a point `z` of the negative real axis, `-z` lies in the slit plane
and `[arg w] = [arg (-w)] + π` for every `w ≠ 0` (`Complex.arg_neg_coe_angle`), which is smooth near
`z`.

The class `[arg z]` is characterized by the polar form of `z`: for `z ≠ 0`, `[arg z] = [t]` exactly
when `z = r (cos t + i sin t)` for some `r > 0` (`Complex.coe_arg_eq_coe_iff`).

Read through the coordinates `ℂ ≅ ℝ²`, this is the smooth angle function of the nonzero vectors of
the plane. For instance, the angle of a nowhere vanishing vector field on a manifold is a smooth map
into the circle.

## Main results

* `Complex.coe_arg_eq_coe_iff`: `[arg z] = [t]` exactly when `z` is a positive multiple of
  `cos t + i sin t`.
* `Complex.contMDiffAt_coe_arg`: `z ↦ [arg z] ∈ AddCircle (2π)` is `C^n` at every `z ≠ 0`.
-/

public section

open Set Filter Topology Real
open scoped Manifold ContDiff

namespace Complex

/-- The circle `AddCircle (2π)` of angles has positive length. -/
local instance : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-- **The class of the argument is that of the polar angle.** A nonzero complex number `z` has
argument `t` modulo `2π` exactly when `z = r (cos t + i sin t)` for some `r > 0`. -/
theorem coe_arg_eq_coe_iff {z : ℂ} (hz : z ≠ 0) {t : ℝ} :
    ((arg z : ℝ) : AddCircle (2 * π)) = t ↔ ∃ r : ℝ, 0 < r ∧ z = r * (cos t + sin t * I) := by
  constructor
  · intro h
    -- `Real.Angle` is by definition `AddCircle (2 * π)`, with the same quotient map from `ℝ`.
    have h' : ((arg z : ℝ) : Real.Angle) = t := h
    refine ⟨‖z‖, norm_pos_iff.2 hz, ?_⟩
    have hc : Real.cos t = Real.cos (arg z) := by
      rw [← Real.Angle.cos_coe, ← h', Real.Angle.cos_coe]
    have hs : Real.sin t = Real.sin (arg z) := by
      rw [← Real.Angle.sin_coe, ← h', Real.Angle.sin_coe]
    rw [← ofReal_cos, ← ofReal_sin, hc, hs, ofReal_cos, ofReal_sin, norm_mul_cos_add_sin_mul_I]
  · rintro ⟨r, hr, rfl⟩
    have h := arg_mul_cos_add_sin_mul_I_coe_angle hr (t : Real.Angle)
    rw [Real.Angle.cos_coe, Real.Angle.sin_coe, ofReal_cos, ofReal_sin] at h
    -- `Real.Angle` is by definition `AddCircle (2 * π)`, with the same quotient map from `ℝ`.
    exact h

/-- **The argument modulo `2π` is smooth away from the origin.** The class `[arg z]` of the
argument in the circle `AddCircle (2π)` is a `C^n` function of `z` at every `z ≠ 0`, for every
`n`, although `arg` itself jumps along the negative real axis. -/
theorem contMDiffAt_coe_arg {z : ℂ} (hz : z ≠ 0) {n : ℕ∞ω} :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) n (fun w : ℂ ↦ ((arg w : ℝ) : AddCircle (2 * π))) z := by
  have hcoe := AddCircle.contMDiff_coe (2 * π) n
  rcases mem_slitPlane_or_neg_mem_slitPlane hz with hs | hs
  · exact hcoe.contMDiffAt.comp z (contDiffAt_arg hs).contMDiffAt
  -- Otherwise read the argument through `-w`, which stays in the slit plane near `z`.
  have hneg : ContDiffAt ℝ n (fun w : ℂ ↦ arg (-w) + π) z :=
    ((contDiffAt_arg hs).comp z contDiffAt_id.neg).add contDiffAt_const
  refine (hcoe.contMDiffAt.comp z hneg.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
  -- `[arg w] = [arg (-(-w))] = [arg (-w)] + π`. `Real.Angle` is by definition `AddCircle (2 * π)`,
  -- with the same quotient map from `ℝ`, so `Complex.arg_neg_coe_angle` applies.
  have h : ((arg (-(-w)) : ℝ) : AddCircle (2 * π)) = ((arg (-w) + π : ℝ) : AddCircle (2 * π)) :=
    arg_neg_coe_angle (neg_ne_zero.2 hw)
  rw [Function.comp_apply, ← h, neg_neg]

end Complex
