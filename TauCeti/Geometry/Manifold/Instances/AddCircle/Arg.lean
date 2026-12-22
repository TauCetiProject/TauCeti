/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Geometry.Manifold.ContMDiffMap
public import TauCeti.Analysis.Normed.Module.Ball.Opens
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
the plane (`Complex.puncturedPlaneAngle`). For instance, the angle of a nowhere vanishing vector
field on a manifold is a smooth map into the circle.

## Main definitions

* `Complex.puncturedPlaneAngle`: the angle `(v₁, v₂) ↦ [arg (v₁ + v₂ i)]` of a nonzero vector of
  the plane, a `C^n` map from the punctured plane to `AddCircle (2π)`.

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

/-- **The angle of a nonzero vector of the plane**: the `C^n` map sending `(v₁, v₂) ≠ 0` to the
argument of `v₁ + v₂ i` modulo `2π`, for every `n`. -/
noncomputable def puncturedPlaneAngle {n : ℕ∞ω} :
    C^n⟮𝓘(ℝ, ℝ × ℝ), TauCeti.puncturedSpace (ℝ × ℝ); 𝓘(ℝ), AddCircle (2 * π)⟯ :=
  ⟨fun v ↦ (arg (equivRealProdCLM.symm (v : ℝ × ℝ)) : AddCircle (2 * π)), fun v ↦
    contMDiffAt_subtype_iff.2 <| (contMDiffAt_coe_arg (equivRealProdCLM.symm.map_ne_zero_iff.2
      (TauCeti.mem_puncturedSpace.1 v.property))).comp _
        equivRealProdCLM.symm.contDiff.contMDiff.contMDiffAt⟩

/-- The angle of a nonzero vector `(v₁, v₂)` of the plane is the argument of `v₁ + v₂ i`. -/
theorem puncturedPlaneAngle_apply {n : ℕ∞ω} (v : TauCeti.puncturedSpace (ℝ × ℝ)) :
    puncturedPlaneAngle (n := n) v =
      (arg ((v : ℝ × ℝ).1 + (v : ℝ × ℝ).2 * I) : AddCircle (2 * π)) := by
  simp only [puncturedPlaneAngle, ContMDiffMap.coeFn_mk, equivRealProdCLM_symm_apply]

end Complex
