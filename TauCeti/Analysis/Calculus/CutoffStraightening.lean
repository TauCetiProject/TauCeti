/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Analysis.Calculus.ContDiff.Cutoff

/-!
# Straightening a map towards the identity with a cut-off in one coordinate

Let `h` be a map of a real normed space `E`, `ℓ : E →L[ℝ] ℝ` a linear coordinate of norm at most
`1`, `χ : ℝ → ℝ` a cut-off profile with values in `[0, 1]`, `ε > 0` a width and `t ∈ [0, 1]` a
time. This file collects the estimates for the convex combination

`p ↦ p + (1 - t χ(ℓ p / ε)) (h p - p)`

of `h` and the identity that do not depend on the coordinate. They are shared by the straightening
of a lift of an annulus map near a boundary line (`ℓ = snd`) and near the segments `ℤ × [0, 1]`
(`ℓ = fst`).

The derivative of `p ↦ (1 - t χ(ℓ p / ε)) (h p - p)` has a term of order `1 / ε`, coming from the
derivative of the weight. When `h` moves `p` by at most `κ |ℓ p|`, as it does when `h` fixes the
hyperplane `ℓ = 0` and has derivative within `κ` of the identity, this term is at most
`κ |u χ'(u)|` with `u = ℓ p / ε`, bounded independently of `ε`. So the derivative of the map is
within `κ (1 + B)` of the identity, where `B` bounds `|u χ'(u)|`
(`TauCeti.norm_fderiv_cutoff_perturbation_comp_div_sub_id_le`), and a map on a convex set with
derivative uniformly within `c < 1` of the identity is injective there with invertible
differential (`Convex.injOn_and_isInvertible_of_norm_fderiv_sub_id_le`, in
`TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic`).

## Main results

* `TauCeti.exists_bound_of_hasCompactSupport`: a `C¹` profile with compact support has
  `|u| |χ'(u)|` bounded and vanishes outside an interval `(-R, R)`.
* `TauCeti.norm_fderiv_cutoff_perturbation_comp_div_sub_id_le`: the derivative estimate above.
* `TauCeti.abs_apply_add_smul_le_two_mul`: moving `p` by a vector of norm at most `|ℓ p|`, with a
  weight of absolute value at most `1`, at most doubles `|ℓ p|`.
-/

public section

open Set Filter

namespace TauCeti

/-- A `C¹` profile with compact support has `|u| |χ'(u)|` bounded and vanishes outside an
interval `(-R, R)`. -/
theorem exists_bound_of_hasCompactSupport {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) :
    ∃ B R : ℝ, 0 ≤ B ∧ 0 < R ∧ (∀ u, |u| * |deriv χ u| ≤ B) ∧ ∀ u, R ≤ |u| → χ u = 0 := by
  obtain ⟨B, hB⟩ :=
    (continuous_id.mul (hχ.continuous_deriv le_rfl)).bounded_above_of_compact_support
      hχc.deriv.mul_left
  obtain ⟨R₀, hR₀⟩ := hχc.isCompact.isBounded.subset_closedBall 0
  refine ⟨B, max R₀ 0 + 1, (norm_nonneg _).trans (hB 0), by positivity,
    fun u ↦ by simpa [abs_mul] using hB u, fun u hu ↦ image_eq_zero_of_notMem_tsupport fun hu' ↦ ?_⟩
  have := hR₀ hu'
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
  linarith [le_max_left R₀ 0]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The derivative of a straightening with a cut-off in one coordinate.** Let `ℓ` be a linear
coordinate of norm at most `1`, and at a point `p` let the derivative of `h` be within `κ` of the
identity and the displacement `h p - p` be at most `κ |ℓ p|`. If the profile takes a value in
`[0, 1]` at `u = ℓ p / ε`, with `|u| |χ'(u)| ≤ B`, and `t ∈ [0, 1]`, then the derivative of
`q ↦ q + (1 - t χ(ℓ q / ε)) (h q - q)` at `p` is within `κ (1 + B)` of the identity. The factor
`1 / ε` of the derivative of the weight is compensated by the bound on the displacement. -/
theorem norm_fderiv_cutoff_perturbation_comp_div_sub_id_le {h : E → E} {χ : ℝ → ℝ}
    {ℓ : E →L[ℝ] ℝ} {ε t B κ : ℝ} {p : E} (hh : DifferentiableAt ℝ h p)
    (hχ : DifferentiableAt ℝ χ (ℓ p / ε)) (hℓ : ‖ℓ‖ ≤ 1) (hχ01 : χ (ℓ p / ε) ∈ Icc (0 : ℝ) 1)
    (hB : |ℓ p / ε| * |deriv χ (ℓ p / ε)| ≤ B) (ht : t ∈ Icc (0 : ℝ) 1)
    (hκ : ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ E‖ ≤ κ) (hdisp : ‖h p - p‖ ≤ κ * |ℓ p|) :
    ‖fderiv ℝ (fun q ↦ q + (1 - t * χ (ℓ q / ε)) • (h q - q)) p -
      ContinuousLinearMap.id ℝ E‖ ≤ κ * (1 + B) := by
  have h₁ : HasFDerivAt (fun q ↦ ℓ q / ε) (ε⁻¹ • ℓ) p :=
    (ℓ.hasFDerivAt.mul_const ε⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ div_eq_mul_inv _ _)
  have hw := ((hχ.hasDerivAt.comp_hasFDerivAt p h₁).const_mul t).const_sub 1
  have hbound := hw.differentiableAt.norm_fderiv_cutoff_perturbation_sub_id_le hh
  rw [hw.fderiv] at hbound
  refine hbound.trans ?_
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hκ
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
  have hdw : ‖-(t • deriv χ (ℓ p / ε) • ε⁻¹ • ℓ)‖ * |ℓ p| ≤ B := by
    calc ‖-(t • deriv χ (ℓ p / ε) • ε⁻¹ • ℓ)‖ * |ℓ p|
        = |t| * (|ℓ p / ε| * |deriv χ (ℓ p / ε)|) * ‖ℓ‖ := by
          rw [norm_neg, norm_smul, norm_smul, norm_smul, abs_div]
          simp only [Real.norm_eq_abs, abs_inv]
          ring
      _ ≤ 1 * B * 1 := by
          have hB0 : 0 ≤ B := (by positivity : (0 : ℝ) ≤ _).trans hB
          gcongr
      _ = B := by ring
  calc ‖1 - t * χ (ℓ p / ε)‖ * ‖fderiv ℝ h p - ContinuousLinearMap.id ℝ E‖ +
        ‖-(t • deriv χ (ℓ p / ε) • ε⁻¹ • ℓ)‖ * ‖h p - p‖
      ≤ 1 * κ + ‖-(t • deriv χ (ℓ p / ε) • ε⁻¹ • ℓ)‖ * (κ * |ℓ p|) := by
        gcongr
        exact abs_one_sub_mul_le_one ht hχ01
    _ = κ + κ * (‖-(t • deriv χ (ℓ p / ε) • ε⁻¹ • ℓ)‖ * |ℓ p|) := by ring
    _ ≤ κ * (1 + B) := by nlinarith

/-- **Coordinates of a small displacement.** For a linear coordinate `ℓ` of norm at most `1`,
moving `p` by `w v` with `|w| ≤ 1` and `‖v‖ ≤ |ℓ p|` at most doubles `|ℓ p|`. -/
theorem abs_apply_add_smul_le_two_mul {ℓ : E →L[ℝ] ℝ} (hℓ : ‖ℓ‖ ≤ 1) {w : ℝ} (hw : |w| ≤ 1)
    {p v : E} (hv : ‖v‖ ≤ |ℓ p|) : |ℓ (p + w • v)| ≤ 2 * |ℓ p| := by
  have hℓv : |ℓ v| ≤ |ℓ p| :=
    calc |ℓ v| = ‖ℓ v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖ℓ‖ * ‖v‖ := ℓ.le_opNorm v
      _ ≤ 1 * |ℓ p| := by gcongr
      _ = |ℓ p| := one_mul _
  calc |ℓ (p + w • v)| = |ℓ p + w * ℓ v| := by rw [map_add, map_smul, smul_eq_mul]
    _ ≤ |ℓ p| + |w| * |ℓ v| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ |ℓ p| + 1 * |ℓ p| := by gcongr
    _ = 2 * |ℓ p| := by ring

end TauCeti
