/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.Algebra.Support
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import TauCeti.Analysis.Calculus.ContDiff.Cutoff
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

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
differential (`Convex.injOn_and_isInvertible_of_norm_fderiv_sub_id_le`).

## Main results

* `TauCeti.exists_bound_of_hasCompactSupport`: a `C¹` profile with compact support has
  `|u| |χ'(u)|` bounded and vanishes outside an interval `(-R, R)`.
* `TauCeti.comp_div_eq_zero_of_mul_le_abs`: such a profile vanishes at `x / ε` once `R ε ≤ |x|`.
* `Convex.norm_sub_le_of_norm_fderiv_sub_id_le`: on a convex set on which the derivative of `h` is
  within `κ` of the identity, `h` moves a point `p` by at most `κ ‖p - p₀‖` for a fixed point `p₀`.
* `TauCeti.norm_fderiv_cutoff_perturbation_comp_div_sub_id_le`: the derivative estimate above.
* `Convex.injOn_and_isInvertible_of_norm_fderiv_sub_id_le`: injectivity and invertibility of the
  differential for a map with derivative uniformly close to the identity on a convex set.
* `TauCeti.abs_apply_add_smul_le_two_mul`: moving `p` by a vector of norm at most `|ℓ p|`, with a
  weight of absolute value at most `1`, at most doubles `|ℓ p|`.
-/

public section

open Set Filter

namespace TauCeti

/-- The weight `1 - t u` has absolute value at most `1` for `t, u ∈ [0, 1]`. -/
theorem abs_one_sub_mul_le_one {α : Type*} [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
    {t u : α} (ht : t ∈ Icc (0 : α) 1) (hu : u ∈ Icc (0 : α) 1) : |1 - t * u| ≤ 1 := by
  have h₁ : t * u ≤ 1 := (mul_le_of_le_one_left hu.1 ht.2).trans hu.2
  exact abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans (sub_nonneg.2 h₁),
    sub_le_self _ (mul_nonneg ht.1 hu.1)⟩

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

/-- A profile vanishing outside `(-R, R)` vanishes at `x / ε`, `ε > 0`, once `R ε ≤ |x|`. -/
theorem comp_div_eq_zero_of_mul_le_abs {χ : ℝ → ℝ} {R ε x : ℝ} (hχR : ∀ u, R ≤ |u| → χ u = 0)
    (hε : 0 < ε) (hx : R * ε ≤ |x|) : χ (x / ε) = 0 :=
  hχR _ (by rwa [abs_div, abs_of_pos hε, le_div_iff₀ hε])

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Displacement near fixed points.** On a convex set on which the derivative of `h` is within
`κ` of the identity, `h` moves each point `p` by at most `κ ‖p - p₀‖`, for a point `p₀` of the set
fixed by `h`. -/
theorem _root_.Convex.norm_sub_le_of_norm_fderiv_sub_id_le {S : Set E} (hS : Convex ℝ S)
    {h : E → E} {κ : ℝ} (hd : ∀ q ∈ S, DifferentiableAt ℝ h q)
    (hκ : ∀ q ∈ S, ‖fderiv ℝ h q - ContinuousLinearMap.id ℝ E‖ ≤ κ) {p₀ p : E} (hp₀ : p₀ ∈ S)
    (hp : p ∈ S) (hfix : h p₀ = p₀) : ‖h p - p‖ ≤ κ * ‖p - p₀‖ := by
  have hd' : ∀ q ∈ S, HasFDerivAt (fun q ↦ h q - q)
      (fderiv ℝ h q - ContinuousLinearMap.id ℝ E) q :=
    fun q hq ↦ (hd q hq).hasFDerivAt.sub (hasFDerivAt_id q)
  have := hS.norm_image_sub_le_of_norm_fderiv_le (C := κ) (fun q hq ↦ (hd' q hq).differentiableAt)
    (fun q hq ↦ by rw [(hd' q hq).fderiv]; exact hκ q hq) hp₀ hp
  simpa [hfix] using this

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

/-- **Maps close to the identity on a convex set.** A map on a convex set whose derivative is
everywhere within `c < 1` of the identity is injective there, with invertible differential at every
point of the set. -/
theorem _root_.Convex.injOn_and_isInvertible_of_norm_fderiv_sub_id_le [CompleteSpace E]
    {S : Set E} (hS : Convex ℝ S) {G : E → E} {c : ℝ} (hc : c < 1)
    (hd : ∀ p ∈ S, DifferentiableAt ℝ G p)
    (hb : ∀ p ∈ S, ‖fderiv ℝ G p - ContinuousLinearMap.id ℝ E‖ ≤ c) :
    InjOn G S ∧ ∀ p ∈ S, (fderiv ℝ G p).IsInvertible := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨fun p _ q _ _ ↦ Subsingleton.elim p q,
      fun p _ ↦ ⟨ContinuousLinearEquiv.refl ℝ E, Subsingleton.elim _ _⟩⟩
  have hc1 : c.toNNReal < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal']
    exact max_lt hc one_pos
  have happ : ApproximatesLinearOn G (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) S c.toNNReal :=
    hS.approximatesLinearOn_of_nnnorm_fderiv_sub_le hd fun p hp ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      exact (hb p hp).trans (Real.le_coe_toNNReal c)
  refine ⟨happ.injOn (Or.inr (by simpa using hc1)), fun p hp ↦ ?_⟩
  refine ContinuousLinearMap.isInvertible_of_norm_sub_lt (ContinuousLinearEquiv.refl ℝ E) ?_
  rw [← NNReal.coe_lt_coe]
  simpa [ContinuousLinearMap.norm_id] using (hb p hp).trans_lt hc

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
