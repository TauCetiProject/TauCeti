/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Radial cutoffs with almost optimal Lipschitz constant

When `E` is nontrivial and `0 ≤ r < R`, a function equal to one on `closedBall x₀ r` and vanishing
off `ball x₀ R` has Lipschitz constant at least `1 / (R - r)`, and the piecewise affine radial
profile attains this bound but is not smooth. This file shows that every larger constant is
attained by a smooth cutoff, which can moreover be taken radially nonincreasing
(`TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith`), so for
nontrivial `E` and `0 ≤ r < R` the bound `1 / (R - r)` is the infimum of the Lipschitz constants of
smooth cutoffs. For `r < 0` the closed ball is empty, the zero function is a cutoff, and no positive
lower bound holds; the existence statement is still true there. For shells of width `h` this gives
cutoffs with constant `t / h` for every `t > 1`
(`TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith_mul_inv`). Composed with a continuous
linear map `e`, a cutoff of the ball of radius `r` for the width `r` gives a cutoff of the
sublevel set `‖e z‖ ≤ r` whose derivative has norm at most `2 ‖e‖ / r`
(`TauCeti.exists_contDiff_cutoff_comp_continuousLinearMap`).

Cutoffs with a universal but non-optimal constant `c / (R - r)` suffice for iteration arguments.
Limits in which the width `R - r` of the transition shell shrinks to zero need the sharp constant
instead: there the gradient term of a Leibniz estimate converges to a derivative of the measure of
the shell only when the cutoff's slope is asymptotically `1 / (R - r)`. This is how the perimeter of
the intersection of a set with a ball is bounded.

The radial profile is a primitive of a normalized bump function on `ℝ` supported in a slightly
smaller interval than `(r, R)`. Its slope is bounded by the reciprocal of the length of the
interval on which the bump equals one (`ContDiffBump.normed_le_div_measure_closedBall_rIn`), and
that length can be taken as close to `R - r` as desired.

The derivative of any cutoff with values in `[0, 1]`, equal to one on `closedBall x₀ r` and
vanishing off `ball x₀ R`, is supported in the shell `ball x₀ R \ ball x₀ r`
(`TauCeti.support_fderiv_subset_ball_sdiff_ball`), so its gradient terms only see that shell: if
the cutoff is `K`-Lipschitz, then `‖Dψ‖ 1_s ≤ K 1_{s ∩ shell}` pointwise
(`TauCeti.enorm_fderiv_mul_indicator_le_indicator`).
-/

public section

open Function Metric Set
open scoped ContDiff NNReal ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Smooth radial cutoffs with almost optimal Lipschitz constant.** For radii `r < R` and
every constant `K > 1 / (R - r)`, there is a smooth `ψ` with values in `[0, 1]`, equal to one on
`closedBall x₀ r`, vanishing off `ball x₀ R`, `K`-Lipschitz, and radially nonincreasing: `ψ y ≤ ψ x`
whenever `y` is at least as far from `x₀` as `x`. When `0 ≤ r` and `E` is nontrivial, the bound
`1 / (R - r)` is the optimal Lipschitz constant of such a function. For `r < 0` the closed ball is
empty and the zero function is a cutoff. -/
theorem exists_contDiff_cutoff_closedBall_lipschitzWith (x₀ : E) {r R : ℝ}
    (hrR : r < R) {K : ℝ≥0} (hK : (R - r)⁻¹ < K) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧ EqOn ψ 1 (closedBall x₀ r) ∧
      support ψ ⊆ ball x₀ R ∧ LipschitzWith K ψ ∧
      ∀ x y, ‖x - x₀‖ ≤ ‖y - x₀‖ → ψ y ≤ ψ x := by
  rcases lt_or_ge r 0 with hr | hr
  · refine ⟨0, contDiff_const, ?_, ?_, ?_, (LipschitzWith.const' 0).weaken zero_le,
      fun _ _ _ ↦ le_rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨le_rfl, zero_le_one⟩
    · simp [closedBall_eq_empty.2 hr]
    · simp
  have hκ : 0 < (K : ℝ) := (inv_pos.2 (sub_pos.2 hrR)).trans hK
  have hKinv : (K : ℝ)⁻¹ < R - r := (inv_lt_comm₀ (sub_pos.2 hrR) hκ).1 hK
  -- The bump lives on `(a, R)`, where `r < a`, and equals one on an interval of length `1 / K`.
  set a := r + (R - r - (K : ℝ)⁻¹) / 2 with ha_def
  have hra : r < a := by rw [ha_def]; linarith
  have _ : (K : ℝ)⁻¹ < R - a := by rw [ha_def]; linarith
  let f : ContDiffBump ((a + R) / 2) :=
    { rIn := (2 * K)⁻¹
      rOut := (R - a) / 2
      rIn_pos := by positivity
      rIn_lt_rOut := by rw [mul_inv]; linarith }
  set ρ := f.normed MeasureTheory.volume
  have hρs : ContDiff ℝ ∞ ρ := f.contDiff_normed (n := ⊤)
  have hρc : Continuous ρ := hρs.continuous
  have hρ_supp : support ρ ⊆ Ioo a R := by
    rw [f.support_normed_eq, Real.ball_eq_Ioo]
    exact Ioo_subset_Ioo (by simp only [f]; linarith) (by simp only [f]; linarith)
  have hρ_zero {t : ℝ} (ht : t ∉ Ioo a R) : ρ t = 0 := notMem_support.1 fun h => ht (hρ_supp h)
  have hρ_le (t : ℝ) : ρ t ≤ K := by
    refine (f.normed_le_div_measure_closedBall_rIn _ t).trans_eq ?_
    rw [MeasureTheory.measureReal_def, Real.volume_closedBall,
      ENNReal.toReal_ofReal (by simp only [f]; positivity)]
    simp only [f]
    field_simp
  -- The radial profile `G`, a primitive of `ρ`, increases from `0` on `(-∞, a]` to `1` on
  -- `[R, ∞)` with slope at most `K`.
  set G : ℝ → ℝ := fun s => ∫ t in a..s, ρ t with hG_def
  have hG (s : ℝ) : HasDerivAt G (ρ s) s := (hρc.integral_hasStrictDerivAt a s).hasDerivAt
  have hGd : Differentiable ℝ G := fun s => (hG s).differentiableAt
  have hGderiv : deriv G = ρ := funext fun s => (hG s).deriv
  have hGsmooth : ContDiff ℝ ∞ G :=
    contDiff_infty_iff_deriv.2 ⟨hGd, hGderiv ▸ hρs⟩
  have hGmono : Monotone G := monotone_of_hasDerivAt_nonneg hG f.nonneg_normed
  have hG_left {s : ℝ} (hs : s ≤ a) : G s = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_ge hs] at ht
    exact hρ_zero fun h => (h.1.trans_le ht.2).false
  have hG_right {s : ℝ} (hs : R ≤ s) : G s = 1 := by
    simp only [hG_def]
    rw [intervalIntegral.integral_eq_integral_of_support_subset
      (hρ_supp.trans (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hs))), f.integral_normed]
  have hGlip : LipschitzWith K G := lipschitzWith_of_nnNorm_deriv_le hGd fun s => by
    rw [hGderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (f.nonneg_normed s)]
    exact hρ_le s
  refine ⟨fun x => 1 - G ‖x - x₀‖, ?_, ?_, ?_, ?_, ?_,
    fun x y hxy => sub_le_sub_left (hGmono hxy) 1⟩
  · refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x = x₀
    · -- Near the centre the cutoff is constant.
      subst hx
      refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (ball_mem_nhds x (hr.trans_lt hra)) fun y hy => ?_)
      dsimp only
      rw [hG_left (mem_ball_iff_norm.1 hy).le, sub_zero]
    · exact contDiffAt_const.sub (hGsmooth.contDiffAt.comp x
        ((contDiffAt_norm ℝ (sub_ne_zero.2 hx)).comp x (contDiffAt_id.sub contDiffAt_const)))
  · rintro _ ⟨x, rfl⟩
    have h0 : 0 ≤ G ‖x - x₀‖ :=
      (hG_left (min_le_right _ a)).symm.le.trans (hGmono (min_le_left _ _))
    have h1 : G ‖x - x₀‖ ≤ 1 := (hGmono (le_max_left _ R)).trans (hG_right (le_max_right _ _)).le
    exact ⟨by linarith, by linarith⟩
  · intro x hx
    dsimp only
    rw [hG_left ((mem_closedBall_iff_norm.1 hx).trans hra.le), sub_zero, Pi.one_apply]
  · intro x hx
    by_contra hxR
    refine hx ?_
    dsimp only
    rw [hG_right (not_lt.1 fun h => hxR (mem_ball_iff_norm.2 h)), sub_self]
  · have h := hGlip.comp (LipschitzWith.dist_left x₀)
    rw [mul_one] at h
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_left]
    simpa only [comp_apply, dist_eq_norm] using h.dist_le_mul x y

/-- **Smooth cutoffs on thin shells.** For a radius `r`, a width `h > 0` and a factor
`t > 1`, there is a smooth `ψ` with values in `[0, 1]`, equal to one on `closedBall x₀ r`,
vanishing off `ball x₀ (r + h)`, and `t / h`-Lipschitz. This is the form of
`TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith` used when the width `h` tends to zero. -/
theorem exists_contDiff_cutoff_closedBall_lipschitzWith_mul_inv (x₀ : E) {r h : ℝ}
    (hh : 0 < h) {t : ℝ≥0} (ht : 1 < t) :
    ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧ range ψ ⊆ Icc 0 1 ∧ EqOn ψ 1 (closedBall x₀ r) ∧
      support ψ ⊆ ball x₀ (r + h) ∧ LipschitzWith (t * h.toNNReal⁻¹) ψ := by
  obtain ⟨ψ, h₁, h₂, h₃, h₄, h₅, -⟩ :=
    exists_contDiff_cutoff_closedBall_lipschitzWith x₀ (R := r + h) (by linarith)
      (K := t * h.toNNReal⁻¹) (by
        rw [add_sub_cancel_left, NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ hh.le]
        exact (lt_mul_iff_one_lt_left (inv_pos.2 hh)).2 (by exact_mod_cast ht))
  exact ⟨ψ, h₁, h₂, h₃, h₄, h₅⟩

/-- **Cutoffs along a linear map with derivative `O(1 / r)`.** For a continuous linear map
`e : F →L[ℝ] E` and `r > 0`, there is a smooth `χ : F → ℝ` with values in `[0, 1]`, equal to one
where `‖e z‖ ≤ r` and to zero where `2 r ≤ ‖e z‖`, whose derivative vanishes where `‖e z‖ < r` and
where `2 r < ‖e z‖`, and has norm at most `2 ‖e‖ / r`. It is the cutoff of
`TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith_mul_inv` for the ball of radius `r` about
`0` and the width `r`, composed with `e`. -/
theorem exists_contDiff_cutoff_comp_continuousLinearMap {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : F →L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    ∃ χ : F → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, χ z ∈ Icc 0 1) ∧ (∀ z, ‖e z‖ ≤ r → χ z = 1) ∧
      (∀ z, 2 * r ≤ ‖e z‖ → χ z = 0) ∧ (∀ z, ‖e z‖ < r → fderiv ℝ χ z = 0) ∧
      (∀ z, 2 * r < ‖e z‖ → fderiv ℝ χ z = 0) ∧ ∀ z, ‖fderiv ℝ χ z‖ ≤ 2 * ‖e‖ / r := by
  obtain ⟨ψ, hψ, hψ01, hψ1, hψsupp, hψL⟩ :=
    exists_contDiff_cutoff_closedBall_lipschitzWith_mul_inv (0 : E) (r := r) hr one_lt_two
  have hone (w : E) (hw : ‖w‖ ≤ r) : ψ w = 1 := hψ1 (mem_closedBall_zero_iff.2 hw)
  have hzero (w : E) (hw : 2 * r ≤ ‖w‖) : ψ w = 0 :=
    notMem_support.1 fun h ↦ (not_lt.2 hw) (by simpa [two_mul] using hψsupp h)
  -- `ψ ∘ e` is locally constant where `‖e z‖ < r` and where `2 r < ‖e z‖`.
  have hloc (z : F) (c : ℝ) (h : (fun w ↦ ψ (e w)) =ᶠ[nhds z] fun _ ↦ c) :
      fderiv ℝ (fun w ↦ ψ (e w)) z = 0 := by
    rw [h.fderiv_eq, fderiv_const_apply]
  refine ⟨fun z ↦ ψ (e z), hψ.comp e.contDiff, fun z ↦ hψ01 (mem_range_self (e z)),
    fun z hz ↦ hone _ hz, fun z hz ↦ hzero _ hz, fun z hz ↦ hloc z 1 ?_, fun z hz ↦ hloc z 0 ?_,
    fun z ↦ ?_⟩
  · filter_upwards [(isOpen_lt (continuous_norm.comp e.continuous) continuous_const).mem_nhds hz]
      with w hw
    exact hone _ hw.le
  · filter_upwards [(isOpen_lt continuous_const (continuous_norm.comp e.continuous)).mem_nhds hz]
      with w hw
    exact hzero _ hw.le
  · -- The derivative is that of `ψ`, of norm at most `2 / r`, composed with `e`.
    have hd : HasFDerivAt (fun w ↦ ψ (e w)) ((fderiv ℝ ψ (e z)).comp e) z :=
      ((hψ.differentiable (by simp)) _).hasFDerivAt.comp z e.hasFDerivAt
    have hL : ‖fderiv ℝ ψ (e z)‖ ≤ 2 / r := by
      refine (norm_fderiv_le_of_lipschitz ℝ hψL).trans_eq ?_
      rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ hr.le, NNReal.coe_ofNat,
        div_eq_mul_inv]
    rw [hd.fderiv]
    calc ‖(fderiv ℝ ψ (e z)).comp e‖ ≤ ‖fderiv ℝ ψ (e z)‖ * ‖e‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 2 / r * ‖e‖ := by gcongr
      _ = 2 * ‖e‖ / r := by ring

/-- The derivative of a function with values in `[0, 1]`, equal to one on `closedBall x₀ r` and
vanishing off `ball x₀ R`, is supported in the shell `ball x₀ R \ ball x₀ r`: elsewhere the
function attains its maximum or its minimum. -/
theorem support_fderiv_subset_ball_sdiff_ball {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : F → ℝ} {x₀ : F} {r R : ℝ} (hψ01 : range ψ ⊆ Icc 0 1) (hψ1 : EqOn ψ 1 (closedBall x₀ r))
    (hψR : support ψ ⊆ ball x₀ R) :
    support (fderiv ℝ ψ) ⊆ ball x₀ R \ ball x₀ r := by
  intro x hx
  by_contra hxA
  refine hx ?_
  rw [Set.mem_sdiff, not_and_or, not_not] at hxA
  rcases hxA with hxA | hxA
  · refine IsLocalMin.fderiv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [notMem_support.1 fun h => hxA (hψR h)]
    exact (hψ01 (mem_range_self y)).1
  · refine IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
    rw [hψ1 (ball_subset_closedBall hxA), Pi.one_apply]
    exact (hψ01 (mem_range_self y)).2

/-- The derivative of a `K`-Lipschitz function with values in `[0, 1]`, equal to one on
`closedBall x₀ r` and vanishing off `ball x₀ R`, times the indicator of `s`, is at most `K` times
the indicator of `s` in the shell `ball x₀ R \ ball x₀ r`. -/
theorem enorm_fderiv_mul_indicator_le_indicator {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ψ : F → ℝ} {x₀ : F} {r R : ℝ} (hψ01 : range ψ ⊆ Icc 0 1)
    (hψ1 : EqOn ψ 1 (closedBall x₀ r)) (hψR : support ψ ⊆ ball x₀ R) {K : ℝ≥0}
    (hψK : LipschitzWith K ψ) (s : Set F) (y : F) :
    ‖fderiv ℝ ψ y‖ₑ * ‖s.indicator (1 : F → ℝ) y‖ₑ ≤
      (s ∩ (ball x₀ R \ ball x₀ r)).indicator (fun _ => (K : ℝ≥0∞)) y := by
  by_cases hys : y ∈ s
  swap
  · simp [hys]
  by_cases hyA : y ∈ ball x₀ R \ ball x₀ r
  · rw [indicator_of_mem (mem_inter hys hyA), indicator_of_mem hys, Pi.one_apply, eNorm_one,
      mul_one, ← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (norm_fderiv_le_of_lipschitz ℝ hψK)).trans_eq
      ENNReal.ofReal_coe_nnreal
  simp [notMem_support.1 fun h => hyA (support_fderiv_subset_ball_sdiff_ball hψ01 hψ1 hψR h),
    eNorm_eq_nnNorm]

/-- **Smooth even cutoffs on the line with sharp slope.** For `a < b` and every constant
`K > 1 / (b - a)`, there is a smooth compactly supported `φ : ℝ → ℝ` with values in `[0, 1]`, equal
to one where `|t| ≤ a`, vanishing where `b ≤ |t|`, nonincreasing on `[0, ∞)` and with
`|φ'| ≤ K`, whose derivative vanishes unless `a < |t| < b`. This is
`TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith` on `ℝ`, read through the derivative: it
is the radial profile used to pass from integrals against `φ(‖x‖²)` to integrals over balls. -/
theorem exists_contDiff_cutoff_abs_deriv_le {a b : ℝ} (hab : a < b) {K : ℝ≥0}
    (hK : (b - a)⁻¹ < K) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ range φ ⊆ Icc 0 1 ∧
      (∀ t, |t| ≤ a → φ t = 1) ∧ (∀ t, b ≤ |t| → φ t = 0) ∧ (∀ t, 0 ≤ t → deriv φ t ≤ 0) ∧
      (∀ t, |deriv φ t| ≤ K) ∧ ∀ t, deriv φ t ≠ 0 → a < |t| ∧ |t| < b := by
  obtain ⟨φ, hφs, hφ01, hφ1, hφsupp, hφK, hφmono⟩ :=
    exists_contDiff_cutoff_closedBall_lipschitzWith (0 : ℝ) hab hK
  have hφ0 (t : ℝ) : 0 ≤ φ t := (hφ01 ⟨t, rfl⟩).1
  have hφle (t : ℝ) : φ t ≤ 1 := (hφ01 ⟨t, rfl⟩).2
  have hone {t : ℝ} (ht : |t| ≤ a) : φ t = 1 := hφ1 (by simpa using ht)
  have hzero {t : ℝ} (ht : b ≤ |t|) : φ t = 0 :=
    notMem_support.1 fun h ↦ (not_lt.2 ht) (by simpa using hφsupp h)
  have hφd : Differentiable ℝ φ := hφs.differentiable (by simp)
  refine ⟨φ, hφs, HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) b) fun t ht ↦ hzero ?_,
    hφ01, fun t ↦ hone, fun t ↦ hzero, fun t ht ↦ ?_, fun t ↦ norm_deriv_le_of_lipschitz hφK,
    fun t ht ↦ ⟨not_le.1 fun h ↦ ht ?_, not_le.1 fun h ↦ ht ?_⟩⟩
  · simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at ht
    exact ht.le
  · -- On `[t, ∞)` the cutoff is nonincreasing, so its right derivative at `t` is nonpositive.
    have hanti : AntitoneOn φ (Ici t) := fun u hu v hv huv ↦
      hφmono u v (by simp [abs_of_nonneg (ht.trans hu), abs_of_nonneg (ht.trans hv), huv])
    rw [← (hφd t).derivWithin (uniqueDiffWithinAt_Ici t)]
    exact hanti.derivWithin_nonpos
  · -- The slope vanishes where `φ` attains its maximum `1`.
    exact IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun u ↦ by
      rw [hone h]; exact hφle u)
  · -- The slope vanishes where `φ` attains its minimum `0`.
    exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun u ↦ by
      rw [hzero h]; exact hφ0 u)

end TauCeti
