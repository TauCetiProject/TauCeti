/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
public import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable

/-!
# Local smoothing of a curve join

A rescaled smooth transition interpolates between curves. For curves with square-integrable
velocity, the interpolation can make a curve constant
near an endpoint with an energy bound in terms of the original shrinking tail.
The bound holds for every admissible width at the right endpoint.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff intervalIntegral Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_deriv_sq_loopInterpolation_const_le {f : ℝ → E} {p : E} {c w d s L U : ℝ}
    (hf' : DifferentiableAt ℝ f s) (hdpos : 0 < d) (hden : 2 * w = d)
    (hL : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ L) (hdisplacement : ‖p - f s‖ ^ 2 ≤ 2 * d * U) :
    ‖deriv (fun r ↦ loopInterpolation f (fun _ ↦ p) (((r - c) / w + 1) / 2, r)) s‖ ^ 2 ≤
      8 * ‖deriv f s‖ ^ 2 + 4 * L ^ 2 * U / d := by
  let x := ((s - c) / w + 1) / 2
  have hchi : ‖Real.smoothTransition x‖ ≤ 1 := by
    simpa only [Real.norm_eq_abs] using Real.smoothTransition.abs_le_one x
  have hcut : ‖deriv Real.smoothTransition x / (2 * w)‖ ≤ L / d := by
    rw [hden, norm_div, Real.norm_of_nonneg hdpos.le]
    exact div_le_div_of_nonneg_right (hL _) hdpos.le
  have hterm : ‖(deriv Real.smoothTransition x / (2 * w)) • (p - f s)‖ ≤
      L / d * ‖p - f s‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hcut (norm_nonneg _)
  have hlast : ‖Real.smoothTransition x • (-deriv f s)‖ ≤ ‖deriv f s‖ := by
    rw [norm_smul, norm_neg]
    exact (mul_le_mul_of_nonneg_right hchi (norm_nonneg _)).trans_eq (one_mul _)
  have hvel : ‖deriv (fun r ↦ loopInterpolation f (fun _ ↦ p) (((r - c) / w + 1) / 2, r)) s‖ ≤
      2 * ‖deriv f s‖ + L / d * ‖p - f s‖ := by
    have hu : HasDerivAt (fun r ↦ ((r - c) / w + 1) / 2) (1 / (2 * w)) s := by
      simpa only [id_eq, div_div, mul_comm w 2] using
        ((((hasDerivAt_id s).sub_const c).div_const w).add_const 1).div_const 2
    rw [(hf'.hasDerivAt.loopInterpolation (hasDerivAt_const s p) hu).deriv, mul_one_div, zero_sub]
    exact (norm_add_le _ _).trans (by
      have hh := norm_add_le (deriv f s) ((deriv Real.smoothTransition x / (2 * w)) • (p - f s))
      linarith [hh, hterm, hlast])
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) hvel 2
  have hcross : (2 * ‖deriv f s‖ + L / d * ‖p - f s‖) ^ 2 ≤
      8 * ‖deriv f s‖ ^ 2 + 2 * (L / d) ^ 2 * ‖p - f s‖ ^ 2 := by
    nlinarith [sq_nonneg (2 * ‖deriv f s‖ - L / d * ‖p - f s‖)]
  refine (hsquare.trans hcross).trans (add_le_add_right ?_ _)
  calc
    _ ≤ 2 * (L / d) ^ 2 * (2 * d * U) :=
      mul_le_mul_of_nonneg_left hdisplacement (by positivity)
    _ = 4 * L ^ 2 * U / d := by field_simp; ring

private theorem integral_norm_deriv_sq_loopInterpolation_const_le
    {f : ℝ → E} {a l r b c w d L : ℝ} (hal : a < l)
    (hbl : b - l = 2 * d) (hrl : r - l = d) (hden : 2 * w = d) (hdpos : 0 < d)
    (hf : ContinuousOn f (Ioc a b)) (hd : ContDiffOn ℝ 1 f (Ioo a b))
    (hi : IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume l b)
    (hL : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ L) :
    let k := fun s ↦ loopInterpolation f (fun _ ↦ f b) (((s - c) / w + 1) / 2, s)
    (∀ s ∈ Ioc a b, ContDiffAt ℝ 1 k s) → EqOn k (fun _ ↦ f b) (Ici r) →
      (∫ s in l..b, ‖deriv k s‖ ^ 2) ≤ (8 + 4 * L ^ 2) * ∫ s in l..b, ‖deriv f s‖ ^ 2 := by
  intro k hkd hright
  have hlr : l < r := by linarith
  have hrb : r < b := by linarith
  let U := ∫ s in l..b, ‖deriv f s‖ ^ 2
  have hks : ContDiffOn ℝ 1 k (uIcc l b) := by
    rw [uIcc_of_le (hlr.trans hrb).le]
    exact fun s hs ↦ (hkd s ⟨hal.trans_le hs.1, hs.2⟩).contDiffWithinAt
  have hki := hks.intervalIntegrable_comp_deriv le_rfl (continuous_norm.pow 2) (μ := volume)
  have hfir : IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume l r :=
    hi.mono_set (by simpa only [uIcc_of_le hlr.le, uIcc_of_le (hlr.trans hrb).le] using
      Icc_subset_Icc_right hrb.le)
  have hkir : IntervalIntegrable (fun s ↦ ‖deriv k s‖ ^ 2) volume l r :=
    hki.mono_set (by simpa only [uIcc_of_le hlr.le, uIcc_of_le (hlr.trans hrb).le] using
      Icc_subset_Icc_right hrb.le)
  have hkrb : IntervalIntegrable (fun s ↦ ‖deriv k s‖ ^ 2) volume r b :=
    hki.mono_set (by simpa only [uIcc_of_le hrb.le, uIcc_of_le (hlr.trans hrb).le] using
      Icc_subset_Icc_left hlr.le)
  -- Control the cutoff term by the original energy and the length of the modified interval.
  have hpoint (s) (hs : s ∈ Icc l r) : ‖deriv k s‖ ^ 2 ≤
      8 * ‖deriv f s‖ ^ 2 + 4 * L ^ 2 * U / d := by
    have hsb := hs.2.trans_lt hrb
    have hs' : s ∈ Ioo a b := ⟨hal.trans_le hs.1, hsb⟩
    refine norm_deriv_sq_loopInterpolation_const_le
      ((hd.contDiffAt (isOpen_Ioo.mem_nhds hs')).differentiableAt (by norm_num)) hdpos hden hL ?_
    simpa only [hbl] using ContinuousOn.norm_sub_sq_le_mul_integral_norm_deriv_sq_of_le
      (hf.mono fun _ hx ↦ ⟨hs'.1.trans_le hx.1, hx.2⟩) hs.1 hsb.le le_rfl
      ((hd.differentiableOn one_ne_zero).mono (Ioo_subset_Ioo_left hs'.1.le)) hi
  have hmiddle := intervalIntegral.integral_mono_on hlr.le hkir
    ((hfir.const_mul 8).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_add (hfir.const_mul 8) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmiddle
  rw [hrl, mul_div_cancel₀ _ hdpos.ne'] at hmiddle
  have hfr : (∫ s in l..r, ‖deriv f s‖ ^ 2) ≤ U := by
    exact intervalIntegral.integral_mono_interval le_rfl hlr.le hrb.le
      (ae_of_all _ fun _ ↦ sq_nonneg _) hi
  have hzero : (∫ s in r..b, ‖deriv k s‖ ^ 2) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr_Ioo_of_le hrb.le
    intro s hs
    beta_reduce
    rw [(hright.eventuallyEq_of_mem (Ici_mem_nhds hs.1)).deriv_eq]
    simp
  rw [← intervalIntegral.integral_add_adjacent_intervals hkir hkrb, hzero, add_zero]
  exact hmiddle.trans (by dsimp [U] at hfr ⊢; nlinarith only [hfr])

end TauCeti

namespace ContinuousOn

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The transition is stationary on either side of its interpolation interval. -/
private theorem loopInterpolation_const_eqOn_ends (f : ℝ → E) {b c w : ℝ} (hw : 0 < w) :
    EqOn (fun s ↦ loopInterpolation f (fun _ ↦ f b) (((s - c) / w + 1) / 2, s))
      f (Iic (c - w)) ∧
    EqOn (fun s ↦ loopInterpolation f (fun _ ↦ f b) (((s - c) / w + 1) / 2, s))
      (fun _ ↦ f b) (Ici (c + w)) := by
  constructor
  · intro s hs
    have hsl : s ≤ c - w := hs
    have h : (s - c) / w ≤ -1 := (div_le_iff₀ hw).mpr (by linarith)
    exact loopInterpolation_of_nonpos _ _ (by linarith) s
  · intro s hs
    have hrs : c + w ≤ s := hs
    have h : 1 ≤ (s - c) / w := (le_div_iff₀ hw).mpr (by linarith)
    exact loopInterpolation_of_one_le _ _ (by linarith) s

/-- A curve with square-integrable velocity can be made constant near its right endpoint,
preserving its differentiability order and the part before a shrinking interval. The energy
of the replacement is bounded by a constant times the original energy on that interval.
At each time the replacement lies on the segment from the original value to the endpoint. -/
theorem exists_contDiffAt_eqOn_left_eqOn_right_const_of_intervalIntegrable_norm_deriv_sq
    {n : ℕ∞} {f : ℝ → E} {a b : ℝ}
    (hf : ContinuousOn f (Ioc a b)) (h₁ : 1 ≤ n) (hd : ContDiffOn ℝ n f (Ioo a b))
    (hi : IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume a b) :
    ∃ C > 0, ∀ d > 0, a < b - 2 * d → ∃ k : ℝ → E,
      EqOn k f (Iic (b - 2 * d)) ∧ EqOn k (fun _ ↦ f b) (Ici (b - d)) ∧
      (∀ s ∈ Ioc a b, ContDiffAt ℝ n k s) ∧ (∀ s, k s ∈ segment ℝ (f s) (f b)) ∧
      (∫ s in b - 2 * d..b, ‖deriv k s‖ ^ 2) ≤
        C * ∫ s in b - 2 * d..b, ‖deriv f s‖ ^ 2 := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  refine ⟨8 + 4 * L ^ 2, by positivity, ?_⟩
  intro d hdpos hda
  let l := b - 2 * d
  let r := b - d
  let c := b - 3 * d / 2
  let w := d / 2
  let k := fun s ↦ loopInterpolation f (fun _ ↦ f b) (((s - c) / w + 1) / 2, s)
  have hw : 0 < w := by dsimp [w]; positivity
  have hlr : l < r := by dsimp [l, r]; linarith
  have hrb : r < b := by dsimp [r]; linarith
  have hla : a < l := hda
  have hcw : c - w = l := by dsimp [c, w, l]; ring
  have hcw' : c + w = r := by dsimp [c, w, r]; ring
  obtain ⟨hleft, hright⟩ : EqOn k f (Iic l) ∧ EqOn k (fun _ ↦ f b) (Ici r) := by
    simpa only [k, ← hcw, ← hcw'] using loopInterpolation_const_eqOn_ends f (b := b) hw
  have harg : ContDiff ℝ n (fun s : ℝ ↦ ((s - c) / w + 1) / 2) :=
    (((contDiff_id.sub contDiff_const).div_const w).add contDiff_const).div_const 2
  have hk : ContDiffOn ℝ n k (Ioo a b) := by
    refine (hd.lineMap (contDiffOn_const (c := f b))
      (Real.smoothTransition.contDiff.comp harg).contDiffOn).congr ?_
    intro s _
    simp only [k, loopInterpolation_apply, smoothSegmentPath_def, AffineMap.lineMap_apply_module']
    exact add_comm _ _
  have hkd : ∀ s ∈ Ioc a b, ContDiffAt ℝ n k s := by
    intro s hs
    by_cases hsb : s < b
    · exact hk.contDiffAt (Ioo_mem_nhds hs.1 hsb)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (hright.eventuallyEq_of_mem (Ici_mem_nhds (hrb.trans_le (le_of_not_gt hsb))))
  have hil : IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume l b :=
    hi.mono_set (by
      rw [uIcc_of_le (hlr.trans hrb).le, uIcc_of_le (hla.trans (hlr.trans hrb)).le]
      exact Icc_subset_Icc_left hla.le)
  have hbl : b - l = 2 * d := by dsimp [l]; ring
  have hrl : r - l = d := by dsimp [r, l]; ring
  have hden : 2 * w = d := by dsimp [w]; ring
  have h₁' : (1 : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast h₁
  refine ⟨k, hleft, hright, hkd, ?_, ?_⟩
  · intro s
    dsimp only [k]
    rw [loopInterpolation_apply]
    exact smoothSegmentPath_mem_segment _ _ _
  · exact integral_norm_deriv_sq_loopInterpolation_const_le hla hbl hrl hden
      hdpos hf (hd.of_le h₁') hil hL (fun s hs ↦ (hkd s hs).of_le h₁') hright

end ContinuousOn
