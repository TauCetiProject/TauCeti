/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Algebra.Order.Interval.Set.Group
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import Mathlib.Tactic.Linarith
import TauCeti.Analysis.Calculus.ContDiff.Integrable
import TauCeti.Analysis.Calculus.Deriv.Integrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Order.LeftRight

/-!
# Local smoothing of a curve join

A rescaled smooth transition interpolates between curves. For curves with square-integrable
velocity, the interpolation can make a curve constant
near an endpoint with an energy bound in terms of the original shrinking tail.
The flattening width can also be chosen so that a weighted replacement energy,
an interval-length term and the integral of an auxiliary absolute density have
arbitrarily small sum.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff intervalIntegral Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex interpolation of two normed-space curves with a rescaled smooth cutoff. -/
def smoothJoinBlend (f g : ℝ → E) (c d s : ℝ) : E :=
  smoothSegmentPath (f s) (g s) (((s - c) / d + 1) / 2)

/-- The blend is the left value plus the rescaled transition times the difference. -/
theorem smoothJoinBlend_apply (f g : ℝ → E) (c d s : ℝ) :
    smoothJoinBlend f g c d s =
      f s + Real.smoothTransition (((s - c) / d + 1) / 2) • (g s - f s) :=
  smoothSegmentPath_def _ _ _

/-- Before the scaled transition, the blend is exactly the left curve. -/
@[simp] theorem smoothJoinBlend_eq_left (f g : ℝ → E) (c : ℝ) {d s : ℝ}
    (hd : 0 < d) (hs : s ≤ c - d) : smoothJoinBlend f g c d s = f s := by
  have h : (s - c) / d ≤ -1 := (div_le_iff₀ hd).mpr (by linarith)
  exact smoothSegmentPath_of_nonpos _ _ (by linarith)

/-- After the scaled transition, the blend is exactly the right curve. -/
@[simp] theorem smoothJoinBlend_eq_right (f g : ℝ → E) (c : ℝ) {d s : ℝ}
    (hd : 0 < d) (hs : c + d ≤ s) : smoothJoinBlend f g c d s = g s := by
  have h : 1 ≤ (s - c) / d := (le_div_iff₀ hd).mpr (by linarith)
  exact smoothSegmentPath_of_one_le _ _ (by linarith)

/-- A convex set containing both curve values contains their blended value. -/
theorem smoothJoinBlend_mem_convex (f g : ℝ → E) (c d s : ℝ)
    (K : Set E) (hK : Convex ℝ K) (hf : f s ∈ K) (hg : g s ∈ K) :
    smoothJoinBlend f g c d s ∈ K :=
  hK.segment_subset hf hg (smoothSegmentPath_mem_segment _ _ _)

/-- The blend of two `C^n` curves is `C^n` on their common domain. -/
theorem contDiffOn_smoothJoinBlend {n : ℕ∞} (f g : ℝ → E) (c d : ℝ) (U : Set ℝ)
    (hf : ContDiffOn ℝ n f U) (hg : ContDiffOn ℝ n g U) :
    ContDiffOn ℝ n (smoothJoinBlend f g c d) U := by
  have harg : ContDiff ℝ n (fun s : ℝ ↦ ((s - c) / d + 1) / 2) :=
    (((contDiff_id.sub contDiff_const).div_const d).add contDiff_const).div_const 2
  exact (hf.add ((Real.smoothTransition.contDiff.comp harg).contDiffOn.smul
    (hg.sub hf))).congr fun s _ ↦ smoothJoinBlend_apply f g c d s

/-- Differentiate the actual blend, retaining its cutoff derivative and both curve derivatives. -/
theorem hasDerivAt_smoothJoinBlend (f g : ℝ → E) (c d s : ℝ)
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    HasDerivAt (smoothJoinBlend f g c d)
      (deriv f s + (deriv Real.smoothTransition (((s - c) / d + 1) / 2) / (2 * d)) • (g s - f s) +
        Real.smoothTransition (((s - c) / d + 1) / 2) • (deriv g s - deriv f s)) s := by
  have harg : HasDerivAt (fun r ↦ ((r - c) / d + 1) / 2) (1 / (2 * d)) s := by
    simpa only [id_eq, div_div, mul_comm d 2] using
      ((((hasDerivAt_id s).sub_const c).div_const d).add_const 1).div_const 2
  -- Rewrite the blended function pointwise and match the order of the derivative summands.
  have h₀ := hf.hasDerivAt.add (harg.smoothTransition.smul (hg.hasDerivAt.sub hf.hasDerivAt))
  have h := h₀.congr_of_eventuallyEq
    (Filter.Eventually.of_forall (smoothJoinBlend_apply f g c d))
  simpa only [mul_one_div, Pi.sub_apply, add_assoc, add_comm] using h

private theorem sq_norm_deriv_smoothJoinBlend_const_le {f : ℝ → E} {p : E} {c w d s L U : ℝ}
    (hf' : DifferentiableAt ℝ f s) (hdpos : 0 < d) (hden : 2 * w = d)
    (hL : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ L) (hdisplacement : ‖p - f s‖ ^ 2 ≤ 2 * d * U) :
    ‖deriv (smoothJoinBlend f (fun _ ↦ p) c w) s‖ ^ 2 ≤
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
  have hvel : ‖deriv (smoothJoinBlend f (fun _ ↦ p) c w) s‖ ≤
      2 * ‖deriv f s‖ + L / d * ‖p - f s‖ := by
    rw [(hasDerivAt_smoothJoinBlend f (fun _ ↦ p) c w s hf' (differentiableAt_const _)).deriv]
    simp only [deriv_const, zero_sub]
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

private theorem integral_sq_norm_deriv_smoothJoinBlend_const_le
    {f : ℝ → E} {a l r b c w d L : ℝ} (hal : a < l) (hlr : l < r) (hrb : r < b)
    (hbl : b - l = 2 * d) (hrl : r - l = d) (hden : 2 * w = d) (hdpos : 0 < d)
    (hf : ContinuousOn f (Icc a b)) (hd : ContDiffOn ℝ 1 f (Ioo a b))
    (hi : IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume l b)
    (hL : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ L) :
    let k := smoothJoinBlend f (fun _ ↦ f b) c w
    (∀ s ∈ Ioc a b, ContDiffAt ℝ 1 k s) → EqOn k (fun _ ↦ f b) (Ici r) →
      (∫ s in l..b, ‖deriv k s‖ ^ 2) ≤ (8 + 4 * L ^ 2) * ∫ s in l..b, ‖deriv f s‖ ^ 2 := by
  intro k hkd hright
  let U := ∫ s in l..b, ‖deriv f s‖ ^ 2
  have hki := intervalIntegrable_sq_norm_deriv_of_eqOn_Ici hal (hlr.trans hrb).le hrb
    (fun s hs ↦ hkd s ⟨hs.1, hs.2.le⟩) hright (ν := volume)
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
    refine sq_norm_deriv_smoothJoinBlend_const_le
      ((hd.contDiffAt (isOpen_Ioo.mem_nhds hs')).differentiableAt (by norm_num)) hdpos hden hL ?_
    simpa only [hbl] using ContinuousOn.sq_norm_sub_right_le_mul_integral_sq_norm_deriv
      (hf.mono (Icc_subset_Icc_left hal.le)) hs.1 hsb.le
      ((hd.differentiableOn one_ne_zero).mono (Ioo_subset_Ioo_left hal.le)) hi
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

/-- A curve with square-integrable velocity can be made constant near its right endpoint,
preserving the part before a shrinking interval. The energy of the replacement is bounded
by a constant times the original energy on that interval. -/
theorem exists_contDiffAt_eqOn_left_eqOn_right_const_of_intervalIntegrable_sq_norm_deriv
    {f : ℝ → E} {a b : ℝ} {K : Set E}
    (hf : ContinuousOn f (Icc a b)) (hd : ContDiffOn ℝ 1 f (Ioo a b))
    (hi : IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume a b)
    (hK : Convex ℝ K) (hm : MapsTo f (Icc a b) K) :
    ∃ C > 0, ∀ d > 0, a < b - 2 * d → ∃ k : ℝ → E,
      EqOn k f (Iic (b - 2 * d)) ∧ EqOn k (fun _ ↦ f b) (Ici (b - d)) ∧
      (∀ s ∈ Ioc a b, ContDiffAt ℝ 1 k s) ∧ MapsTo k (Icc a b) K ∧
      (∫ s in b - 2 * d..b, ‖deriv k s‖ ^ 2) ≤
        C * ∫ s in b - 2 * d..b, ‖deriv f s‖ ^ 2 := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  refine ⟨8 + 4 * L ^ 2, by positivity, ?_⟩
  intro d hdpos hda
  let l := b - 2 * d
  let r := b - d
  let c := b - 3 * d / 2
  let w := d / 2
  let k := smoothJoinBlend f (fun _ ↦ f b) c w
  have hw : 0 < w := by dsimp [w]; positivity
  have hlr : l < r := by dsimp [l, r]; linarith
  have hrb : r < b := by dsimp [r]; linarith
  have hla : a < l := hda
  have hcw : c - w = l := by dsimp [c, w, l]; ring
  have hcw' : c + w = r := by dsimp [c, w, r]; ring
  have hleft : EqOn k f (Iic l) := fun s hs ↦
    smoothJoinBlend_eq_left _ _ _ hw (hcw ▸ hs)
  have hright : EqOn k (fun _ ↦ f b) (Ici r) := fun s hs ↦
    smoothJoinBlend_eq_right _ _ _ hw (hcw' ▸ hs)
  have hkd : ∀ s ∈ Ioc a b, ContDiffAt ℝ 1 k s := by
    intro s hs
    by_cases hsb : s < b
    · exact (contDiffOn_smoothJoinBlend f (fun _ ↦ f b) c w _ hd contDiffOn_const).contDiffAt
        (Ioo_mem_nhds hs.1 hsb)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (hright.eventuallyEq_of_mem (Ici_mem_nhds (hrb.trans_le (le_of_not_gt hsb))))
  have hkb : MapsTo k (Icc a b) K := fun s hs ↦
    smoothJoinBlend_mem_convex f (fun _ ↦ f b) c w s K hK (hm hs)
      (hm ⟨(hla.trans (hlr.trans hrb)).le, le_rfl⟩)
  have hil : IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume l b :=
    hi.mono_set (by
      rw [uIcc_of_le (hlr.trans hrb).le, uIcc_of_le (hla.trans (hlr.trans hrb)).le]
      exact Icc_subset_Icc_left hla.le)
  have hbl : b - l = 2 * d := by dsimp [l]; ring
  have hrl : r - l = d := by dsimp [r, l]; ring
  have hden : 2 * w = d := by dsimp [w]; ring
  refine ⟨k, hleft, hright, hkd, hkb, ?_⟩
  exact integral_sq_norm_deriv_smoothJoinBlend_const_le hla hlr hrb hbl hrl hden
    hdpos hf hd hil hL hkd hright

/-- Flatten the terminal portion of a curve so that a weighted energy and integral bound
on the modified interval is arbitrarily small. -/
theorem exists_contDiffAt_eqOn_left_eqOn_right_const_add_integral_le
    {f : ℝ → E} {v : ℝ → ℝ} {a b A C ε : ℝ} {K : Set E}
    (hf : ContinuousOn f (Icc a b)) (hab : a < b) (hε : 0 < ε)
    (hd : ContDiffOn ℝ 1 f (Ioo a b))
    (hi : IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume a b)
    (hv : IntervalIntegrable v volume a b) (hK : Convex ℝ K) (hm : MapsTo f (Icc a b) K)
    (hA : 0 ≤ A) :
    ∃ d > 0, a < b - 2 * d ∧ ∃ k : ℝ → E,
      EqOn k f (Iic (b - 2 * d)) ∧ EqOn k (fun _ ↦ f b) (Ici (b - d)) ∧
      (∀ s ∈ Ioc a b, ContDiffAt ℝ 1 k s) ∧ MapsTo k (Icc a b) K ∧
      A * (∫ s in b - 2 * d..b, ‖deriv k s‖ ^ 2) + C * (b - (b - 2 * d)) +
        (∫ s in b - 2 * d..b, |v s|) ≤ ε := by
  obtain ⟨B, _, hsplice⟩ :=
    hf.exists_contDiffAt_eqOn_left_eqOn_right_const_of_intervalIntegrable_sq_norm_deriv hd hi hK hm
  let F : ℝ → ℝ := fun t ↦ A * B * (∫ s in t..b, ‖deriv f s‖ ^ 2) + C * (b - t) +
    ∫ s in t..b, |v s|
  have htail (w : ℝ → ℝ) (hw : IntervalIntegrable w volume a b) :
      ContinuousOn (fun t ↦ ∫ s in t..b, w s) (Icc a b) := by
    simpa only [uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval_left ((intervalIntegrable_iff').mp hw)
  have hF : ContinuousOn F (Icc a b) :=
    (((htail _ hi).const_mul (A * B)).add
      ((continuousOn_const.sub continuous_id.continuousOn).const_mul C)).add (htail _ hv.abs)
  have hFb : F b = 0 := by simp [F]
  obtain ⟨t, ht, hFt⟩ := (hF b ⟨hab.le, le_rfl⟩).exists_mem_Ioo_lt_of_Icc_right hab (hFb ▸ hε)
  let d := (b - t) / 2
  have hdpos : 0 < d := half_pos (sub_pos.mpr ht.2)
  have hteq : b - 2 * d = t := by dsimp [d]; ring
  have hda : a < b - 2 * d := hteq.symm ▸ ht.1
  rw [← hteq] at hFt
  obtain ⟨k, hL, hR, hk, hkpos, henergy⟩ := hsplice d hdpos hda
  refine ⟨d, hdpos, hda, k, hL, hR, hk, hkpos, ?_⟩
  exact (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left henergy hA) _) _).trans (by
    dsimp only [F] at hFt
    rw [← mul_assoc]
    exact hFt.le)

/-- Flatten the initial portion with an arbitrarily small weighted energy and integral
bound, keeping the curve constant near the left endpoint and unchanged on the tail. -/
theorem exists_contDiffAt_eqOn_left_const_eqOn_right_add_integral_le
    {f : ℝ → E} {v : ℝ → ℝ} {a b A C ε : ℝ} {K : Set E}
    (hf : ContinuousOn f (Icc a b)) (hab : a < b) (hε : 0 < ε)
    (hd : ContDiffOn ℝ 1 f (Ioo a b))
    (hi : IntervalIntegrable (fun s ↦ ‖deriv f s‖ ^ 2) volume a b)
    (hv : IntervalIntegrable v volume a b) (hK : Convex ℝ K) (hm : MapsTo f (Icc a b) K)
    (hA : 0 ≤ A) :
    ∃ d > 0, a + 2 * d < b ∧ ∃ k : ℝ → E,
      EqOn k (fun _ ↦ f a) (Iic (a + d)) ∧ EqOn k f (Ici (a + 2 * d)) ∧
      (∀ s ∈ Ico a b, ContDiffAt ℝ 1 k s) ∧ MapsTo k (Icc a b) K ∧
      A * (∫ s in a..a + 2 * d, ‖deriv k s‖ ^ 2) + C * (a + 2 * d - a) +
        (∫ s in a..a + 2 * d, |v s|) ≤ ε := by
  have hcc : MapsTo (fun s : ℝ ↦ -s) (Icc (-b) (-a)) (Icc a b) :=
    fun _ hs ↦ by simpa only [Set.neg_mem_Icc_iff] using hs
  have hoo : MapsTo (fun s : ℝ ↦ -s) (Ioo (-b) (-a)) (Ioo a b) :=
    fun _ hs ↦ by simpa only [Set.neg_mem_Ioo_iff] using hs
  have hi' : IntervalIntegrable (fun s ↦ ‖deriv (fun t ↦ f (-t)) s‖ ^ 2) volume (-b) (-a) := by
    simp only [deriv_comp_neg, norm_neg]
    exact (IntervalIntegrable.iff_comp_neg (by finiteness)).mp hi.symm
  have hv' : IntervalIntegrable (fun s ↦ v (-s)) volume (-b) (-a) :=
    (IntervalIntegrable.iff_comp_neg (by finiteness)).mp hv.symm
  obtain ⟨d, hdp, hdb, g, hl, hr, hg, hgm, he⟩ :=
    ContinuousOn.exists_contDiffAt_eqOn_left_eqOn_right_const_add_integral_le
      (hf.comp continuous_neg.continuousOn hcc)
      (A := A) (C := C) (neg_lt_neg hab) hε (hd.comp contDiff_neg.contDiffOn hoo) hi' hv' hK
      (hm.comp hcc) hA
  refine ⟨d, hdp, by linarith, fun s ↦ g (-s), ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : -a - d ≤ -s := by linarith [mem_Iic.mp hs]
    simpa only [Function.comp_apply, neg_neg] using hr (mem_Ici.mpr hs')
  · intro s hs
    have hs' : -s ≤ -a - 2 * d := by linarith [mem_Ici.mp hs]
    simpa only [Function.comp_apply, neg_neg] using hl (mem_Iic.mpr hs')
  · intro s hs
    exact (hg (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).comp s contDiff_neg.contDiffAt
  · intro s hs
    exact hgm ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · simp only [deriv_comp_neg, norm_neg] at he ⊢
    rw [intervalIntegral.integral_comp_neg (fun s ↦ ‖deriv g s‖ ^ 2)]
    rw [intervalIntegral.integral_comp_neg (fun s ↦ |v s|)] at he
    have harg : -(-a - 2 * d) = a + 2 * d := by ring
    have hwidth : -a - (-a - 2 * d) = a + 2 * d - a := by ring
    have hneg : -(a + 2 * d) = -a - 2 * d := by ring
    rw [hneg]
    simpa only [neg_neg, harg, hwidth] using he

end ContinuousOn
