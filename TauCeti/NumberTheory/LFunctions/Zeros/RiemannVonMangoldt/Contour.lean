/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Contour.Argument.Rectangle.Divisor
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.RiemannVonMangoldt.Argument
import TauCeti.Analysis.Contour.Curve.SymmetricRectangle
import TauCeti.NumberTheory.LFunctions.Zeros.Divisor
import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# The Riemann–von Mangoldt counting contour

For a nonnegative height that avoids zeta-zero ordinates, the argument principle for the
entire completion expresses the number of zeros as a contour integral. Reflection and
conjugation fold the integral onto the path defining `riemannZetaS`. This gives the
contour reduction before estimating or evaluating the contributions to the argument.

The proof uses the native count and contour APIs to adapt [the boundary nonvanishing proof][xi]
and [the folded zero-count formula][rvm] in Axiom Math's `ZetaZerosV2`.

[xi]: https://github.com/AxiomMath/ZetaZerosV2/blob/1d7edeb4e67096f9da1b37cd4b763e8b73886655/ZetaZeros/Analytic/Xi.lean#L221-L271
[rvm]: https://github.com/AxiomMath/ZetaZerosV2/blob/1d7edeb4e67096f9da1b37cd4b763e8b73886655/ZetaZeros/ZeroCount/RiemannVonMangoldt.lean#L260-L306
-/

public section

open Complex ComplexConjugate Filter MeasureTheory Set
open scoped Real Topology Interval

namespace TauCeti.LFunctions

private theorem analyticAt_zetaEntireCompletion (s : ℂ) :
    AnalyticAt ℂ zetaEntireCompletion s :=
  differentiable_zetaEntireCompletion.analyticAt s

private theorem meromorphicOn_zetaEntireCompletion : MeromorphicOn zetaEntireCompletion univ :=
  fun s _ ↦ (analyticAt_zetaEntireCompletion s).meromorphicAt

/-- The entire completion vanishes exactly at the zeta zeros of positive real part. -/
theorem zetaEntireCompletion_eq_zero_iff {s : ℂ} :
    zetaEntireCompletion s = 0 ↔ riemannZeta s = 0 ∧ 0 < s.re := by
  have hiff (hs : s.re ∈ Ioo (0 : ℝ) 1) :
      zetaEntireCompletion s = 0 ↔ riemannZeta s = 0 := by
    have h0 : s ≠ 0 := by rintro rfl; simpa using hs.1
    have h1 : s ≠ 1 := by rintro rfl; simpa using hs.2
    rw [zetaEntireCompletion_eq_mul h0 h1, riemannZeta_def_of_ne_zero h0]
    simp only [mul_eq_zero, h0, sub_ne_zero.mpr h1, false_or, div_eq_zero_iff,
      Gammaℝ_ne_zero_of_re_pos hs.1, or_false]
  constructor
  · intro hs
    have hr := re_mem_Ioo_of_zetaEntireCompletion_eq_zero hs
    exact ⟨(hiff hr).mp hs, hr.1⟩
  · rintro ⟨hz, hr⟩
    have hre : s.re < 1 := lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz
    exact (hiff ⟨hr, hre⟩).mpr hz

/-- The entire completion of the Riemann zeta function does not vanish on the real axis. -/
theorem zetaEntireCompletion_ofReal_ne_zero (x : ℝ) : zetaEntireCompletion x ≠ 0 := by
  intro hx
  have h := re_mem_Ioo_of_zetaEntireCompletion_eq_zero hx
  have hz := (zetaEntireCompletion_eq_zero_iff.mp hx).1
  open scoped ComplexOrder in
  exact (ne_of_lt (riemannZeta_lt_zero (by simpa using h.1) (by simpa using h.2))) hz

private theorem zetaEntireCompletion_ne_zero_of_im_eq_zero {s : ℂ} (hs : s.im = 0) :
    zetaEntireCompletion s ≠ 0 := by
  have he : s = (s.re : ℂ) := by apply Complex.ext <;> simp [hs]
  exact he ▸ zetaEntireCompletion_ofReal_ne_zero s.re

private theorem zetaEntireCompletion_ne_zero_of_half_strip {T : ℝ}
    (hT : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0)
    {s : ℂ} (him : s.im = T) : zetaEntireCompletion s ≠ 0 := by
  have hright : ∀ z : ℂ, z.im = T → 1 / 2 ≤ z.re → zetaEntireCompletion z ≠ 0 := by
    intro z hzi hzr hz
    have hconf := re_mem_Ioo_of_zetaEntireCompletion_eq_zero hz
    have he : z = z.re + T * I := by apply Complex.ext <;> simp [hzi]
    exact hT z.re ⟨hzr, hconf.2⟩
      (he ▸ (zetaEntireCompletion_eq_zero_iff.mp hz).1)
  rcases le_total (1 / 2) s.re with hs | hs
  · exact hright s him hs
  · intro hz
    have h := hright (1 - conj s) (by simp [him]) (by simp; linarith)
    exact h (by rw [zetaEntireCompletion_one_sub, zetaEntireCompletion_conj, hz, map_zero])

/-- Nonvanishing of zeta on the right half of the critical strip at a given height implies
nonvanishing of its entire completion on the frontier of the counting rectangle. -/
theorem zetaEntireCompletion_ne_zero_on_counting_frontier {T : ℝ}
    (hT : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    ∀ s ∈ frontier (Rectangle (-1 : ℂ) (2 + T * I)), zetaEntireCompletion s ≠ 0 := by
  intro s hs
  rw [frontier_rectangle, mem_union, mem_reProdIm, mem_reProdIm] at hs
  norm_num [mem_insert_iff, mem_singleton_iff] at hs
  rcases hs with ⟨_, h | h⟩ | ⟨h | h, _⟩
  · exact zetaEntireCompletion_ne_zero_of_im_eq_zero h
  · exact zetaEntireCompletion_ne_zero_of_half_strip hT h
  · exact zetaEntireCompletion_ne_zero_of_re_nonpos (by rw [h]; norm_num)
  · exact zetaEntireCompletion_ne_zero_of_one_le_re (by rw [h]; norm_num)

/-- Avoiding zeta zeros on the right half of the critical strip is equivalent to
nonvanishing of the entire completion on the counting frontier. -/
theorem zetaEntireCompletion_ne_zero_on_counting_frontier_iff (T : ℝ) :
    (∀ s ∈ frontier (Rectangle (-1 : ℂ) (2 + T * I)), zetaEntireCompletion s ≠ 0) ↔
      ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0 := by
  refine ⟨fun h σ hσ hz ↦ ?_, zetaEntireCompletion_ne_zero_on_counting_frontier⟩
  have hbd : (σ + T * I : ℂ) ∈ frontier (Rectangle (-1 : ℂ) (2 + T * I)) := by
    rw [frontier_rectangle, mem_union, mem_reProdIm]
    left
    norm_num [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 2)]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  apply h _ hbd
  exact zetaEntireCompletion_eq_zero_iff.mpr ⟨hz, by simp; linarith [hσ.1]⟩

/-- The positive divisor count of the entire completion on the closed counting rectangle
is the native one-sided zero count. No exclusion of zeros on the top edge is needed. -/
theorem zeroCount_zetaEntireCompletion_counting_rectangle {T : ℝ} (hT : 0 ≤ T) :
    zeroCount zetaEntireCompletion univ (Rectangle (-1 : ℂ) (2 + T * I)) =
      riemannZetaData.zeroCountingFunction T := by
  let R := Rectangle (-1 : ℂ) (2 + T * I)
  let S := (Icc 0 1 ×ℂ Ioc 0 T)
  have hre : (-1 : ℂ).re ≤ (2 + T * I : ℂ).re := by norm_num
  have him : (-1 : ℂ).im ≤ (2 + T * I : ℂ).im := by simpa using hT
  have hsub : S ⊆ R := by
    intro s hs
    rw [mem_reProdIm, mem_Icc, mem_Ioc] at hs
    apply (mem_rectangle_iff hre him).mpr
    simpa using And.intro (And.intro (by linarith [hs.1.1] : -1 ≤ s.re)
      (by linarith [hs.1.2] : s.re ≤ 2)) (And.intro hs.2.1.le hs.2.2)
  have hzero : ∀ s ∈ R, 0 < MeromorphicOn.divisor zetaEntireCompletion univ s → s ∈ S := by
    intro s hs hd
    have hz : zetaEntireCompletion s = 0 := by
      by_contra hn
      rw [meromorphicOn_zetaEntireCompletion.divisor_eq_analyticOrderNatAt
        (analyticAt_zetaEntireCompletion s) (mem_univ s), analyticOrderNatAt,
        (analyticAt_zetaEntireCompletion s).analyticOrderAt_eq_zero.mpr hn] at hd
      simp at hd
    have hconf := re_mem_Ioo_of_zetaEntireCompletion_eq_zero hz
    have hsim : 0 ≤ s.im ∧ s.im ≤ T := by
      simpa using ((mem_rectangle_iff hre him).mp hs).2
    have hsp : 0 < s.im := hsim.1.lt_of_ne (by
      intro he
      exact zetaEntireCompletion_ne_zero_of_im_eq_zero he.symm hz)
    exact ⟨⟨hconf.1.le, hconf.2.le⟩, ⟨hsp, hsim.2⟩⟩
  rw [AnalyticLFunctionData.zeroCountingFunction_def]
  change zeroCount zetaEntireCompletion univ R = zeroCount riemannZetaData.completed univ S
  rw [← riemannZetaData_hasMeromorphicContinuation.zeroCount_entireCompletion,
    riemannZetaData_entireCompletion, ← zeroCount_inter_eq_self hzero,
    inter_eq_right.mpr hsub]

/-- At a nonnegative height avoiding zero ordinates, the logarithmic-derivative contour
integral counts the completed zeta zeros with multiplicity. -/
theorem integral_logDeriv_zetaEntireCompletion_counting_rectangle {T : ℝ} (hT : 0 ≤ T)
    (havoid : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    (∫ t in (0 : ℝ)..4, deriv (rectBoundary (-1 : ℂ) (2 + T * I)) t •
      logDeriv zetaEntireCompletion (rectBoundary (-1 : ℂ) (2 + T * I) t)) =
      2 * π * I * (riemannZetaData.zeroCountingFunction T : ℂ) := by
  rw [Contour.argumentPrinciple_rectBoundary_zeroCount (by norm_num) (by simpa using hT)
    (subset_univ _) meromorphicOn_zetaEntireCompletion ?_ ?_,
    zeroCount_zetaEntireCompletion_counting_rectangle hT]
  · intro z hz
    exact (analyticAt_zetaEntireCompletion z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (zetaEntireCompletion_ne_zero_on_counting_frontier havoid z hz)
  · intro z _
    simpa only [riemannZetaData_entireCompletion] using
      riemannZetaData_hasMeromorphicContinuation.divisor_entireCompletion_nonneg univ z

private theorem continuousOn_logDeriv_zetaEntireCompletion_frontier {T : ℝ}
    (hT : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    ContinuousOn (logDeriv zetaEntireCompletion) (frontier (Rectangle (-1 : ℂ) (2 + T * I))) := by
  intro z hz
  exact ((analyticAt_zetaEntireCompletion z).logDeriv
    (zetaEntireCompletion_ne_zero_on_counting_frontier hT z hz)).continuousAt.continuousWithinAt

private theorem integral_zetaSPath_first_edge (T : ℝ) (f : ℂ → ℂ) :
    (∫ t in (0 : ℝ)..1, deriv (riemannZetaSPath T) t • f (riemannZetaSPath T t)) =
      I • ∫ y in (0 : ℝ)..T, f (2 + y * I) := by
  have he : (∫ t in (0 : ℝ)..1, deriv (riemannZetaSPath T) t • f (riemannZetaSPath T t)) =
      ∫ t in (0 : ℝ)..1, I • (T • f (2 + (T * t : ℝ) * I)) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_lt zero_lt_one]
    intro t ht
    have htlt := ht.2
    change deriv (riemannZetaSPath T) t • f (riemannZetaSPath T t) =
      I • (T • f (2 + (T * t : ℝ) * I))
    rw [deriv_riemannZetaSPath_of_lt_one htlt, riemannZetaSPath_of_le_one htlt.le]
    push_cast
    simp only [smul_eq_mul, Complex.real_smul]
    ring_nf
  rw [he]
  simp only [intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_left (fun y : ℝ ↦ f (2 + y * I)) T]
  simp

private theorem integral_zetaSPath_second_edge (T : ℝ) (f : ℂ → ℂ) :
    (∫ t in (1 : ℝ)..2, deriv (riemannZetaSPath T) t • f (riemannZetaSPath T t)) =
      -(∫ x in (1 / 2 : ℝ)..2, f (x + T * I)) := by
  have he : (∫ t in (1 : ℝ)..2, deriv (riemannZetaSPath T) t • f (riemannZetaSPath T t)) =
      ∫ t in (1 : ℝ)..2, (-3 / 2 : ℝ) • f (((-3 / 2) * t + 7 / 2 : ℝ) + T * I) := by
    apply intervalIntegral.integral_congr_uIoo
    rw [uIoo_of_lt one_lt_two]
    intro t ht
    change deriv (riemannZetaSPath T) t • f (riemannZetaSPath T t) =
      (-3 / 2 : ℝ) • f (((-3 / 2) * t + 7 / 2 : ℝ) + T * I)
    rw [deriv_riemannZetaSPath_of_one_lt ht.1, riemannZetaSPath_of_one_le ht.1.le]
    simp only [smul_eq_mul, Complex.real_smul]
    push_cast
    ring_nf
  rw [he, intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_add (fun x : ℝ ↦ f (x + T * I)) (-3 / 2) (7 / 2)]
  norm_num
  exact intervalIntegral.integral_symm _ _

/-- The integral along the path defining `S(T)` splits into its coordinate integrals. -/
theorem integral_riemannZetaSPath_eq_vertical_sub_horizontal {f : ℂ → ℂ} {T : ℝ}
    (hf : IntervalIntegrable (fun t ↦ deriv (riemannZetaSPath T) t •
      f (riemannZetaSPath T t)) volume 0 2) :
    (∫ t in (0 : ℝ)..2, deriv (riemannZetaSPath T) t • f (riemannZetaSPath T t)) =
      I • (∫ y in (0 : ℝ)..T, f (2 + y * I)) - ∫ x in (1 / 2 : ℝ)..2, f (x + T * I) := by
  have hmid : (1 : ℝ) ∈ [[0, 2]] := by norm_num
  have hfirst := hf.mono_set (uIcc_subset_uIcc_left hmid)
  have hsecond := hf.mono_set (uIcc_subset_uIcc_right hmid)
  rw [← intervalIntegral.integral_add_adjacent_intervals hfirst hsecond,
    integral_zetaSPath_first_edge, integral_zetaSPath_second_edge, sub_eq_add_neg]

private theorem riemannZetaSPath_mem_counting_frontier {T t : ℝ} (ht : t ∈ Icc (0 : ℝ) 3) :
    riemannZetaSPath T t ∈ frontier (Rectangle (-1 : ℂ) (2 + T * I)) := by
  rw [frontier_rectangle, mem_union, mem_reProdIm, mem_reProdIm]
  rcases le_total t 1 with h | h
  · right
    rw [riemannZetaSPath_of_le_one h]
    refine ⟨by simp, ?_⟩
    have him : (2 + t * T * I : ℂ).im = t * T := by simp
    rw [him]
    have h₀ : (-1 : ℂ).im = 0 := by simp
    have hT : (2 + T * I : ℂ).im = T := by simp
    rw [h₀, hT, mem_uIcc]
    rcases le_total 0 T with hT | hT
    · exact Or.inl ⟨mul_nonneg ht.1 hT,
        by simpa using mul_le_mul_of_nonneg_right h hT⟩
    · exact Or.inr ⟨by simpa using mul_le_mul_of_nonpos_right h hT,
        mul_nonpos_of_nonneg_of_nonpos ht.1 hT⟩
  · left
    rw [riemannZetaSPath_of_one_le h]
    refine ⟨?_, by simp⟩
    have hre : (2 - 3 / 2 * (t - 1) + T * I : ℂ).re = 2 - 3 / 2 * (t - 1) := by
      norm_num [div_re, mul_re]
    rw [hre]
    norm_num [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 2)]
    constructor <;> linarith [ht.2]

/-- At every nonnegative height that avoids zero ordinates, the zero count is recovered by the
imaginary part of the logarithmic-derivative integral on the same path that defines `S(T)`. -/
theorem pi_mul_zeroCountingFunction_eq_im_integral_logDeriv_zetaEntireCompletion {T : ℝ}
    (hT : 0 ≤ T) (havoid : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    π * (riemannZetaData.zeroCountingFunction T : ℝ) =
      (∫ t in (0 : ℝ)..2, deriv (riemannZetaSPath T) t •
        logDeriv zetaEntireCompletion (riemannZetaSPath T t)).im := by
  have hp := isPiecewiseC1On_riemannZetaSPath T
  have hc : ContinuousOn (fun t ↦ logDeriv zetaEntireCompletion (riemannZetaSPath T t))
      [[(0 : ℝ), 2]] := (continuousOn_logDeriv_zetaEntireCompletion_frontier havoid).comp
    hp.continuousOn fun _ ht ↦ riemannZetaSPath_mem_counting_frontier
      (Icc_subset_Icc le_rfl (by norm_num)
        ((uIcc_of_le (zero_le_two : (0 : ℝ) ≤ 2)) ▸ ht))
  have hi := hp.intervalIntegrable_deriv.smul_continuousOn hc
  rw [integral_riemannZetaSPath_eq_vertical_sub_horizontal hi]
  have hfold := Complex.integral_rectBoundary_eq_two_mul_I_im_of_reflect
    (a := -1) (b := 2) (T := T) (f := logDeriv zetaEntireCompletion)
    (by simpa only [ofReal_neg, ofReal_one, ofReal_ofNat] using
      continuousOn_logDeriv_zetaEntireCompletion_frontier havoid)
    (by
      apply conj_eq_iff_im.mp
      simp only [intervalIntegral, map_sub, ← integral_conj, ← logDeriv_zetaEntireCompletion_conj,
        conj_ofReal]) (by
      intro z _
      norm_num
      rw [logDeriv_zetaEntireCompletion_one_sub, logDeriv_zetaEntireCompletion_conj])
  have hmid : ((-1 : ℝ) + 2) / 2 = 1 / 2 := by norm_num
  rw [ofReal_neg, ofReal_one, ofReal_ofNat, hmid,
    integral_logDeriv_zetaEntireCompletion_counting_rectangle hT havoid] at hfold
  have hi := congrArg Complex.im hfold
  norm_num [mul_im, mul_re] at hi ⊢
  linarith

end TauCeti.LFunctions
