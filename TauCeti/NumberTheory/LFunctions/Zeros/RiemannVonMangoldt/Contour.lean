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
    have hre : 1 / 2 ≤ 1 - s.re := by linarith
    have h := hright (1 - conj s) (by simp [him]) (by simpa using hre)
    exact h (by rw [zetaEntireCompletion_one_sub, zetaEntireCompletion_conj, hz, map_zero])

/-- Nonvanishing of zeta on the right half of the critical strip at a given height implies
nonvanishing of its entire completion on the frontier of the counting rectangle. -/
theorem zetaEntireCompletion_ne_zero_on_counting_frontier {T : ℝ}
    (hT : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    ∀ s ∈ frontier (Rectangle (-1 : ℂ) (2 + T * I)), zetaEntireCompletion s ≠ 0 := by
  intro s hs
  rw [frontier_rectangle, mem_union, mem_reProdIm, mem_reProdIm] at hs
  rcases hs with ⟨_, him⟩ | ⟨hre, _⟩
  · have him' : s.im = 0 ∨ s.im = T := by simpa [mem_insert_iff] using him
    exact him'.elim zetaEntireCompletion_ne_zero_of_im_eq_zero
      (zetaEntireCompletion_ne_zero_of_half_strip hT)
  · have hre' : s.re = -1 ∨ s.re = 2 := by simpa [mem_insert_iff] using hre
    rcases hre' with h | h
    · exact zetaEntireCompletion_ne_zero_of_re_nonpos (by rw [h]; norm_num)
    · exact zetaEntireCompletion_ne_zero_of_one_le_re (by rw [h]; norm_num)

/-- Avoiding zeta zeros on the right half of the critical strip is equivalent to
nonvanishing of the entire completion on the counting frontier. -/
theorem zetaEntireCompletion_ne_zero_on_counting_frontier_iff (T : ℝ) :
    (∀ s ∈ frontier (Rectangle (-1 : ℂ) (2 + T * I)), zetaEntireCompletion s ≠ 0) ↔
      ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0 := by
  refine ⟨fun h σ hσ hz ↦ ?_, zetaEntireCompletion_ne_zero_on_counting_frontier⟩
  have hσ' : σ ∈ [[(-1 : ℝ), 2]] := by
    rw [uIcc_of_le (by norm_num), mem_Icc]
    exact ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
  have hbd : (σ + T * I : ℂ) ∈ frontier (Rectangle (-1 : ℂ) (2 + T * I)) :=
    mem_frontier_rectangle_of_im_eq (by simpa using hσ') (Or.inr (by simp))
  have hσpos : 0 < σ := by linarith [hσ.1]
  exact h _ hbd (zetaEntireCompletion_eq_zero_iff.mpr ⟨hz, by simpa using hσpos⟩)

/-- The positive divisor count of the entire completion on the closed counting rectangle
is the native one-sided zero count. No exclusion of zeros on the top edge is needed. -/
theorem zeroCount_zetaEntireCompletion_counting_rectangle {T : ℝ} (hT : 0 ≤ T) :
    zeroCount zetaEntireCompletion univ (Rectangle (-1 : ℂ) (2 + T * I)) =
      riemannZetaData.zeroCountingFunction T := by
  rw [AnalyticLFunctionData.zeroCountingFunction_def]
  set R := Rectangle (-1 : ℂ) (2 + T * I)
  set S := Icc 0 1 ×ℂ Ioc 0 T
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
    obtain ⟨hζ, hconf⟩ := zero_lt_divisor_completedRiemannZeta_iff_mem_Ioo.mp
      (zero_lt_divisor_zetaEntireCompletion_iff.mp hd)
    have hsim : 0 ≤ s.im ∧ s.im ≤ T := by
      simpa using ((mem_rectangle_iff hre him).mp hs).2
    have hsp : 0 < s.im := hsim.1.lt_of_ne (by
      intro he
      exact zetaEntireCompletion_ne_zero_of_im_eq_zero he.symm
        (zetaEntireCompletion_eq_zero_iff.mpr ⟨hζ, hconf.1⟩))
    exact ⟨⟨hconf.1.le, hconf.2.le⟩, ⟨hsp, hsim.2⟩⟩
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
  have hmero : MeromorphicOn zetaEntireCompletion univ := by
    simpa only [riemannZetaData_entireCompletion] using
      riemannZetaData_hasMeromorphicContinuation.meromorphicOn_entireCompletion
  rw [Contour.argumentPrinciple_rectBoundary_zeroCount (by norm_num) (by simpa using hT)
    (subset_univ _) hmero ?_ ?_,
    zeroCount_zetaEntireCompletion_counting_rectangle hT]
  · intro z hz
    have ha := differentiable_zetaEntireCompletion.analyticAt z
    exact ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
      (zetaEntireCompletion_ne_zero_on_counting_frontier havoid z hz)
  · intro z _
    simpa only [riemannZetaData_entireCompletion] using
      riemannZetaData_hasMeromorphicContinuation.divisor_entireCompletion_nonneg univ z

private theorem continuousOn_logDeriv_zetaEntireCompletion_frontier {T : ℝ}
    (hT : ∀ σ ∈ Ico (1 / 2 : ℝ) 1, riemannZeta (σ + T * I) ≠ 0) :
    ContinuousOn (logDeriv zetaEntireCompletion) (frontier (Rectangle (-1 : ℂ) (2 + T * I))) := by
  intro z hz
  exact ((differentiable_zetaEntireCompletion.analyticAt z).logDeriv
    (zetaEntireCompletion_ne_zero_on_counting_frontier hT z hz)).continuousAt.continuousWithinAt

private theorem riemannZetaSPath_mem_counting_frontier {T t : ℝ} (ht : t ∈ [[(0 : ℝ), 2]]) :
    riemannZetaSPath T t ∈ frontier (Rectangle (-1 : ℂ) (2 + T * I)) := by
  rw [uIcc_of_le zero_le_two] at ht
  rcases le_total t 1 with h | h
  · rw [riemannZetaSPath_of_le_one h]
    have him : t * T ∈ [[0, T]] := by
      rw [mem_uIcc]
      rcases le_total 0 T with hT | hT
      · exact Or.inl ⟨mul_nonneg ht.1 hT, by simpa using mul_le_mul_of_nonneg_right h hT⟩
      · exact Or.inr ⟨by simpa using mul_le_mul_of_nonpos_right h hT,
          mul_nonpos_of_nonneg_of_nonpos ht.1 hT⟩
    exact mem_frontier_rectangle_of_re_eq (Or.inr (by simp)) (by simpa using him)
  · rw [riemannZetaSPath_of_one_le h]
    have hre : 2 - 3 / 2 * (t - 1) ∈ [[(-1 : ℝ), 2]] := by
      rw [uIcc_of_le (by norm_num), mem_Icc]
      exact ⟨by linarith [ht.2], by linarith⟩
    exact mem_frontier_rectangle_of_im_eq
      (by simpa [div_re, mul_re] using hre) (Or.inr (by simp))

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
    hp.continuousOn fun _ ht ↦ riemannZetaSPath_mem_counting_frontier ht
  have hi := hp.intervalIntegrable_deriv.smul_continuousOn hc
  rw [integral_riemannZetaSPath_eq_vertical_sub_horizontal hi]
  have hfold := Complex.integral_rectBoundary_eq_two_mul_I_im_of_reflect
    (a := -1) (b := 2) (T := T) (f := logDeriv zetaEntireCompletion)
    (by simpa only [ofReal_neg, ofReal_one, ofReal_ofNat] using
      continuousOn_logDeriv_zetaEntireCompletion_frontier havoid)
    (by
      apply conj_eq_iff_im.mp
      simp only [← intervalIntegral.intervalIntegral_conj, ← logDeriv_zetaEntireCompletion_conj,
        conj_ofReal]) (by
      intro z _
      have hsum : (((-1 : ℝ) + 2 : ℝ) : ℂ) = 1 := by norm_num
      rw [hsum, logDeriv_zetaEntireCompletion_one_sub, logDeriv_zetaEntireCompletion_conj])
  have hmid : ((-1 : ℝ) + 2) / 2 = 1 / 2 := by norm_num
  rw [ofReal_neg, ofReal_one, ofReal_ofNat, hmid,
    integral_logDeriv_zetaEntireCompletion_counting_rectangle hT havoid] at hfold
  have hi := congrArg Complex.im hfold
  norm_num [mul_im, mul_re] at hi ⊢
  linarith

end TauCeti.LFunctions
