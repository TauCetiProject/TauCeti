/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.L2Multiplier.Basic
public import TauCeti.MeasureTheory.Integral.CalderonZygmund.Operator
import Mathlib.Analysis.Convex.Integral
import TauCeti.Analysis.Fourier.CompactSupport
import TauCeti.Analysis.Fourier.Interval
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Uniqueness

/-!
# A Mihlin multiplier whose kernel is not a standard kernel

On the real line, the Mihlin–Hörmander theorem asks for one derivative of the symbol `m`: the bounds
`‖m ξ‖ ≤ A` and `‖m' ξ‖ ≤ A / |ξ|` for `ξ ≠ 0`. The kernel of the multiplier then satisfies
Hörmander's integral condition
(`ContDiffBump.exists_setLIntegral_eNorm_multiplierKernel_sub_sub_le`). It need not be a standard
kernel, which is proved for symbols with more than `n + δ = 1 + δ` derivatives
(`ContDiffBump.exists_hasStandardKernel_fourierMultiplierCLM`).

The example is the Fourier transform `m = 𝓕 1_{[1, 2]}` of the indicator function of `[1, 2]`.

* It is smooth and satisfies Mihlin's condition of order `1` with constant `4`
  (`contDiff_symbol`, `norm_iteratedFDeriv_symbol_le`), since `2πi ξ m ξ = 𝐞 (-ξ) - 𝐞 (-2ξ)` has a
  bounded derivative.
* Its multiplier is convolution with `1_{[1, 2]}`, whose kernel `1_{[1, 2]} (x - y)` jumps across
  `x - y = 2`. A standard kernel is continuous off the diagonal, so the multiplier has no standard
  kernel, for any constant and any exponent (`not_hasStandardKernel_fourierMultiplierCLM`).

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Section 6.2.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal FourierTransform ContDiff Topology

namespace TauCeti.Examples.MihlinHormander

/-- The symbol `𝓕 1_{[1, 2]}` on the real line. -/
def symbol : ℝ → ℂ := 𝓕 ((Icc 1 2).indicator (1 : ℝ → ℂ))

/-- The symbol is the Fourier transform of the indicator function of `[1, 2]`. -/
theorem symbol_def : symbol = 𝓕 ((Icc 1 2).indicator (1 : ℝ → ℂ)) :=
  (rfl)

private theorem integrable_indicator : Integrable ((Icc 1 2).indicator (1 : ℝ → ℂ)) :=
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc

/-- The symbol `𝓕 1_{[1, 2]}` is smooth. -/
theorem contDiff_symbol : ContDiff ℝ ∞ symbol := by
  rw [symbol_def]
  exact integrable_indicator.contDiff_fourier_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_indicator_subset)

/-- The symbol `𝓕 1_{[1, 2]}` is bounded by `1`. -/
theorem norm_symbol_le (ξ : ℝ) : ‖symbol ξ‖ ≤ 1 := by
  rw [symbol_def, norm_fourier_indicator_Icc_one one_le_two]
  norm_num [Real.abs_sinc_le_one]

/-- The symbol `𝓕 1_{[1, 2]}` is essentially bounded, so it defines a multiplier on `L²`. -/
theorem memLp_symbol : MemLp symbol ∞ volume :=
  memLp_top_of_bound contDiff_symbol.continuous.aestronglyMeasurable 1 (.of_forall norm_symbol_le)

/-- The derivative of `𝓕 1_{[1, 2]}` is `O(1 / |ξ|)`. -/
theorem abs_mul_norm_deriv_symbol_le (ξ : ℝ) : |ξ| * ‖deriv symbol ξ‖ ≤ 4 := by
  have hd : HasDerivAt symbol (deriv symbol ξ) ξ :=
    (contDiff_symbol.differentiable (by simp)).differentiableAt.hasDerivAt
  have hξ : HasDerivAt (fun ξ : ℝ ↦ (ξ : ℂ)) 1 ξ := by
    simpa using (hasDerivAt_id ξ).ofReal_comp
  -- Differentiate `2πi ξ m ξ = 𝐞 (-ξ) - 𝐞 (-2ξ)`.
  have h₁ : HasDerivAt (fun ξ : ℝ ↦ (2 * π * Complex.I * ξ) * symbol ξ)
      (2 * π * Complex.I * 1 * symbol ξ + 2 * π * Complex.I * ξ * deriv symbol ξ) ξ :=
    (hξ.const_mul (2 * π * Complex.I)).mul hd
  have h₂ (c : ℝ) : HasDerivAt (fun ξ : ℝ ↦ (𝐞 (-(c * ξ)) : ℂ))
      ((-c) • (2 * π * Complex.I * 𝐞 (-(c * ξ)))) ξ := by
    have hc : HasDerivAt (fun ξ : ℝ ↦ -(c * ξ)) (-c) ξ := by
      simpa [Function.comp_def] using! ((hasDerivAt_id ξ).const_mul c).neg
    exact HasDerivAt.scomp (g₁ := fun x : ℝ ↦ (𝐞 x : ℂ)) (h := fun ξ : ℝ ↦ -(c * ξ)) ξ
      (hasDerivAt_fourierChar (-(c * ξ))) hc
  have h₃ := h₁.unique (((h₂ 1).sub (h₂ 2)).congr_of_eventuallyEq
    (.of_forall fun ξ ↦ by
      rw [symbol_def]
      exact two_pi_mul_I_mul_fourier_indicator_Icc_one one_le_two ξ))
  have h₄ : ξ * deriv symbol ξ = 2 * 𝐞 (-(2 * ξ)) - 𝐞 (-(1 * ξ)) - symbol ξ := by
    refine mul_left_cancel₀ Complex.two_pi_I_ne_zero ?_
    simp only [Complex.real_smul] at h₃
    push_cast at h₃
    linear_combination h₃
  calc |ξ| * ‖deriv symbol ξ‖ = ‖2 * (𝐞 (-(2 * ξ)) : ℂ) - 𝐞 (-(1 * ξ)) - symbol ξ‖ := by
        rw [← h₄, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ‖2 * (𝐞 (-(2 * ξ)) : ℂ)‖ + ‖(𝐞 (-(1 * ξ)) : ℂ)‖ + ‖symbol ξ‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ 2 + 1 + 1 := by
        rw [norm_mul, Circle.norm_coe, Circle.norm_coe, Complex.norm_ofNat, mul_one]
        gcongr
        exact norm_symbol_le ξ
    _ = 4 := by norm_num

/-- **The symbol `𝓕 1_{[1, 2]}` satisfies Mihlin's condition of order `1`** with constant `4`. -/
theorem norm_iteratedFDeriv_symbol_le : ∀ k ≤ 1, ∀ ξ ≠ 0,
    ‖iteratedFDeriv ℝ k symbol ξ‖ ≤ (4 : ℝ≥0) / ‖ξ‖ ^ k := by
  intro k hk ξ hξ
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  interval_cases k
  · simpa using (norm_symbol_le ξ).trans (by norm_num)
  · rw [iteratedDeriv_one, pow_one, le_div_iff₀ (norm_pos_iff.2 hξ), mul_comm]
    exact abs_mul_norm_deriv_symbol_le ξ

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The multiplier with symbol `𝓕 1_{[1, 2]}` is convolution with `1_{[1, 2]}`. -/
theorem ae_fourierMultiplierCLM_eq_integral {m : Lp ℂ ∞ (volume : Measure ℝ)}
    (hm : m =ᵐ[volume] symbol) (f : Lp F 2 (volume : Measure ℝ)) :
    ∀ᵐ x, Lp.fourierMultiplierCLM F m f x =
      ∫ y, (Icc 1 2).indicator (1 : ℝ → ℂ) (x - y) • f y := by
  rw [symbol_def] at hm
  have h := Lp.coeFn_addConvolutionL_toL1_toLp integrable_indicator (Lp.memLp f)
  rw [Lp.toLp_coeFn, addConvolutionL_toL1_eq_fourierMultiplierCLM integrable_indicator hm] at h
  filter_upwards [h] with x hx
  rw [hx, convolution_lsmul_swap]

/-- Suppose that the multiplier with symbol `𝓕 1_{[1, 2]}` has the standard kernel `K`, that `K` is
within `ε` of `c` on `I × B(0, r)`, and that `1_{[1, 2]} (x - y) = a` there, for a set `I` of
positive measure off `closedBall 0 r`. Then `a` is within `ε` of `c`. -/
private theorem norm_sub_le_of_hasStandardKernel [Nontrivial F]
    {m : Lp ℂ ∞ (volume : Measure ℝ)} (hm : m =ᵐ[volume] symbol) {K : ℝ → ℝ → ℂ} {C : ℝ≥0} {δ : ℝ}
    (h : HasStandardKernel (Lp.fourierMultiplierCLM F m) K C δ) {I : Set ℝ} (hI : volume I ≠ 0)
    {r ε : ℝ} (hr : 0 < r) (hIr : ∀ x ∈ I, x ∉ closedBall (0 : ℝ) r) {a c : ℂ}
    (ha : ∀ x ∈ I, ∀ y ∈ ball (0 : ℝ) r, (Icc 1 2).indicator (1 : ℝ → ℂ) (x - y) = a)
    (hc : ∀ x ∈ I, ∀ y ∈ ball (0 : ℝ) r, ‖K x y - c‖ ≤ ε) : ‖a - c‖ ≤ ε := by
  obtain ⟨e, he⟩ := exists_ne (0 : F)
  set f := indicatorConstLp 2 (measurableSet_ball (x := (0 : ℝ)) (ε := r))
    (measure_ball_lt_top (μ := volume)).ne e
  have hf : ⇑f =ᵐ[volume] (ball (0 : ℝ) r).indicator fun _ ↦ e := indicatorConstLp_coeFn
  -- At some point of `I` both descriptions of the operator hold.
  obtain ⟨x, hx, h₁, h₂⟩ : ∃ x ∈ I, (x ∉ closedBall (0 : ℝ) r →
      Lp.fourierMultiplierCLM F m f x = (∫ y in ball 0 r, K x y) • e) ∧
      Lp.fourierMultiplierCLM F m f x =
        ∫ y, (Icc 1 2).indicator (1 : ℝ → ℂ) (x - y) • f y := by
    have hfr : ∃ᵐ x, x ∈ I := frequently_ae_mem_iff.2 hI
    exact (hfr.and_eventually ((h.ae_apply_indicatorConstLp_eq 0 r e).and
      (ae_fourierMultiplierCLM_eq_integral hm f))).exists
  have hvol : 0 < volume.real (ball (0 : ℝ) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
  have hint : IntegrableOn (K x) (ball 0 r) :=
    ((h.continuousOn_of_notMem (hIr x hx)).integrableOn_compact (isCompact_closedBall 0 r)).mono_set
      ball_subset_closedBall
  have hKa : ∫ y in ball 0 r, K x y = volume.real (ball (0 : ℝ) r) • a := by
    refine smul_left_injective ℂ he ?_
    simp only
    rw [← h₁ (hIr x hx), h₂, ← setIntegral_const, ← integral_smul_const,
      ← integral_indicator measurableSet_ball]
    refine integral_congr_ae ?_
    filter_upwards [hf] with y hy
    by_cases hyr : y ∈ ball (0 : ℝ) r
    · simp [hy, hyr, ha x hx y hyr]
    · simp [hy, hyr]
  -- The average of `K x` over the ball is `a`, and `closedBall c ε` is convex.
  have hmem := (convex_closedBall c ε).set_average_mem isClosed_closedBall
    (measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne
    (ae_restrict_of_forall_mem measurableSet_ball fun y hy ↦
      mem_closedBall_iff_norm.2 (hc x hx y hy)) hint
  rwa [setAverage_eq, hKa, inv_smul_smul₀ hvol.ne', mem_closedBall_iff_norm] at hmem

/-- **A Mihlin multiplier without a standard kernel.** The Fourier multiplier on `L²(ℝ, F)`, `F`
nonzero, with symbol `𝓕 1_{[1, 2]}` has no standard kernel, for any constant and any exponent,
although its symbol satisfies Mihlin's condition of order `1 = ⌊n / 2⌋ + 1`
(`norm_iteratedFDeriv_symbol_le`). -/
theorem not_hasStandardKernel_fourierMultiplierCLM [Nontrivial F]
    {m : Lp ℂ ∞ (volume : Measure ℝ)} (hm : m =ᵐ[volume] symbol) (K : ℝ → ℝ → ℂ) (C : ℝ≥0)
    (δ : ℝ) : ¬ HasStandardKernel (Lp.fourierMultiplierCLM F m) K C δ := by
  intro h
  have hK : ContinuousAt (Function.uncurry K) (2, 0) :=
    h.continuousOn_uncurry.continuousAt
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds two_ne_zero)
  obtain ⟨ρ, hρ, hKρ⟩ := Metric.continuousAt_iff.1 hK (1 / 3) (by norm_num)
  set r := min ρ 1 / 3 with hrdef
  have hr : 0 < r := by positivity
  have hr1 : 3 * r ≤ 1 := by linarith [min_le_right ρ 1, hrdef]
  have hrρ : 3 * r ≤ ρ := by linarith [min_le_left ρ 1, hrdef]
  have hc {x y : ℝ} (hx : |x - 2| < 2 * r) (hy : y ∈ ball (0 : ℝ) r) :
      ‖K x y - K 2 0‖ ≤ 1 / 3 := by
    rw [← dist_eq_norm]
    refine (@hKρ (x, y) ?_).le
    rw [Prod.dist_eq]
    exact max_lt (by rw [Real.dist_eq]; linarith) (hy.trans_le (by linarith))
  -- To the left of `2` the convolution kernel is `1`, and to the right of `2` it is `0`.
  have h₁ : ‖(1 : ℂ) - K 2 0‖ ≤ 1 / 3 := by
    refine norm_sub_le_of_hasStandardKernel hm h (I := Ioo (2 - 2 * r) (2 - r)) (by simp; linarith)
      hr (fun x hx hxr ↦ ?_) (fun x hx y hy ↦ ?_) fun x hx y hy ↦ hc ?_ hy
    · rw [mem_closedBall, Real.dist_eq, sub_zero] at hxr
      linarith [hx.1, le_abs_self x]
    · rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy
      have hxy : x - y ∈ Icc (1 : ℝ) 2 := ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      exact indicator_of_mem hxy _
    · rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2]
  have h₀ : ‖(0 : ℂ) - K 2 0‖ ≤ 1 / 3 := by
    refine norm_sub_le_of_hasStandardKernel hm h (I := Ioo (2 + r) (2 + 2 * r)) (by simp; linarith)
      hr (fun x hx hxr ↦ ?_) (fun x hx y hy ↦ ?_) fun x hx y hy ↦ hc ?_ hy
    · rw [mem_closedBall, Real.dist_eq, sub_zero] at hxr
      linarith [hx.1, le_abs_self x]
    · rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hy
      exact indicator_of_notMem (fun hxy ↦ by linarith [hx.1, hy.2, hxy.2]) _
    · rw [abs_lt]
      constructor <;> linarith [hx.1, hx.2]
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) (K 2 0) 0
  rw [norm_sub_rev (K 2 0) 0] at h₂
  norm_num at h₂ h₁ h₀
  linarith

end TauCeti.Examples.MihlinHormander
