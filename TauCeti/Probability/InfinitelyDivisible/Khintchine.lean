/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.InfinitesimalArray
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.Analysis.SpecialFunctions.Exp.ImaginaryTaylor
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Map
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.Probability.Distributions.CompoundPoisson.InfinitelyDivisible

/-!
# Khintchine's theorem for infinitesimal triangular arrays

A limit in distribution of the row sums of an infinitesimal array of row-independent real random
variables is infinitely divisible. Centre each summand at the expectation of its value clipped to
`[-1, 1]`. The product of the characteristic functions is asymptotically the characteristic
function of a translated compound Poisson law. The comparison is controlled by the differences
of two independent copies of each summand, which in turn are controlled near the origin by the
characteristic functions of the convergent row sums.

## Main results

* `TauCeti.isInfinitelyDivisible_of_tendstoInDistribution`: Khintchine's theorem.

## References

* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Proposition 7.11
  and Corollary 7.13, pp. 155–156.
* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Theorem 16.13, p. 372.
* V. V. Petrov, *Sums of Independent Random Variables*, Springer, 1975, Theorem IV.1, p. 72.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open TauCeti.Probability

namespace TauCeti

/-! ### Elementary comparisons -/

private theorem norm_prod_sub_exp_sum_sub_one_le {ι : Type*} (s : Finset ι) {z : ι → ℂ}
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) :
    ‖∏ i ∈ s, z i - Complex.exp (∑ i ∈ s, (z i - 1))‖ ≤ 2 * ∑ i ∈ s, ‖z i - 1‖ ^ 2 := by
  have hexp (i : ι) (hi : i ∈ s) : ‖Complex.exp (z i - 1)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.sub_re, Complex.one_re, sub_nonpos]
    exact (Complex.re_le_norm _).trans (hz i hi)
  rw [Complex.exp_sum]
  refine (norm_prod_sub_prod_le_sum_norm_sub s hz hexp).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rcases le_or_gt ‖z i - 1‖ 1 with h | h
  · have hquad := Complex.norm_exp_sub_one_sub_id_le h
    rw [norm_sub_rev, show Complex.exp (z i - 1) - z i =
      Complex.exp (z i - 1) - 1 - (z i - 1) by ring]
    linarith [sq_nonneg ‖z i - 1‖]
  · have : ‖z i - Complex.exp (z i - 1)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hz i hi, hexp i hi])
    nlinarith

/-- Clipping of a real number to the interval `[-1, 1]`. -/
private def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

private theorem continuous_clip : Continuous clip := by unfold clip; fun_prop

private theorem abs_clip_le (x : ℝ) : |clip x| ≤ 1 := by
  rw [clip, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clip_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : clip x = x := by
  rw [abs_le] at hx
  rw [clip, min_eq_right hx.2, max_eq_right hx.1]

private theorem abs_clip_sub_clip_le (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  calc |clip x - clip y| ≤ |min 1 x - min 1 y| := by
        unfold clip
        simpa using abs_max_sub_max_le_max (-1 : ℝ) (min 1 x) (-1) (min 1 y)
    _ ≤ |x - y| := by simpa using abs_min_sub_min_le_max (1 : ℝ) x 1 y

private theorem abs_clip_le_abs (x : ℝ) : |clip x| ≤ |x| := by
  have h0 : clip 0 = 0 := clip_of_abs_le (by norm_num)
  simpa [h0] using abs_clip_sub_clip_le x 0

/-- The expectation of a real random variable clipped to `[-1, 1]`. -/
private def center (μ : Measure ℝ) : ℝ := ∫ x, clip x ∂μ

/-- The bounded second moment of the difference of two independent samples of `μ`. -/
private def dispersion (μ : Measure ℝ) : ℝ :=
  ∫ y, ∫ x, min 1 ((x - y) ^ 2) ∂μ ∂μ

private theorem integrable_min_one_sq_sub {μ : Measure ℝ} [IsFiniteMeasure μ] (c : ℝ) :
    Integrable (fun x : ℝ ↦ min 1 ((x - c) ^ 2)) μ :=
  Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 <| .of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
    exact min_le_left _ _

private theorem integrable_clip {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable clip μ :=
  Integrable.of_bound continuous_clip.aestronglyMeasurable 1 <| .of_forall fun x ↦ by
    simpa [Real.norm_eq_abs] using abs_clip_le x

private theorem integrable_inner_dispersion {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    Integrable (fun y : ℝ ↦ ∫ x, min 1 ((x - y) ^ 2) ∂μ) μ := by
  have hp : Integrable (fun p : ℝ × ℝ ↦ min 1 ((p.1 - p.2) ^ 2)) (μ.prod μ) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 <| .of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
      exact min_le_left _ _
  exact hp.integral_prod_right

private theorem dispersion_nonneg (μ : Measure ℝ) : 0 ≤ dispersion μ :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _)

private theorem abs_center_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 ≤ ε) :
    |center μ| ≤ ε + μ.real {x | ε < |x|} := by
  have hs : MeasurableSet {x : ℝ | ε < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hi : Integrable (fun x : ℝ ↦ ε + {x : ℝ | ε < |x|}.indicator (fun _ ↦ (1 : ℝ)) x) μ :=
    (integrable_const ε).add ((integrable_const (1 : ℝ)).indicator hs)
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono integrable_clip.abs hi fun x ↦ ?_).trans_eq ?_
  · by_cases hx : ε < |x|
    · have : x ∈ {x : ℝ | ε < |x|} := hx
      rw [indicator_of_mem this]
      linarith [abs_clip_le x]
    · have : x ∉ {x : ℝ | ε < |x|} := hx
      rw [indicator_of_notMem this, add_zero]
      exact (abs_clip_le_abs x).trans (not_lt.1 hx)
  · rw [integral_add (integrable_const ε) ((integrable_const (1 : ℝ)).indicator hs),
      integral_indicator_const _ hs]
    simp

/-! ### Centring a law concentrated near the origin -/

private theorem inner_dispersion_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : μ.real {x | 1 / 4 < |x|} ≤ 1 / 2) {y : ℝ} (hy : 1 / 2 < |y|) :
    1 / 32 ≤ ∫ x, min 1 ((x - y) ^ 2) ∂μ := by
  have hs : MeasurableSet {x : ℝ | 1 / 4 < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  let A : Set ℝ := {x : ℝ | 1 / 4 < |x|}ᶜ
  have hA : MeasurableSet A := hs.compl
  have hmass : 1 / 2 ≤ μ.real A := by
    rw [show A = {x : ℝ | 1 / 4 < |x|}ᶜ from rfl, probReal_compl_eq_one_sub hs]
    linarith
  have hpt (x : ℝ) : A.indicator (fun _ ↦ (1 / 16 : ℝ)) x ≤ min 1 ((x - y) ^ 2) := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx]
      have hx' : |x| ≤ 1 / 4 := not_lt.1 hx
      have hdiff : 1 / 4 ≤ |x - y| := by
        have := abs_sub_abs_le_abs_sub y x
        rw [abs_sub_comm y x] at this
        linarith
      refine le_min (by norm_num) ?_
      rw [← sq_abs (x - y)]
      nlinarith
    · rw [indicator_of_notMem hx]
      exact le_min zero_le_one (sq_nonneg _)
  have := integral_mono ((integrable_const (1 / 16 : ℝ)).indicator hA)
    (integrable_min_one_sq_sub (μ := μ) y) hpt
  rw [integral_indicator_const _ hA, smul_eq_mul] at this
  linarith

/-- For a law concentrated near the origin, centring at the clipped mean gives a characteristic
function close to `1`, with an error controlled by the differences of independent samples. -/
private theorem norm_centered_charFun_sub_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : μ.real {x | 1 / 4 < |x|} ≤ 1 / 2) (hc : |center μ| ≤ 1 / 4) (t : ℝ) :
    ‖charFun (μ.map fun x ↦ x - center μ) t - 1‖ ≤
      ((t ^ 2 / 2 + 2 + |t|) * 36 + |t| * 64) * dispersion μ := by
  set c := center μ
  set B := t ^ 2 / 2 + 2 + |t|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsq (y : ℝ) : (clip y - c) ^ 2 ≤ 4 * ∫ x, min 1 ((x - y) ^ 2) ∂μ := by
    have hf : Integrable (fun x ↦ clip x - clip y) μ := integrable_clip.sub (integrable_const _)
    have hf2 : Integrable (fun x ↦ (clip x - clip y) ^ 2) μ :=
      Integrable.of_bound
          (Continuous.aestronglyMeasurable (by have := continuous_clip; fun_prop)) 4 <|
          .of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h : |clip x - clip y| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [abs_clip_le x, abs_clip_le y])
        rw [← sq_abs]
        nlinarith [abs_nonneg (clip x - clip y)]
    have hJ := (Even.convexOn_pow (n := 2) even_two).map_integral_le
      (continuousOn_pow 2) isClosed_univ (.of_forall fun _ ↦ mem_univ _) hf hf2
    have heq : ∫ x, clip x - clip y ∂μ = c - clip y := by
      rw [integral_sub integrable_clip (integrable_const _), integral_const]
      simp [c, center]
    rw [heq] at hJ
    have hmono : ∫ x, (clip x - clip y) ^ 2 ∂μ ≤
        ∫ x, 4 * min 1 ((x - y) ^ 2) ∂μ := by
      refine integral_mono hf2 ((integrable_min_one_sq_sub y).const_mul 4) fun x ↦ ?_
      have h1 : (clip x - clip y) ^ 2 ≤ (x - y) ^ 2 := by
        simpa only [sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (abs_clip_sub_clip_le x y) 2
      have h2 : (clip x - clip y) ^ 2 ≤ 4 := by
        have h : |clip x - clip y| ≤ 2 :=
          (abs_sub _ _).trans (by linarith [abs_clip_le x, abs_clip_le y])
        rw [← sq_abs]
        nlinarith [abs_nonneg (clip x - clip y)]
      rcases le_total 1 ((x - y) ^ 2) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; nlinarith [sq_nonneg (x - y)]
    rw [integral_const_mul] at hmono
    nlinarith [hJ.trans hmono]
  have hquad (y : ℝ) : min 1 ((y - c) ^ 2) ≤
      (clip y - c) ^ 2 + 32 * ∫ x, min 1 ((x - y) ^ 2) ∂μ := by
    have hn : 0 ≤ ∫ x, min 1 ((x - y) ^ 2) ∂μ :=
      integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _)
    by_cases hy : 1 / 2 < |y|
    · have := inner_dispersion_ge hp hy
      nlinarith [min_le_left (1 : ℝ) ((y - c) ^ 2), sq_nonneg (clip y - c)]
    · rw [clip_of_abs_le (x := y) (by linarith [not_lt.1 hy])]
      linarith [min_le_right (1 : ℝ) ((y - c) ^ 2)]
  have hlin (y : ℝ) : |clip (y - c) - clip y + c| ≤
      64 * ∫ x, min 1 ((x - y) ^ 2) ∂μ := by
    have : 0 ≤ ∫ x, min 1 ((x - y) ^ 2) ∂μ :=
      integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _)
    by_cases hy : 1 / 2 < |y|
    · have h1 := abs_clip_sub_clip_le (y - c) y
      rw [sub_sub_cancel_left, abs_neg] at h1
      have h2 : |clip (y - c) - clip y + c| ≤ 2 :=
        (abs_add_le _ _).trans (by linarith)
      linarith [inner_dispersion_ge hp hy]
    · have hy' : |y| ≤ 1 / 2 := not_lt.1 hy
      rw [clip_of_abs_le (x := y) (hy'.trans (by norm_num)),
        clip_of_abs_le (x := y - c) ((abs_sub _ _).trans (by linarith [hy']))]
      simp only [show y - c - y + c = 0 by ring, abs_zero]
      positivity
  let g : ℝ → ℂ := fun y ↦
    Complex.exp (t * (y - c) * Complex.I) - 1 - (t : ℂ) * (clip (y - c) : ℂ) * Complex.I
  have hg (y : ℝ) : ‖g y‖ ≤ B * min 1 ((y - c) ^ 2) := by
    dsimp [g]
    by_cases hy : |y - c| ≤ 1
    · have hy2 : (y - c) ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hy
      rw [clip_of_abs_le hy, min_eq_right hy2]
      have h := norm_exp_ofReal_mul_I_sub_one_sub_le (t * (y - c))
      push_cast at h ⊢
      refine h.trans ?_
      dsimp [B]
      nlinarith [sq_nonneg (y - c), abs_nonneg t, mul_nonneg (abs_nonneg t) (sq_nonneg (y - c))]
    · have hy2 : 1 ≤ (y - c) ^ 2 := by
        rw [← sq_abs]; exact one_le_pow₀ (le_of_lt (not_le.1 hy))
      rw [min_eq_left hy2, mul_one]
      have he : ‖Complex.exp ((t : ℂ) * ((y - c : ℝ) : ℂ) * Complex.I)‖ = 1 := by
        rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
      push_cast at he
      calc ‖Complex.exp (t * (y - c) * Complex.I) - 1 -
              (t : ℂ) * (clip (y - c) : ℂ) * Complex.I‖
          ≤ ‖Complex.exp (t * (y - c) * Complex.I) - 1‖ +
              ‖(t : ℂ) * (clip (y - c) : ℂ) * Complex.I‖ := norm_sub_le _ _
        _ ≤ 2 + |t| := by
          gcongr
          · exact (norm_sub_le _ _).trans (by rw [he]; norm_num)
          · simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
            exact mul_le_of_le_one_right (abs_nonneg _) (abs_clip_le _)
        _ ≤ B := by dsimp [B]; nlinarith [sq_nonneg t]
  have hcc := continuous_clip
  have hie : Integrable (fun y : ℝ ↦ Complex.exp (t * (y - c) * Complex.I)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 <| .of_forall fun y ↦ by
      have : (t : ℂ) * ((y : ℂ) - (c : ℂ)) = ((t * (y - c) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
  have hic : Integrable (fun y : ℝ ↦ clip (y - c)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 <| .of_forall fun y ↦ by
      simpa [Real.norm_eq_abs] using abs_clip_le (y - c)
  have hil : Integrable (fun y : ℝ ↦ clip (y - c) - clip y + c) μ :=
    (hic.sub integrable_clip).add (integrable_const _)
  have hig : Integrable g μ :=
    (hie.sub (integrable_const _)).sub ((hic.ofReal.const_mul _).mul_const _)
  have hchar : charFun (μ.map fun x ↦ x - c) t =
      ∫ y, Complex.exp (t * (y - c) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    push_cast
    rfl
  have hlinint : ∫ y, clip (y - c) - clip y + c ∂μ = ∫ y, clip (y - c) ∂μ := by
    have hsub : ∫ y, clip (y - c) - clip y ∂μ =
        (∫ y, clip (y - c) ∂μ) - ∫ y, clip y ∂μ := integral_sub hic integrable_clip
    rw [show (fun y : ℝ ↦ clip (y - c) - clip y + c) =
        fun y ↦ (clip (y - c) - clip y) + c from rfl,
      integral_add (f := fun y ↦ clip (y - c) - clip y) (g := fun _ ↦ c)
        (hic.sub integrable_clip) (integrable_const _), hsub, integral_const]
    simp [c, center]
  have hdecomp : charFun (μ.map fun x ↦ x - c) t - 1 =
      (∫ y, g y ∂μ) + (t : ℂ) * ((∫ y, clip (y - c) - clip y + c ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [hlinint, hchar]
    have h1 : ∫ y, (Complex.exp (t * (y - c) * Complex.I) - 1) ∂μ =
        (∫ y, Complex.exp (t * (y - c) * Complex.I) ∂μ) - 1 := by
      rw [integral_sub hie (integrable_const _), integral_const]
      simp
    dsimp [g]
    rw [integral_sub (f := fun y : ℝ ↦ Complex.exp (t * (y - c) * Complex.I) - 1)
      (g := fun y : ℝ ↦ (t : ℂ) * (clip (y - c) : ℂ) * Complex.I)
      (hie.sub (integrable_const _)) ((hic.ofReal.const_mul _).mul_const _), h1,
      integral_mul_const, integral_const_mul, integral_complex_ofReal]
    ring
  have hinner := integrable_inner_dispersion (μ := μ)
  have hQ : ∫ y, min 1 ((y - c) ^ 2) ∂μ ≤ 36 * dispersion μ := by
    have hpt (y : ℝ) : min 1 ((y - c) ^ 2) ≤
        36 * ∫ x, min 1 ((x - y) ^ 2) ∂μ := by
      linarith [hquad y, hsq y]
    have := integral_mono (integrable_min_one_sq_sub (μ := μ) c)
      (hinner.const_mul 36) hpt
    rwa [integral_const_mul] at this
  have hG : ‖∫ y, g y ∂μ‖ ≤ B * (36 * dispersion μ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono hig.norm ((integrable_min_one_sq_sub (μ := μ) c).const_mul B) hg).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hQ hB
  have hL : |∫ y, clip (y - c) - clip y + c ∂μ| ≤ 64 * dispersion μ := by
    refine abs_integral_le_integral_abs.trans ?_
    have := integral_mono hil.abs (hinner.const_mul 64) hlin
    rwa [integral_const_mul] at this
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  have hn : ‖(t : ℂ) * ((∫ y, clip (y - c) - clip y + c ∂μ : ℝ) : ℂ) * Complex.I‖ =
      |t| * |∫ y, clip (y - c) - clip y + c ∂μ| := by simp
  rw [hn]
  have := mul_le_mul_of_nonneg_left hL (abs_nonneg t)
  dsimp [B] at hG ⊢
  nlinarith

/-! ### Dispersion and characteristic functions near the origin -/

private theorem dispersion_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    dispersion μ ≤ (14 * r⁻¹ ^ 2) * ∫ u in (0 : ℝ)..1, (1 - ‖charFun μ (r * u)‖ ^ 2) := by
  let ρ : Measure ℝ := (μ.prod μ).map fun p ↦ p.1 - p.2
  have : IsProbabilityMeasure ρ := inferInstanceAs (IsProbabilityMeasure
    ((μ.prod μ).map fun p : ℝ × ℝ ↦ p.1 - p.2))
  have : Continuous Real.sinc := Real.continuous_sinc
  have hswap : ∫ w, (1 - Real.sinc (r * w)) ∂ρ =
      ∫ u in (0 : ℝ)..1, (1 - ‖charFun μ (r * u)‖ ^ 2) := by
    have hcos (w : ℝ) : 1 - Real.sinc (r * w) =
        ∫ u in (0 : ℝ)..1, (1 - Real.cos ((r * u) * w)) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const]
      have hc : (fun u : ℝ ↦ Real.cos (r * u * w)) = fun u ↦ Real.cos ((r * w) * u) := by
        funext u; ring_nf
      rw [hc, Real.integral_cos_mul_eq_mul_sinc]
      simp
    have hint : Integrable
        (Function.uncurry fun u w : ℝ ↦ 1 - Real.cos ((r * u) * w))
        ((volume.restrict (uIoc (0 : ℝ) 1)).prod ρ) := by
      have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) 1)) := by
        rw [uIoc_of_le zero_le_one]
        infer_instance
      refine Integrable.of_bound
          (Continuous.aestronglyMeasurable (by fun_prop)) 2 (.of_forall fun p ↦ ?_)
      change ‖1 - Real.cos ((r * p.1) * p.2)‖ ≤ 2
      rw [Real.norm_eq_abs]
      linarith [abs_sub (1 : ℝ) (Real.cos ((r * p.1) * p.2)),
        Real.abs_cos_le_one ((r * p.1) * p.2), abs_one (α := ℝ)]
    simp_rw [hcos]
    rw [← intervalIntegral_integral_swap hint]
    apply intervalIntegral.integral_congr
    intro u _
    exact (one_sub_norm_charFun_sq_eq_integral (μ := μ) (r * u)).symm
  have hdisp : dispersion μ = ∫ w, min 1 (w ^ 2) ∂ρ := by
    have hp : Integrable (fun p : ℝ × ℝ ↦ min 1 ((p.1 - p.2) ^ 2)) (μ.prod μ) :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 <| .of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
        exact min_le_left _ _
    rw [show ρ = (μ.prod μ).map (fun p : ℝ × ℝ ↦ p.1 - p.2) from rfl,
      integral_map (by fun_prop) (by fun_prop), integral_prod_symm _ hp]
    rfl
  have hscale (w : ℝ) : min 1 (w ^ 2) ≤ r⁻¹ ^ 2 * min 1 ((r * w) ^ 2) := by
    have hr2 : 0 < r ^ 2 := by positivity
    rcases le_total 1 ((r * w) ^ 2) with h | h
    · rw [min_eq_left h, mul_one, inv_pow, ← one_div, le_div_iff₀ hr2]
      have : r ^ 2 ≤ 1 := by nlinarith
      nlinarith [min_le_left (1 : ℝ) (w ^ 2), le_min zero_le_one (sq_nonneg w)]
    · rw [min_eq_right h, mul_pow, inv_pow]
      field_simp
      exact min_le_right _ _
  have hi1 : Integrable (fun w : ℝ ↦ min 1 (w ^ 2)) ρ := by
    simpa using integrable_min_one_sq_sub (μ := ρ) 0
  have hi2 : Integrable (fun w : ℝ ↦ 1 - Real.sinc (r * w)) ρ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 2 <| .of_forall fun w ↦ by
      rw [Real.norm_eq_abs]
      linarith [abs_sub (1 : ℝ) (Real.sinc (r * w)), Real.abs_sinc_le_one (r * w),
        show |(1 : ℝ)| = 1 by norm_num]
  have hpt (w : ℝ) : min 1 (w ^ 2) ≤ (14 * r⁻¹ ^ 2) * (1 - Real.sinc (r * w)) := by
    refine (hscale w).trans ?_
    have := mul_le_mul_of_nonneg_left (Real.min_one_sq_le_mul_one_sub_sinc (r * w))
      (sq_nonneg r⁻¹)
    linarith
  rw [hdisp, ← hswap, ← integral_const_mul]
  exact integral_mono hi1 (hi2.const_mul _) hpt

private theorem sum_one_sub_norm_charFun_sq_le {ι : Type*} (s : Finset ι)
    (ρ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)] (u : ℝ)
    (h : 1 / 2 ≤ ‖∏ i ∈ s, charFun (ρ i) u‖) :
    ∑ i ∈ s, (1 - ‖charFun (ρ i) u‖ ^ 2) ≤ 2 := by
  have hfactor (i : ι) : ‖charFun (ρ i) u‖ ^ 2 ≤
      Real.exp (-(1 - ‖charFun (ρ i) u‖ ^ 2)) := by
    linarith [Real.add_one_le_exp (-(1 - ‖charFun (ρ i) u‖ ^ 2))]
  have hprod : ‖∏ i ∈ s, charFun (ρ i) u‖ ^ 2 ≤
      Real.exp (-(∑ i ∈ s, (1 - ‖charFun (ρ i) u‖ ^ 2))) := by
    rw [norm_prod, ← Finset.prod_pow, ← Finset.sum_neg_distrib, Real.exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) fun i _ ↦ hfactor i
  set S := ∑ i ∈ s, (1 - ‖charFun (ρ i) u‖ ^ 2)
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ by
    nlinarith [norm_charFun_le_one (μ := ρ i) u, norm_nonneg (charFun (ρ i) u)]
  -- If `S > 2`, then `exp (-S) < 1 / 4`; use `exp (S / 2) ≥ 1 + S / 2`.
  by_contra hlt
  have hlt' : 2 < S := not_le.1 hlt
  have he : 4 < Real.exp S := by
    have h1 := Real.add_one_le_exp (S / 2)
    have h2 : Real.exp S = Real.exp (S / 2) * Real.exp (S / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [h2]
    nlinarith [hlt']
  have hlow : (1 / 4 : ℝ) ≤ ‖∏ i ∈ s, charFun (ρ i) u‖ ^ 2 := by nlinarith
  have : Real.exp (-S) < 1 / 4 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he
  linarith

/-! ### The companion infinitely divisible laws -/

private theorem exists_companion {ι : Type*} [Fintype ι] (ρ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)] :
    ∃ κ : ProbabilityMeasure ℝ, IsInfinitelyDivisible (κ : Measure ℝ) ∧
      ∀ t : ℝ, charFun (κ : Measure ℝ) t =
        ∏ i, (Complex.exp (t * center (ρ i) * Complex.I) *
          Complex.exp (charFun ((ρ i).map fun x ↦ x - center (ρ i)) t - 1)) := by
  let Λ : Measure ℝ := ∑ i, (ρ i).map fun x ↦ x - center (ρ i)
  let b : ℝ := ∑ i, center (ρ i)
  have hΛ : IsFiniteMeasure Λ := by dsimp [Λ]; infer_instance
  let C := compoundPoissonMeasure (Λ univ).toNNReal (cond Λ univ)
  have hC : IsInfinitelyDivisible C := isInfinitelyDivisible_compoundPoissonMeasure_cond Λ
  have hK : IsInfinitelyDivisible (C.map fun x ↦ (1 : ℝ) • x + b) := hC.map_smul_add 1 b
  refine ⟨⟨_, hK.isProbabilityMeasure⟩, hK, fun t ↦ ?_⟩
  change charFun (C.map fun x ↦ (1 : ℝ) • x + b) t = _
  simp only [one_smul]
  rw [charFun_map_add_const]
  dsimp [C]
  rw [charFun_compoundPoissonMeasure_cond]
  have hki (i : ι) : Integrable (fun x : ℝ ↦ Complex.exp (inner ℝ x t * Complex.I) - 1)
      ((ρ i).map fun x ↦ x - center (ρ i)) :=
    (integrable_exp_inner_mul_I t).sub (integrable_const _)
  rw [show (∫ x, Complex.exp (inner ℝ x t * Complex.I) - 1 ∂Λ) =
      ∑ i, ∫ x, Complex.exp (inner ℝ x t * Complex.I) - 1
        ∂((ρ i).map fun x ↦ x - center (ρ i)) from integral_finsetSum_measure fun i _ ↦ hki i]
  have hone (i : ι) :
      ∫ x, Complex.exp (inner ℝ x t * Complex.I) - 1
        ∂((ρ i).map fun x ↦ x - center (ρ i)) =
      charFun ((ρ i).map fun x ↦ x - center (ρ i)) t - 1 := by
    rw [integral_sub (integrable_exp_inner_mul_I t) (integrable_const _), integral_const,
      charFun_apply]
    simp
  simp_rw [hone]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
  have hshift : ((inner ℝ b t : ℝ) : ℂ) * Complex.I =
      ∑ i, (t : ℂ) * (center (ρ i) : ℂ) * Complex.I := by
    have hinner : inner ℝ b t = t * b := (RCLike.inner_apply b t).trans (by rw [conj_trivial])
    rw [hinner]
    simp only [b, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  exact (mul_comm _ _).trans (congrArg₂ (· * ·) (congrArg Complex.exp hshift) rfl)

/-- Centering a law changes the distance of its characteristic function from `1` by at most
`|t|` times the size of the centre. -/
private theorem norm_centered_charFun_sub_one_le_add {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (t : ℝ) :
    ‖charFun (μ.map fun x ↦ x - center μ) t - 1‖ ≤ ‖1 - charFun μ t‖ + |t| * |center μ| := by
  rw [show (fun x : ℝ ↦ x - center μ) = fun x ↦ id x - center μ from rfl,
    AEMeasurable.charFun_map_sub_const (P := μ) aemeasurable_id]
  simp only [Measure.map_id]
  set E := Complex.exp (-(inner ℝ (center μ) t * Complex.I))
  have hE : ‖E‖ = 1 := by
    dsimp [E]
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hE1 : ‖E - 1‖ ≤ |t| * |center μ| := by
    have hEI : E = Complex.exp (Complex.I * ((-(inner ℝ (center μ) t) : ℝ) : ℂ)) := by
      dsimp only [E]
      congr 1
      rw [Complex.ofReal_neg]
      ring
    have hin : inner ℝ (center μ) t = t * center μ :=
      (RCLike.inner_apply (center μ) t).trans (by rw [conj_trivial])
    rw [hEI]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
    rw [norm_neg, hin, Real.norm_eq_abs, abs_mul]
  calc ‖E * charFun μ t - 1‖
      = ‖E * (charFun μ t - 1) + (E - 1)‖ := by ring_nf
    _ ≤ ‖E * (charFun μ t - 1)‖ + ‖E - 1‖ := norm_add_le _ _
    _ = ‖1 - charFun μ t‖ + ‖E - 1‖ := by rw [norm_mul, hE, one_mul, norm_sub_rev]
    _ ≤ ‖1 - charFun μ t‖ + |t| * |center μ| := add_le_add le_rfl hE1

/-- The product of the characteristic functions of a row differs from the characteristic
function of its companion law by at most twice the sum of the squared distances from `1` of the
centred characteristic functions. -/
private theorem norm_prod_charFun_sub_companion_le {ι : Type*} [Fintype ι] (ρ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)] (t : ℝ) :
    ‖(∏ i, charFun (ρ i) t) - ∏ i, (Complex.exp (t * center (ρ i) * Complex.I) *
        Complex.exp (charFun ((ρ i).map fun x ↦ x - center (ρ i)) t - 1))‖ ≤
      2 * ∑ i, ‖charFun ((ρ i).map fun x ↦ x - center (ρ i)) t - 1‖ ^ 2 := by
  have he (i : ι) : ‖Complex.exp (t * center (ρ i) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hz (i : ι) : charFun (ρ i) t = Complex.exp (t * center (ρ i) * Complex.I) *
      charFun ((ρ i).map fun x ↦ x - center (ρ i)) t := by
    have hmap : ((ρ i).map fun x ↦ x - center (ρ i)).map (· + center (ρ i)) = ρ i := by
      have hid : (fun x : ℝ ↦ x + center (ρ i)) ∘ (fun x ↦ x - center (ρ i)) = id :=
        funext fun x ↦ sub_add_cancel x _
      rw [Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id]
    conv_lhs => rw [← hmap]
    rw [charFun_map_add_const, mul_comm]
    simp [mul_comm]
  rw [Finset.prod_congr rfl fun i _ ↦ hz i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← mul_sub, norm_mul, norm_prod]
  simp only [he, Finset.prod_const_one, one_mul]
  rw [← Complex.exp_sum]
  exact norm_prod_sub_exp_sum_sub_one_le _ fun i _ ↦ norm_charFun_le_one t

/-! ### Khintchine's theorem -/

/-- **Khintchine's theorem.** Let `X n j`, for `j < m n`, be an infinitesimal triangular array
of almost everywhere measurable real random variables on the probability spaces `(Ω n, μ n)`,
and let the variables in each row be independent. If the row sums converge in distribution to a
random variable `Z` on `(Ω', μ')`, then the law of `Z` is infinitely divisible. -/
theorem isInfinitelyDivisible_of_tendstoInDistribution
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Fin (m n) → Ω n → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ}
    (hX : ∀ n j, AEMeasurable (X n j) (μ n))
    (hindep : ∀ n, iIndepFun (X n) (μ n))
    (hinf : IsInfinitesimalArray μ X)
    (h : TendstoInDistribution (fun n ω ↦ ∑ j, X n j ω) atTop Z μ μ') :
    IsInfinitelyDivisible (μ'.map Z) := by
  let ρ : ∀ n, Fin (m n) → Measure ℝ := fun n j ↦ (μ n).map (X n j)
  have : ∀ n j, IsProbabilityMeasure (ρ n j) := fun n j ↦ inferInstance
  have hprod (n : ℕ) (t : ℝ) :
      charFun ((μ n).map fun ω ↦ ∑ j, X n j ω) t = ∏ j, charFun (ρ n j) t := by
    rw [(hindep n).charFun_map_fun_sum_eq_prod (hX n), Finset.prod_apply]
  let ν : ProbabilityMeasure ℝ := (μ'.map Z).toProbabilityMeasure
  have hν : (ν : Measure ℝ) = μ'.map Z := Measure.coe_toProbabilityMeasure _
  -- Choose a frequency interval on which the limiting characteristic function stays near `1`.
  obtain ⟨δ, hδ, hδν⟩ := (Metric.continuousAt_iff (f := charFun (ν : Measure ℝ)) (a := 0)).1
    (continuous_charFun_of_opensMeasurableSpace (μ := (ν : Measure ℝ))).continuousAt
    (1 / 4 : ℝ) (by norm_num)
  let r : ℝ := min (δ / 2) 1
  have hr : 0 < r := lt_min (by positivity) zero_lt_one
  have hr1 : r ≤ 1 := min_le_right _ _
  have huniform : TendstoUniformlyOn
      (fun n t ↦ charFun ((μ n).map fun ω ↦ ∑ j, X n j ω) t)
      (charFun (ν : Measure ℝ)) atTop (Icc 0 r) := by
    have hu := (tendstoLocallyUniformly_charFun h.tendsto).tendstoLocallyUniformlyOn
      (s := Icc (0 : ℝ) r)
    have := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      isCompact_Icc).1 hu
    simpa only [Measure.coe_toProbabilityMeasure, ν] using this
  have hdisp : ∀ᶠ n in atTop, ∑ j, dispersion (ρ n j) ≤ 28 * r⁻¹ ^ 2 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 huniform (1 / 4) (by norm_num)] with n hn
    have hpt (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
        ∑ j, (1 - ‖charFun (ρ n j) (r * u)‖ ^ 2) ≤ 2 := by
      apply sum_one_sub_norm_charFun_sq_le
      rw [← hprod]
      have hru : r * u ∈ Icc (0 : ℝ) r :=
        ⟨mul_nonneg hr.le hu.1, mul_le_of_le_one_right hr.le hu.2⟩
      have hd : dist (r * u) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hru.1]
        have : r ≤ δ / 2 := min_le_left _ _
        linarith [hru.2]
      have h1 := hδν hd
      have h2 := hn (r * u) hru
      set v := charFun ((μ n).map fun ω ↦ ∑ j, X n j ω) (r * u)
      have h3 := dist_triangle (1 : ℂ) (charFun (ν : Measure ℝ) (r * u)) v
      have hz : charFun (ν : Measure ℝ) 0 = 1 := by simp
      rw [hz, dist_comm] at h1
      rw [dist_eq_norm] at h3
      have h4 := norm_sub_norm_le (1 : ℂ) v
      rw [norm_one] at h4
      linarith
    have hci (j : Fin (m n)) :
        Continuous fun u : ℝ ↦ 1 - ‖charFun (ρ n j) (r * u)‖ ^ 2 := by
      have := continuous_charFun_of_opensMeasurableSpace (μ := ρ n j)
      fun_prop
    calc ∑ j, dispersion (ρ n j)
        ≤ ∑ j, (14 * r⁻¹ ^ 2) *
            ∫ u in (0 : ℝ)..1, (1 - ‖charFun (ρ n j) (r * u)‖ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ dispersion_le hr hr1
      _ = (14 * r⁻¹ ^ 2) *
            ∫ u in (0 : ℝ)..1, ∑ j, (1 - ‖charFun (ρ n j) (r * u)‖ ^ 2) := by
          rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum
            fun j _ ↦ (hci j).intervalIntegrable _ _]
      _ ≤ (14 * r⁻¹ ^ 2) * ∫ _ in (0 : ℝ)..1, (2 : ℝ) := by
          gcongr
          exact intervalIntegral.integral_mono_on zero_le_one
            ((continuous_finsetSum _ fun j _ ↦ hci j).intervalIntegrable _ _)
            intervalIntegrable_const hpt
      _ = 28 * r⁻¹ ^ 2 := by simp; ring
  -- Infinitesimality gives uniform control of the tails and of the centres in each row.
  have htail (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
      ∀ᶠ n in atTop, ∀ j, (ρ n j).real {x | ε < |x|} ≤ η := by
    have ht := (isInfinitesimalArray_iff.1 hinf) ε hε
    have hev := ht.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hη))
    filter_upwards [hev] with n hn j
    have hle : (ρ n j) {x | ε < |x|} ≤ ⨆ k, μ n {ω | ε < ‖X n k ω‖} := by
      dsimp [ρ]
      rw [Measure.map_apply_of_aemeasurable (hX n j)
        (measurableSet_lt measurable_const continuous_abs.measurable)]
      simpa only [Set.preimage_ofPred_eq, Real.norm_eq_abs] using
        le_iSup (fun k ↦ μ n {ω | ε < ‖X n k ω‖}) j
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans hn.le)
    rw [ENNReal.toReal_ofReal hη.le] at this
    exact this
  choose κ hκ hκchar using fun n ↦ exists_companion (ρ n)
  suffices hlim : Tendsto κ atTop (𝓝 ν) from
    hν ▸ isInfinitelyDivisible_of_tendsto hlim hκ
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  let z : ∀ n, Fin (m n) → ℂ := fun n j ↦
    charFun ((ρ n j).map fun x ↦ x - center (ρ n j)) t
  let B : ℝ := (t ^ 2 / 2 + 2 + |t|) * 36 + |t| * 64
  have : 0 ≤ B := by dsimp [B]; positivity
  have herr (n : ℕ) :
      ‖(∏ j, charFun (ρ n j) t) - charFun (κ n : Measure ℝ) t‖ ≤
        2 * ∑ j, ‖z n j - 1‖ ^ 2 := by
    rw [hκchar n t]
    exact norm_prod_charFun_sub_companion_le (ρ n) t
  have hzero : Tendsto (fun n ↦ (∏ j, charFun (ρ n j) t) -
      charFun (κ n : Measure ℝ) t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    rw [← eventually_atTop]
    let D : ℝ := 28 * r⁻¹ ^ 2
    have : 0 ≤ D := by dsimp [D]; positivity
    let η' : ℝ := η / (2 * (B * D + 1) + 1)
    have hη' : 0 < η' := by dsimp [η']; positivity
    let ε : ℝ := min (1 / 8) (η' / (4 * (|t| + 1)))
    have hε : 0 < ε := lt_min (by norm_num) (by positivity)
    have hchar := (isInfinitesimalArray_iff_charFun hX).1 hinf t
    have hche := hchar.eventually (Iio_mem_nhds (show (0 : ℝ) < η' / 2 by positivity))
    filter_upwards [hdisp, htail (1 / 4) (by norm_num) (min ε (1 / 2))
      (lt_min hε (by norm_num)), htail ε hε ε hε, hche] with n hn ht1 ht2 htc
    have hsmall (j : Fin (m n)) : ‖z n j - 1‖ ≤ η' := by
      have hcen : |center (ρ n j)| ≤ ε + ε :=
        (abs_center_le hε.le).trans (by linarith [ht2 j])
      have h1 : ‖1 - charFun (ρ n j) t‖ ≤ η' / 2 := by
        refine le_trans ?_ htc.le
        exact le_ciSup (f := fun k ↦ ‖1 - charFun ((μ n).map (X n k)) t‖)
          (Set.finite_range _).bddAbove j
      calc ‖z n j - 1‖
          ≤ ‖1 - charFun (ρ n j) t‖ + |t| * |center (ρ n j)| :=
            norm_centered_charFun_sub_one_le_add t
        _ ≤ η' / 2 + |t| * (ε + ε) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left hcen (abs_nonneg t))
        _ ≤ η' := by
          have hε' : ε ≤ η' / (4 * (|t| + 1)) := min_le_right _ _
          have : ε * (4 * (|t| + 1)) ≤ η' := (le_div_iff₀ (by positivity)).1 hε'
          nlinarith [hε]
    have hbound (j : Fin (m n)) : ‖z n j - 1‖ ≤ B * dispersion (ρ n j) := by
      apply norm_centered_charFun_sub_one_le
      · exact (ht1 j).trans (min_le_right _ _)
      · refine (abs_center_le hε.le).trans ?_
        have : ε ≤ 1 / 8 := min_le_left _ _
        linarith [ht2 j]
    have hsum : ∑ j, ‖z n j - 1‖ ^ 2 ≤ η' * (B * D) := by
      calc ∑ j, ‖z n j - 1‖ ^ 2
          ≤ ∑ j, η' * (B * dispersion (ρ n j)) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [sq]
            exact mul_le_mul (hsmall j) (hbound j) (norm_nonneg _) hη'.le
        _ = η' * (B * ∑ j, dispersion (ρ n j)) := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ η' * (B * D) := by gcongr
    rw [dist_zero_right]
    calc ‖(∏ j, charFun (ρ n j) t) - charFun (κ n : Measure ℝ) t‖
        ≤ 2 * ∑ j, ‖z n j - 1‖ ^ 2 := herr n
      _ ≤ 2 * (η' * (B * D)) := by gcongr
      _ < η := by
        have hden : 0 < 2 * (B * D + 1) + 1 := by positivity
        dsimp [η']
        rw [show 2 * (η / (2 * (B * D + 1) + 1) * (B * D)) =
          (η * (2 * (B * D))) / (2 * (B * D + 1) + 1) by ring]
        rw [div_lt_iff₀ hden]
        nlinarith
  have hlim := (h.tendsto_charFun t).sub hzero
  rw [sub_zero] at hlim
  rw [hν]
  refine hlim.congr fun n ↦ ?_
  rw [← hprod n t]
  exact sub_sub_cancel _ _

end TauCeti
