/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.InfinitesimalArray
public import TauCeti.Probability.Distributions.CompoundPoisson.Intensity
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.PowSubExp
import TauCeti.Data.Real.Truncation
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Map
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.InfinitelyDivisible.Poisson

/-!
# Khintchine's theorem for infinitesimal triangular arrays

A limit in distribution of the row sums of an infinitesimal array of row-independent real random
variables is infinitely divisible. Centre each summand at the expectation of its value clipped to
`[-1, 1]`. The product of the characteristic functions is asymptotically the characteristic
function of a translated compound Poisson law. The comparison is controlled by the differences
of two independent copies of each summand, which in turn are controlled near the origin by the
characteristic functions of the convergent row sums.

## Main results

* `TauCeti.companionCompoundPoisson`: the companion compound Poisson law of a finite family of laws.
* `TauCeti.tendsto_prod_charFun_sub_charFun_companionCompoundPoisson`: asymptotic equivalence of
  an infinitesimal array with its companion laws (Kallenberg, Proposition 7.11).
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

/-- Clipping of a real number to the interval `[-1, 1]`. -/
private def clip (x : ℝ) : ℝ := max (-1) (min x 1)

private theorem continuous_clip : Continuous clip := by unfold clip; fun_prop

private theorem abs_clip_le (x : ℝ) : |clip x| ≤ 1 := by
  rw [clip, abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private theorem clip_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : clip x = x := by
  rw [abs_le] at hx
  rw [clip, min_eq_left hx.2, max_eq_right hx.1]

private theorem abs_clip_sub_clip_le (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  calc |clip x - clip y| ≤ |min x 1 - min y 1| := by
        unfold clip
        simpa using abs_max_sub_max_le_max (-1 : ℝ) (min x 1) (-1) (min y 1)
    _ ≤ |x - y| := by simpa using abs_min_sub_min_le_max x (1 : ℝ) y 1

private theorem abs_clip_le_abs (x : ℝ) : |clip x| ≤ |x| := by
  have h0 : clip 0 = 0 := clip_of_abs_le (by norm_num)
  simpa [h0] using abs_clip_sub_clip_le x 0

/-- The expectation of a real random variable clipped to `[-1, 1]`, that is,
`∫ x, max (-1) (min x 1) ∂μ`. -/
def clippedMean (μ : Measure ℝ) : ℝ := ∫ x, max (-1) (min x 1) ∂μ

/-- Unfolding `clippedMean`. -/
theorem clippedMean_def (μ : Measure ℝ) :
    clippedMean μ = ∫ x, max (-1) (min x 1) ∂μ := (rfl)

/-- The bounded second moment of the difference of two independent samples of `μ`. -/
private def dispersion (μ : Measure ℝ) : ℝ :=
  ∫ y, ∫ x, min 1 ((x - y) ^ 2) ∂μ ∂μ

private theorem integrable_clip {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable clip μ :=
  Integrable.of_bound continuous_clip.aestronglyMeasurable 1 <| .of_forall fun x ↦ by
    simpa [Real.norm_eq_abs] using abs_clip_le x

private theorem integral_clip_eq (μ : Measure ℝ) : ∫ x, clip x ∂μ = clippedMean μ := by
  rw [clippedMean_def]
  simp only [clip]

private theorem integrable_inner_dispersion {μ : Measure ℝ} [IsProbabilityMeasure μ] :
    Integrable (fun y : ℝ ↦ ∫ x, min 1 ((x - y) ^ 2) ∂μ) μ :=
  integrable_prod_min_one_sq_sub.integral_prod_right

private theorem dispersion_nonneg (μ : Measure ℝ) : 0 ≤ dispersion μ :=
  integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _)

private theorem abs_center_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 ≤ ε) :
    |clippedMean μ| ≤ ε + μ.real {x | ε < |x|} := by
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
    dsimp only [A]
    rw [probReal_compl_eq_one_sub hs]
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

private theorem sq_clip_sub_clip_le_four (x y : ℝ) : (clip x - clip y) ^ 2 ≤ 4 := by
  have h : |clip x - clip y| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [abs_clip_le x, abs_clip_le y])
  rw [← sq_abs]
  nlinarith [abs_nonneg (clip x - clip y)]

private theorem sq_clip_sub_center_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (y : ℝ) :
    (clip y - clippedMean μ) ^ 2 ≤ 4 * ∫ x, min 1 ((x - y) ^ 2) ∂μ := by
  set c := clippedMean μ
  have hf : Integrable (fun x ↦ clip x - clip y) μ := integrable_clip.sub (integrable_const _)
  have hf2 : Integrable (fun x ↦ (clip x - clip y) ^ 2) μ :=
    Integrable.of_bound
        (Continuous.aestronglyMeasurable (by have := continuous_clip; fun_prop)) 4 <|
        .of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_clip_sub_clip_le_four x y
  have hJ := (Even.convexOn_pow (n := 2) even_two).map_integral_le
    (continuousOn_pow 2) isClosed_univ (.of_forall fun _ ↦ mem_univ _) hf hf2
  have heq : ∫ x, clip x - clip y ∂μ = c - clip y := by
    rw [integral_sub integrable_clip (integrable_const _), integral_const]
    simp only [probReal_univ, one_smul, integral_clip_eq, c]
  rw [heq] at hJ
  have hmono : ∫ x, (clip x - clip y) ^ 2 ∂μ ≤
      ∫ x, 4 * min 1 ((x - y) ^ 2) ∂μ := by
    refine integral_mono hf2 ((integrable_min_one_sq_sub y).const_mul 4) fun x ↦ ?_
    have h1 : (clip x - clip y) ^ 2 ≤ (x - y) ^ 2 := by
      simpa only [sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_clip_sub_clip_le x y) 2
    have h2 : (clip x - clip y) ^ 2 ≤ 4 := sq_clip_sub_clip_le_four x y
    rcases le_total 1 ((x - y) ^ 2) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; nlinarith [sq_nonneg (x - y)]
  rw [integral_const_mul] at hmono
  nlinarith [hJ.trans hmono]

private theorem min_one_sq_sub_center_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : μ.real {x | 1 / 4 < |x|} ≤ 1 / 2) (y : ℝ) :
    min 1 ((y - clippedMean μ) ^ 2) ≤
      (clip y - clippedMean μ) ^ 2 + 32 * ∫ x, min 1 ((x - y) ^ 2) ∂μ := by
  set c := clippedMean μ
  have hn : 0 ≤ ∫ x, min 1 ((x - y) ^ 2) ∂μ :=
    integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _)
  by_cases hy : 1 / 2 < |y|
  · have := inner_dispersion_ge hp hy
    nlinarith [min_le_left (1 : ℝ) ((y - c) ^ 2), sq_nonneg (clip y - c)]
  · rw [clip_of_abs_le (x := y) (by linarith [not_lt.1 hy])]
    linarith [min_le_right (1 : ℝ) ((y - c) ^ 2)]

private theorem abs_clip_sub_center_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : μ.real {x | 1 / 4 < |x|} ≤ 1 / 2) (hc : |clippedMean μ| ≤ 1 / 4) (y : ℝ) :
    |clip (y - clippedMean μ) - clip y + clippedMean μ| ≤
      64 * ∫ x, min 1 ((x - y) ^ 2) ∂μ := by
  set c := clippedMean μ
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

private theorem norm_exp_sub_one_sub_clip_le (t x : ℝ) :
    ‖Complex.exp (t * x * Complex.I) - 1 - (t : ℂ) * (clip x : ℂ) * Complex.I‖ ≤
      (t ^ 2 / 2 + 2 + |t|) * min 1 (x ^ 2) := by
  have heq : Complex.exp (t * x * Complex.I) - 1 - (t : ℂ) * (clip x : ℂ) * Complex.I =
      levyIntegrand t x -
        (t : ℂ) * ((max (-1) (min x 1) - Real.truncate 1 x : ℝ) : ℂ) * Complex.I := by
    rw [levyIntegrand_def, clip]
    push_cast
    ring
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  have h2 : ‖(t : ℂ) * ((max (-1) (min x 1) - Real.truncate 1 x : ℝ) : ℂ) * Complex.I‖ ≤
      |t| * min 1 (x ^ 2) := by
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Real.abs_max_neg_min_sub_truncate_one_le x) (abs_nonneg t)
  have h1 := norm_levyIntegrand_le t x
  linarith

private theorem charFun_map_sub_center_sub_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (t : ℝ) :
    charFun (μ.map fun x ↦ x - clippedMean μ) t - 1 =
      (∫ y, (Complex.exp (t * (y - clippedMean μ) * Complex.I) - 1 -
        (t : ℂ) * (clip (y - clippedMean μ) : ℂ) * Complex.I) ∂μ) +
      (t : ℂ) * ((∫ y, clip (y - clippedMean μ) - clip y + clippedMean μ ∂μ : ℝ) : ℂ) *
        Complex.I := by
  set c := clippedMean μ
  let g : ℝ → ℂ := fun y ↦
    Complex.exp (t * (y - c) * Complex.I) - 1 - (t : ℂ) * (clip (y - c) : ℂ) * Complex.I
  have hcc := continuous_clip
  have hie : Integrable (fun y : ℝ ↦ Complex.exp (t * (y - c) * Complex.I)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 <| .of_forall fun y ↦ by
      have : (t : ℂ) * ((y : ℂ) - (c : ℂ)) = ((t * (y - c) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
  have hic : Integrable (fun y : ℝ ↦ clip (y - c)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 <| .of_forall fun y ↦ by
      simpa [Real.norm_eq_abs] using abs_clip_le (y - c)
  have hchar : charFun (μ.map fun x ↦ x - c) t =
      ∫ y, Complex.exp (t * (y - c) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    congr 1
    funext y
    rw [Complex.ofReal_sub]
  have hlinint : ∫ y, clip (y - c) - clip y + c ∂μ = ∫ y, clip (y - c) ∂μ := by
    have hsub : ∫ y, clip (y - c) - clip y ∂μ =
        (∫ y, clip (y - c) ∂μ) - ∫ y, clip y ∂μ := integral_sub hic integrable_clip
    rw [integral_add (f := fun y ↦ clip (y - c) - clip y) (g := fun _ ↦ c)
        (hic.sub integrable_clip) (integrable_const _), hsub, integral_const]
    simp only [probReal_univ, one_smul, integral_clip_eq, c]
    ring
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
  exact hdecomp

/-- For a law concentrated near the origin, centring at the clipped mean gives a characteristic
function close to `1`, with an error controlled by the differences of independent samples. -/
private theorem norm_centered_charFun_sub_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : μ.real {x | 1 / 4 < |x|} ≤ 1 / 2) (hc : |clippedMean μ| ≤ 1 / 4) (t : ℝ) :
    ‖charFun (μ.map fun x ↦ x - clippedMean μ) t - 1‖ ≤
      ((t ^ 2 / 2 + 2 + |t|) * 36 + |t| * 64) * dispersion μ := by
  set c := clippedMean μ
  set B := t ^ 2 / 2 + 2 + |t|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hsq := sq_clip_sub_center_le (μ := μ)
  have hquad := min_one_sq_sub_center_le (μ := μ) hp
  have hlin := abs_clip_sub_center_le (μ := μ) hp hc
  let g : ℝ → ℂ := fun y ↦
    Complex.exp (t * (y - c) * Complex.I) - 1 - (t : ℂ) * (clip (y - c) : ℂ) * Complex.I
  have hg (y : ℝ) : ‖g y‖ ≤ B * min 1 ((y - c) ^ 2) := by
    simpa only [g, B, Complex.ofReal_sub] using norm_exp_sub_one_sub_clip_le t (y - c)
  have hcc := continuous_clip
  have hic : Integrable (fun y : ℝ ↦ clip (y - c)) μ :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 <| .of_forall fun y ↦ by
      simpa [Real.norm_eq_abs] using abs_clip_le (y - c)
  have hil : Integrable (fun y : ℝ ↦ clip (y - c) - clip y + c) μ :=
    (hic.sub integrable_clip).add (integrable_const _)
  have hig : Integrable g μ := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by dsimp [g]; fun_prop)) B ?_
    filter_upwards with y
    refine (hg y).trans ?_
    exact mul_le_of_le_one_right hB (min_le_left _ _)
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
  rw [charFun_map_sub_center_sub_one (μ := μ) t]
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
  rw [dispersion, integral_integral_min_one_sq_sub_eq]
  exact integral_min_one_sq_map_sub_prod_le hr hr1

/-! ### The companion infinitely divisible laws -/

/-- The **companion compound Poisson law** of a finite family of laws `ρ i` on `ℝ`. Centre each
`ρ i` at `clippedMean (ρ i)`, take the compound Poisson law whose jump measure is the sum of these
centred laws, and translate it by the sum of the centres. -/
def companionCompoundPoisson {ι : Type*} [Fintype ι] (ρ : ι → Measure ℝ) : Measure ℝ :=
  let Λ : Measure ℝ := ∑ i, (ρ i).map fun x ↦ x - clippedMean (ρ i)
  (compoundPoissonMeasure (Λ univ).toNNReal (cond Λ univ)).map fun x ↦ x + ∑ i, clippedMean (ρ i)

/-- Unfolding the companion compound Poisson law. -/
theorem companionCompoundPoisson_def {ι : Type*} [Fintype ι] (ρ : ι → Measure ℝ) :
    companionCompoundPoisson ρ =
      let Λ : Measure ℝ := ∑ i, (ρ i).map fun x ↦ x - clippedMean (ρ i)
      (compoundPoissonMeasure (Λ univ).toNNReal (cond Λ univ)).map
        fun x ↦ x + ∑ i, clippedMean (ρ i) := (rfl)

/-- The companion compound Poisson law of a finite family of probability measures is infinitely
divisible. -/
theorem isInfinitelyDivisible_companionCompoundPoisson {ι : Type*} [Fintype ι]
    (ρ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)] :
    IsInfinitelyDivisible (companionCompoundPoisson ρ) := by
  let Λ : Measure ℝ := ∑ i, (ρ i).map fun x ↦ x - clippedMean (ρ i)
  have hΛ : IsFiniteMeasure Λ := by dsimp [Λ]; infer_instance
  have hC := (hasLevyTriplet_compoundPoissonMeasure Λ).isInfinitelyDivisible
  have hK := hC.map_smul_add 1 (∑ i, clippedMean (ρ i))
  rw [companionCompoundPoisson_def]
  simp only [one_smul] at hK
  exact hK

/-- The characteristic function of the companion compound Poisson law. -/
theorem charFun_companionCompoundPoisson {ι : Type*} [Fintype ι] (ρ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)] (t : ℝ) :
    charFun (companionCompoundPoisson ρ) t =
      ∏ i, (Complex.exp (t * clippedMean (ρ i) * Complex.I) *
        Complex.exp (charFun ((ρ i).map fun x ↦ x - clippedMean (ρ i)) t - 1)) := by
  let Λ : Measure ℝ := ∑ i, (ρ i).map fun x ↦ x - clippedMean (ρ i)
  let b : ℝ := ∑ i, clippedMean (ρ i)
  have hΛ : IsFiniteMeasure Λ := by dsimp [Λ]; infer_instance
  rw [companionCompoundPoisson_def]
  dsimp only
  rw [charFun_map_add_const, charFun_compoundPoissonMeasure_cond]
  have hki (i : ι) : Integrable (fun x : ℝ ↦ Complex.exp (inner ℝ x t * Complex.I) - 1)
      ((ρ i).map fun x ↦ x - clippedMean (ρ i)) :=
    (integrable_exp_inner_mul_I t).sub (integrable_const _)
  rw [show (∫ x, Complex.exp (inner ℝ x t * Complex.I) - 1 ∂Λ) =
      ∑ i, ∫ x, Complex.exp (inner ℝ x t * Complex.I) - 1
        ∂((ρ i).map fun x ↦ x - clippedMean (ρ i)) from integral_finsetSum_measure fun i _ ↦ hki i]
  have hone (i : ι) :
      ∫ x, Complex.exp (inner ℝ x t * Complex.I) - 1
        ∂((ρ i).map fun x ↦ x - clippedMean (ρ i)) =
      charFun ((ρ i).map fun x ↦ x - clippedMean (ρ i)) t - 1 := by
    rw [integral_sub (integrable_exp_inner_mul_I t) (integrable_const _), integral_const,
      charFun_apply]
    simp
  simp_rw [hone]
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Complex.exp_sum]
  have hshift : ((inner ℝ b t : ℝ) : ℂ) * Complex.I =
      ∑ i, (t : ℂ) * (clippedMean (ρ i) : ℂ) * Complex.I := by
    have hinner : inner ℝ b t = t * b := (RCLike.inner_apply b t).trans (by rw [conj_trivial])
    rw [hinner]
    simp only [b, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  rw [hshift]
  exact mul_comm _ _

/-- Centering a law changes the distance of its characteristic function from `1` by at most
`|t|` times the size of the centre. -/
private theorem norm_centered_charFun_sub_one_le_add {μ : Measure ℝ}
    (t : ℝ) :
    ‖charFun (μ.map fun x ↦ x - clippedMean μ) t - 1‖ ≤
      ‖1 - charFun μ t‖ + |t| * |clippedMean μ| := by
  have hs := (aemeasurable_id (μ := μ)).charFun_map_sub_const (clippedMean μ) t
  simp only [id_eq, Measure.map_id] at hs
  rw [hs]
  set E := Complex.exp (-(inner ℝ (clippedMean μ) t * Complex.I))
  have hE : ‖E‖ = 1 := by
    dsimp [E]
    rw [← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hE1 : ‖E - 1‖ ≤ |t| * |clippedMean μ| := by
    have hEI : E = Complex.exp (Complex.I * ((-(inner ℝ (clippedMean μ) t) : ℝ) : ℂ)) := by
      dsimp only [E]
      congr 1
      rw [Complex.ofReal_neg]
      ring
    have hin : inner ℝ (clippedMean μ) t = t * clippedMean μ :=
      (RCLike.inner_apply (clippedMean μ) t).trans (by rw [conj_trivial])
    rw [hEI]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
    rw [norm_neg, hin, Real.norm_eq_abs, abs_mul]
  calc ‖E * charFun μ t - 1‖
      = ‖E * (charFun μ t - 1) + (E - 1)‖ := by ring_nf
    _ ≤ ‖E * (charFun μ t - 1)‖ + ‖E - 1‖ := norm_add_le _ _
    _ = ‖1 - charFun μ t‖ + ‖E - 1‖ := by rw [norm_mul, hE, one_mul, norm_sub_rev]
    _ ≤ ‖1 - charFun μ t‖ + |t| * |clippedMean μ| := add_le_add le_rfl hE1

/-- The product of the characteristic functions of a row differs from the characteristic
function of its companion law by at most twice the sum of the squared distances from `1` of the
centred characteristic functions. -/
private theorem norm_prod_charFun_sub_companion_le {ι : Type*} [Fintype ι] (ρ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)] (t : ℝ) :
    ‖(∏ i, charFun (ρ i) t) - ∏ i, (Complex.exp (t * clippedMean (ρ i) * Complex.I) *
        Complex.exp (charFun ((ρ i).map fun x ↦ x - clippedMean (ρ i)) t - 1))‖ ≤
      2 * ∑ i, ‖charFun ((ρ i).map fun x ↦ x - clippedMean (ρ i)) t - 1‖ ^ 2 := by
  have he (i : ι) : ‖Complex.exp (t * clippedMean (ρ i) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hz (i : ι) : charFun (ρ i) t = Complex.exp (t * clippedMean (ρ i) * Complex.I) *
      charFun ((ρ i).map fun x ↦ x - clippedMean (ρ i)) t := by
    have hmap : ((ρ i).map fun x ↦ x - clippedMean (ρ i)).map (· + clippedMean (ρ i)) = ρ i := by
      have hid : (fun x : ℝ ↦ x + clippedMean (ρ i)) ∘ (fun x ↦ x - clippedMean (ρ i)) = id :=
        funext fun x ↦ sub_add_cancel x _
      rw [Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id]
    conv_lhs => rw [← hmap]
    rw [charFun_map_add_const]
    have hinner : inner ℝ (clippedMean (ρ i)) t = t * clippedMean (ρ i) :=
      (RCLike.inner_apply (clippedMean (ρ i)) t).trans (by rw [conj_trivial])
    rw [hinner, Complex.ofReal_mul, mul_comm]
  rw [Finset.prod_congr rfl fun i _ ↦ hz i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← mul_sub, norm_mul, norm_prod]
  simp only [he, Finset.prod_const_one, one_mul]
  rw [← Complex.exp_sum]
  exact Complex.norm_prod_sub_exp_sum_sub_one_le _ fun i _ ↦ norm_charFun_le_one t

-- A finite family of laws whose characteristic functions have a large product near zero
-- has bounded total dispersion.
private theorem sum_dispersion_le_of_prod_charFun {ι : Type*} [Fintype ι]
    (ρ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (ρ i)] {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1)
    (h : ∀ u ∈ Icc (0 : ℝ) r, 1 / 2 ≤ ‖∏ i, charFun (ρ i) u‖) :
    ∑ i, dispersion (ρ i) ≤ 28 * r⁻¹ ^ 2 := by
  have hpt (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      ∑ j, (1 - ‖charFun (ρ j) (r * u)‖ ^ 2) ≤ 2 :=
    sum_one_sub_norm_charFun_sq_le _ _ _
      (h _ ⟨mul_nonneg hr.le hu.1, mul_le_of_le_one_right hr.le hu.2⟩)
  have hci (j : ι) :
      Continuous fun u : ℝ ↦ 1 - ‖charFun (ρ j) (r * u)‖ ^ 2 := by
    have := continuous_charFun_of_opensMeasurableSpace (μ := ρ j)
    fun_prop
  calc ∑ j, dispersion (ρ j)
      ≤ ∑ j, (14 * r⁻¹ ^ 2) *
          ∫ u in (0 : ℝ)..1, (1 - ‖charFun (ρ j) (r * u)‖ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ dispersion_le hr hr1
    _ = (14 * r⁻¹ ^ 2) *
          ∫ u in (0 : ℝ)..1, ∑ j, (1 - ‖charFun (ρ j) (r * u)‖ ^ 2) := by
        rw [← Finset.mul_sum, intervalIntegral.integral_finsetSum
          fun j _ ↦ (hci j).intervalIntegrable _ _]
    _ ≤ (14 * r⁻¹ ^ 2) * ∫ _ in (0 : ℝ)..1, (2 : ℝ) := by
        gcongr
        exact intervalIntegral.integral_mono_on zero_le_one
          ((continuous_finsetSum _ fun j _ ↦ hci j).intervalIntegrable _ _)
          intervalIntegrable_const hpt
    _ = 28 * r⁻¹ ^ 2 := by
        rw [intervalIntegral.integral_const]
        norm_num
        ring

private theorem exists_eventually_sum_dispersion_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Fin (m n) → Ω n → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ}
    (hX : ∀ n j, AEMeasurable (X n j) (μ n))
    (hindep : ∀ n, iIndepFun (X n) (μ n))
    (h : TendstoInDistribution (fun n ω ↦ ∑ j, X n j ω) atTop Z μ μ') :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∑ j, dispersion ((μ n).map (X n j)) ≤ D := by
  let ρ : ∀ n, Fin (m n) → Measure ℝ := fun n j ↦ (μ n).map (X n j)
  have : ∀ n j, IsProbabilityMeasure (ρ n j) := fun n j ↦ inferInstance
  have hprod (n : ℕ) (t : ℝ) :
      charFun ((μ n).map fun ω ↦ ∑ j, X n j ω) t = ∏ j, charFun (ρ n j) t := by
    rw [(hindep n).charFun_map_fun_sum_eq_prod (hX n), Finset.prod_apply]
  let ν : ProbabilityMeasure ℝ := (μ'.map Z).toProbabilityMeasure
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
    apply sum_dispersion_le_of_prod_charFun (ρ n) hr hr1
    intro u hu
    rw [← hprod]
    have hd : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      have : r ≤ δ / 2 := min_le_left _ _
      linarith [hu.2]
    have h1 := hδν hd
    have h2 := hn u hu
    set v := charFun ((μ n).map fun ω ↦ ∑ j, X n j ω) u
    have h3 := dist_triangle (1 : ℂ) (charFun (ν : Measure ℝ) u) v
    rw [show charFun (ν : Measure ℝ) 0 = 1 by simp, dist_comm] at h1
    rw [dist_eq_norm] at h3
    have h4 := norm_sub_norm_le (1 : ℂ) v
    rw [norm_one] at h4
    linarith
  exact ⟨28 * r⁻¹ ^ 2, by positivity, hdisp⟩

private theorem eventually_measureReal_abs_gt_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    {μ : ∀ n, Measure (Ω n)}
    {X : ∀ n, Fin (m n) → Ω n → ℝ}
    (hX : ∀ n j, AEMeasurable (X n j) (μ n))
    (hinf : IsInfinitesimalArray μ X) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ j, ((μ n).map (X n j)).real {x | ε < |x|} ≤ η := by
  have ht := (isInfinitesimalArray_iff.1 hinf) ε hε
  have hev := ht.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hη))
  filter_upwards [hev] with n hn j
  have hle : ((μ n).map (X n j)) {x | ε < |x|} ≤ ⨆ k, μ n {ω | ε < ‖X n k ω‖} := by
    rw [Measure.map_apply_of_aemeasurable (hX n j)
      (measurableSet_lt measurable_const continuous_abs.measurable)]
    simpa only [Set.preimage_ofPred_eq, Real.norm_eq_abs] using
      le_iSup (fun k ↦ μ n {ω | ε < ‖X n k ω‖}) j
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle.trans hn.le)
  rw [ENNReal.toReal_ofReal hη.le] at this
  exact this

private theorem eventually_centered_charFun_bounds
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Fin (m n) → Ω n → ℝ}
    (hX : ∀ n j, AEMeasurable (X n j) (μ n))
    (hinf : IsInfinitesimalArray μ X) (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ j,
      let ρ := (μ n).map (X n j)
      let e := ‖charFun (ρ.map fun x ↦ x - clippedMean ρ) t - 1‖
      e ≤ η ∧ e ≤ ((t ^ 2 / 2 + 2 + |t|) * 36 + |t| * 64) * dispersion ρ := by
  let ρ : ∀ n, Fin (m n) → Measure ℝ := fun n j ↦ (μ n).map (X n j)
  let z : ∀ n, Fin (m n) → ℂ := fun n j ↦
    charFun ((ρ n j).map fun x ↦ x - clippedMean (ρ n j)) t
  let B : ℝ := (t ^ 2 / 2 + 2 + |t|) * 36 + |t| * 64
  let ε : ℝ := min (1 / 8) (η / (4 * (|t| + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hchar := (isInfinitesimalArray_iff_charFun hX).1 hinf t
  have hche := hchar.eventually (Iio_mem_nhds (show (0 : ℝ) < η / 2 by positivity))
  filter_upwards [eventually_measureReal_abs_gt_le (ε := 1 / 4) (η := min ε (1 / 2)) hX hinf
      (by norm_num)
    (lt_min hε (by norm_num)), eventually_measureReal_abs_gt_le hX hinf hε hε,
    hche] with n ht1 ht2 htc
  have hsmall (j : Fin (m n)) : ‖z n j - 1‖ ≤ η := by
    have hcen : |clippedMean (ρ n j)| ≤ ε + ε :=
      (abs_center_le hε.le).trans (by linarith [ht2 j])
    have h1 : ‖1 - charFun (ρ n j) t‖ ≤ η / 2 := by
      refine le_trans ?_ htc.le
      exact le_ciSup (f := fun k ↦ ‖1 - charFun ((μ n).map (X n k)) t‖)
        (Set.finite_range _).bddAbove j
    calc ‖z n j - 1‖
        ≤ ‖1 - charFun (ρ n j) t‖ + |t| * |clippedMean (ρ n j)| :=
          norm_centered_charFun_sub_one_le_add t
      _ ≤ η / 2 + |t| * (ε + ε) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left hcen (abs_nonneg t))
      _ ≤ η := by
        have hε' : ε ≤ η / (4 * (|t| + 1)) := min_le_right _ _
        have : ε * (4 * (|t| + 1)) ≤ η := (le_div_iff₀ (by positivity)).1 hε'
        nlinarith [hε]
  have hbound (j : Fin (m n)) : ‖z n j - 1‖ ≤ B * dispersion (ρ n j) := by
    apply norm_centered_charFun_sub_one_le
    · exact (ht1 j).trans (min_le_right _ _)
    · refine (abs_center_le hε.le).trans ?_
      have : ε ≤ 1 / 8 := min_le_left _ _
      linarith [ht2 j]
  intro j
  exact ⟨hsmall j, hbound j⟩

private theorem tendsto_prod_charFun_sub_companion_of_dispersion
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Fin (m n) → Ω n → ℝ}
    (hX : ∀ n j, AEMeasurable (X n j) (μ n))
    (hinf : IsInfinitesimalArray μ X) {D : ℝ} (hD : 0 ≤ D)
    (hdisp : ∀ᶠ n in atTop, ∑ j, dispersion ((μ n).map (X n j)) ≤ D) (t : ℝ) :
    Tendsto (fun n ↦ (∏ j, charFun ((μ n).map (X n j)) t) -
      charFun (companionCompoundPoisson fun j ↦ (μ n).map (X n j)) t) atTop (𝓝 0) := by
  let ρ : ∀ n, Fin (m n) → Measure ℝ := fun n j ↦ (μ n).map (X n j)
  let z : ∀ n, Fin (m n) → ℂ := fun n j ↦
    charFun ((ρ n j).map fun x ↦ x - clippedMean (ρ n j)) t
  let B : ℝ := (t ^ 2 / 2 + 2 + |t|) * 36 + |t| * 64
  have : 0 ≤ B := by dsimp [B]; positivity
  have herr (n : ℕ) :
      ‖(∏ j, charFun (ρ n j) t) - charFun (companionCompoundPoisson (ρ n)) t‖ ≤
        2 * ∑ j, ‖z n j - 1‖ ^ 2 := by
    rw [charFun_companionCompoundPoisson]
    exact norm_prod_charFun_sub_companion_le (ρ n) t
  rw [Metric.tendsto_atTop]
  intro η hη
  rw [← eventually_atTop]
  let η' : ℝ := η / (2 * (B * D + 1) + 1)
  have hη' : 0 < η' := by dsimp [η']; positivity
  have hb := eventually_centered_charFun_bounds hX hinf t hη'
  filter_upwards [hdisp, hb] with n hn hbn
  have hsmall (j : Fin (m n)) : ‖z n j - 1‖ ≤ η' := (hbn j).1
  have hbound (j : Fin (m n)) : ‖z n j - 1‖ ≤ B * dispersion (ρ n j) := (hbn j).2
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
  calc ‖(∏ j, charFun (ρ n j) t) - charFun (companionCompoundPoisson (ρ n)) t‖
      ≤ 2 * ∑ j, ‖z n j - 1‖ ^ 2 := herr n
    _ ≤ 2 * (η' * (B * D)) := by gcongr
    _ < η := by
      have hden : 0 < 2 * (B * D + 1) + 1 := by positivity
      dsimp [η']
      rw [show 2 * (η / (2 * (B * D + 1) + 1) * (B * D)) =
        (η * (2 * (B * D))) / (2 * (B * D + 1) + 1) by ring]
      rw [div_lt_iff₀ hden]
      nlinarith

/-- **Kallenberg's companion laws** (Kallenberg, Proposition 7.11). Let `X n j`, `j < m n`, be an
infinitesimal triangular array of almost everywhere measurable real random variables, independent
within each row, whose row sums converge in distribution. Then for every `t`, the product of the
characteristic functions of row `n` at `t` differs from the characteristic function of its companion
compound Poisson law `companionCompoundPoisson (fun j ↦ (μ n).map (X n j))` by an amount tending
to `0`. -/
theorem tendsto_prod_charFun_sub_charFun_companionCompoundPoisson
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Fin (m n) → Ω n → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ}
    (hX : ∀ n j, AEMeasurable (X n j) (μ n))
    (hindep : ∀ n, iIndepFun (X n) (μ n))
    (hinf : IsInfinitesimalArray μ X)
    (h : TendstoInDistribution (fun n ω ↦ ∑ j, X n j ω) atTop Z μ μ') (t : ℝ) :
    Tendsto (fun n ↦ (∏ j, charFun ((μ n).map (X n j)) t) -
      charFun (companionCompoundPoisson fun j ↦ (μ n).map (X n j)) t) atTop (𝓝 0) := by
  obtain ⟨D, hD, hdisp⟩ := exists_eventually_sum_dispersion_le hX hindep h
  exact tendsto_prod_charFun_sub_companion_of_dispersion hX hinf hD hdisp t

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
  let k : ℕ → ProbabilityMeasure ℝ := fun n ↦
    ⟨companionCompoundPoisson (ρ n),
      (isInfinitelyDivisible_companionCompoundPoisson (ρ n)).isProbabilityMeasure⟩
  have hk (n : ℕ) : IsInfinitelyDivisible (k n : Measure ℝ) := by
    simpa only [k, ProbabilityMeasure.coe_mk] using
      isInfinitelyDivisible_companionCompoundPoisson (ρ n)
  suffices hlim : Tendsto k atTop (𝓝 ν) from
    hν ▸ isInfinitelyDivisible_of_tendsto hlim hk
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  have hzero := tendsto_prod_charFun_sub_charFun_companionCompoundPoisson hX hindep hinf h t
  have hlim := (h.tendsto_charFun t).sub hzero
  rw [sub_zero] at hlim
  rw [hν]
  refine hlim.congr fun n ↦ ?_
  simp only [k, ProbabilityMeasure.coe_mk]
  rw [← hprod n t]
  exact sub_sub_cancel _ _

end TauCeti
