/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
public import TauCeti.Probability.InfinitelyDivisible.Basic
public import TauCeti.Probability.InfinitesimalArray
public import TauCeti.Probability.Distributions.CompoundPoisson.Intensity
public import TauCeti.Topology.Order.ProjIcc
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Algebra.Order.Group.MinMax
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.PowSubExp
import TauCeti.MeasureTheory.Function.L1Space.Truncation
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Map
import TauCeti.Probability.InfinitelyDivisible.Exponent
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

* `TauCeti.accompanyingCompoundPoisson`: the accompanying compound Poisson law of a finite
  family of measures.
* `tendsto_prod_charFun_sub_charFun_accompanyingCompoundPoisson_of_sum_boundedDiffMoment_le`:
  for an infinitesimal array of a.e.-measurable real variables on probability spaces, the
  difference between the product of the marginal characteristic functions and the accompanying
  law's characteristic function converges pointwise to zero when the row sums of the bounded
  second moments of the symmetrized laws are eventually bounded (adapted from Kallenberg,
  Proposition 7.11).
* `TauCeti.tendsto_prod_charFun_sub_charFun_accompanyingCompoundPoisson`: the case of convergent row
  sums, for which the sums of `boundedDiffMoment` over the rows are eventually bounded
  (`TauCeti.exists_eventually_sum_boundedDiffMoment_le`).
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

/-- The integral `∫ x, clipUnit x ∂μ`, which is the mean after clipping to `[-1, 1]`
when `μ` is a probability law. -/
def clippedMean (μ : Measure ℝ) : ℝ := ∫ x, clipUnit x ∂μ

/-- Unfolding `clippedMean`. -/
theorem clippedMean_def (μ : Measure ℝ) :
    clippedMean μ = ∫ x, clipUnit x ∂μ := (rfl)

/-- For `ε ≥ 0`, the absolute value of the clipped mean of a probability measure is at most
`ε` plus its mass outside `[-ε, ε]`. -/
theorem abs_clippedMean_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {ε : ℝ} (hε : 0 ≤ ε) :
    |clippedMean μ| ≤ ε + μ.real {x | ε < |x|} := by
  have hs : MeasurableSet {x : ℝ | ε < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hi : Integrable (fun x : ℝ ↦ ε + {x : ℝ | ε < |x|}.indicator (fun _ ↦ (1 : ℝ)) x) μ :=
    (integrable_const ε).add ((integrable_const (1 : ℝ)).indicator hs)
  refine abs_integral_le_integral_abs.trans ?_
  refine (integral_mono integrable_clipUnit.abs hi fun x ↦ ?_).trans_eq ?_
  · by_cases hx : ε < |x|
    · have : x ∈ {x : ℝ | ε < |x|} := hx
      rw [indicator_of_mem this]
      linarith [(abs_le.2 (clipUnit_mem_Icc x))]
    · have : x ∉ {x : ℝ | ε < |x|} := hx
      rw [indicator_of_notMem this, add_zero, clipUnit_def]
      exact (abs_max_min_le_abs zero_le_one x).trans (not_lt.1 hx)
  · rw [integral_add (integrable_const ε) ((integrable_const (1 : ℝ)).indicator hs),
      integral_indicator_const _ hs]
    simp

/-! ### Centring a law concentrated near the origin -/

private theorem inner_boundedDiffMoment_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : μ.real {x | 1 / 4 < |x|} ≤ 1 / 2) {y : ℝ} (hy : 1 / 2 < |y|) :
    1 / 32 ≤ ∫ x, min 1 ((x - y) ^ 2) ∂μ := by
  have hs : MeasurableSet {x : ℝ | 1 / 4 < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  let A : Set ℝ := {x : ℝ | 1 / 4 < |x|}ᶜ
  have hmass : 1 / 2 ≤ μ.real A := by
    dsimp only [A]
    rw [probReal_compl_eq_one_sub hs]
    linarith
  have hsubset : A ⊆ {x | 1 / 16 ≤ min 1 ((x - y) ^ 2)} := by
    intro x hx
    have hx' : |x| ≤ 1 / 4 := not_lt.1 hx
    have hdiff : 1 / 4 ≤ |x - y| := by
      have := abs_sub_abs_le_abs_sub y x
      rw [abs_sub_comm y x] at this
      linarith
    rw [Set.mem_ofPred_eq]
    refine le_min (by norm_num) ?_
    rw [← sq_abs (x - y)]
    nlinarith
  have hmass' := hmass.trans (measureReal_mono (μ := μ) hsubset)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (.of_forall fun x ↦ le_min zero_le_one (sq_nonneg (x - y)))
    (integrable_min_one_sq_sub (μ := μ) y) (1 / 16)
  linarith

private theorem sq_clip_sub_center_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (y : ℝ) :
    (clipUnit y - clippedMean μ) ^ 2 ≤ 4 * ∫ x, min 1 ((x - y) ^ 2) ∂μ := by
  set c := clippedMean μ
  have hf : Integrable (fun x ↦ clipUnit x - clipUnit y) μ :=
    integrable_clipUnit.sub (integrable_const _)
  have hpt (x : ℝ) : (clipUnit x - clipUnit y) ^ 2 ≤ 4 * min 1 ((x - y) ^ 2) := by
    have hlip : (clipUnit x - clipUnit y) ^ 2 ≤ (x - y) ^ 2 := by
      simpa only [sq_abs] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_clipUnit_sub_clipUnit_le x y) 2
    rcases le_total 1 ((x - y) ^ 2) with h | h
    · rw [min_eq_left h]
      have hbounded : |clipUnit x - clipUnit y| ≤ 2 :=
        (abs_sub _ _).trans
          (by linarith [abs_le.2 (clipUnit_mem_Icc x), abs_le.2 (clipUnit_mem_Icc y)])
      rw [← sq_abs]
      nlinarith [abs_nonneg (clipUnit x - clipUnit y)]
    · rw [min_eq_right h]
      nlinarith [sq_nonneg (x - y)]
  have hmajor := (integrable_min_one_sq_sub (μ := μ) y).const_mul 4
  have hf2 : Integrable (fun x ↦ (clipUnit x - clipUnit y) ^ 2) μ :=
    hmajor.mono' (Continuous.aestronglyMeasurable (by have := continuous_clipUnit; fun_prop))
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpt x)
  have hJ := (Even.convexOn_pow (n := 2) even_two).map_integral_le
    (continuousOn_pow 2) isClosed_univ (.of_forall fun _ ↦ mem_univ _) hf hf2
  have heq : ∫ x, clipUnit x - clipUnit y ∂μ = c - clipUnit y := by
    rw [integral_sub integrable_clipUnit (integrable_const _), integral_const]
    simp only [probReal_univ, one_smul, ← clippedMean_def, c]
  rw [heq] at hJ
  have hmono := integral_mono hf2 hmajor hpt
  rw [integral_const_mul] at hmono
  nlinarith [hJ.trans hmono]

private theorem min_one_sq_sub_center_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : μ.real {x | 1 / 4 < |x|} ≤ 1 / 2) (y : ℝ) :
    min 1 ((y - clippedMean μ) ^ 2) ≤
      (clipUnit y - clippedMean μ) ^ 2 + 32 * ∫ x, min 1 ((x - y) ^ 2) ∂μ := by
  set c := clippedMean μ
  have hn : 0 ≤ ∫ x, min 1 ((x - y) ^ 2) ∂μ :=
    integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _)
  by_cases hy : 1 / 2 < |y|
  · have := inner_boundedDiffMoment_ge hp hy
    nlinarith [min_le_left (1 : ℝ) ((y - c) ^ 2), sq_nonneg (clipUnit y - c)]
  · rw [clipUnit_of_mem (t := y) (Set.mem_Icc.2 (abs_le.1 (by linarith [not_lt.1 hy])))]
    linarith [min_le_right (1 : ℝ) ((y - c) ^ 2)]

private theorem abs_clip_sub_center_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : μ.real {x | 1 / 4 < |x|} ≤ 1 / 2) (hc : |clippedMean μ| ≤ 1 / 4) (y : ℝ) :
    |clipUnit (y - clippedMean μ) - clipUnit y + clippedMean μ| ≤
      64 * ∫ x, min 1 ((x - y) ^ 2) ∂μ := by
  set c := clippedMean μ
  have : 0 ≤ ∫ x, min 1 ((x - y) ^ 2) ∂μ :=
    integral_nonneg fun _ ↦ le_min zero_le_one (sq_nonneg _)
  by_cases hy : 1 / 2 < |y|
  · have h1 := abs_clipUnit_sub_clipUnit_le (y - c) y
    rw [sub_sub_cancel_left, abs_neg] at h1
    have h2 : |clipUnit (y - c) - clipUnit y + c| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith)
    linarith [inner_boundedDiffMoment_ge hp hy]
  · have hy' : |y| ≤ 1 / 2 := not_lt.1 hy
    rw [clipUnit_of_mem (t := y) (Set.mem_Icc.2 (abs_le.1 (hy'.trans (by norm_num)))),
      clipUnit_of_mem (t := y - c)
        (Set.mem_Icc.2 (abs_le.1 ((abs_sub _ _).trans (by linarith [hy']))))]
    simp only [show y - c - y + c = 0 by ring, abs_zero]
    positivity

private theorem charFun_map_sub_center_sub_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (t : ℝ) :
    charFun (μ.map fun x ↦ x - clippedMean μ) t - 1 =
      (∫ y, (Complex.exp (t * (y - clippedMean μ) * Complex.I) - 1 -
        (t : ℂ) * (clipUnit (y - clippedMean μ) : ℂ) * Complex.I) ∂μ) +
      (t : ℂ) * ((∫ y, clipUnit (y - clippedMean μ) - clipUnit y + clippedMean μ ∂μ : ℝ) : ℂ) *
        Complex.I := by
  set c := clippedMean μ
  let g : ℝ → ℂ := fun y ↦
    Complex.exp (t * (y - c) * Complex.I) - 1 - (t : ℂ) * (clipUnit (y - c) : ℂ) * Complex.I
  have hie : Integrable (fun y : ℝ ↦ Complex.exp (t * (y - c) * Complex.I)) μ := by
    have ht : Measurable (fun y : ℝ ↦ y - c) := by fun_prop
    simpa only [Function.comp_def, Complex.ofReal_sub] using
      (integrable_exp_mul_mul_I (μ := μ.map fun y : ℝ ↦ y - c) t).comp_measurable ht
  have hic : Integrable (fun y : ℝ ↦ clipUnit (y - c)) μ := integrable_clipUnit_sub_const c
  have hchar : charFun (μ.map fun x ↦ x - c) t =
      ∫ y, Complex.exp (t * (y - c) * Complex.I) ∂μ := by
    rw [charFun_apply_real, integral_map (by fun_prop) (by fun_prop)]
    congr 1
    funext y
    rw [Complex.ofReal_sub]
  have hlinint : ∫ y, clipUnit (y - c) - clipUnit y + c ∂μ = ∫ y, clipUnit (y - c) ∂μ := by
    have hsub : ∫ y, clipUnit (y - c) - clipUnit y ∂μ =
        (∫ y, clipUnit (y - c) ∂μ) - ∫ y, clipUnit y ∂μ := integral_sub hic integrable_clipUnit
    rw [integral_add (f := fun y ↦ clipUnit (y - c) - clipUnit y) (g := fun _ ↦ c)
        (hic.sub integrable_clipUnit) (integrable_const _), hsub, integral_const]
    simp only [probReal_univ, one_smul, ← clippedMean_def, c]
    ring
  have hdecomp : charFun (μ.map fun x ↦ x - c) t - 1 =
      (∫ y, g y ∂μ) +
        (t : ℂ) * ((∫ y, clipUnit (y - c) - clipUnit y + c ∂μ : ℝ) : ℂ) * Complex.I := by
    rw [hlinint, hchar]
    have h1 : ∫ y, (Complex.exp (t * (y - c) * Complex.I) - 1) ∂μ =
        (∫ y, Complex.exp (t * (y - c) * Complex.I) ∂μ) - 1 := by
      rw [integral_sub hie (integrable_const _), integral_const]
      simp
    dsimp [g]
    rw [integral_sub (f := fun y : ℝ ↦ Complex.exp (t * (y - c) * Complex.I) - 1)
      (g := fun y : ℝ ↦ (t : ℂ) * (clipUnit (y - c) : ℂ) * Complex.I)
      (hie.sub (integrable_const _)) ((hic.ofReal.const_mul _).mul_const _), h1,
      integral_mul_const, integral_const_mul, integral_complex_ofReal]
    ring
  exact hdecomp

/-- For a law concentrated near the origin, centring at the clipped mean gives a characteristic
function close to `1`, with an error controlled by the differences of independent samples. -/
private theorem norm_centered_charFun_sub_one_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : μ.real {x | 1 / 4 < |x|} ≤ 1 / 2) (hc : |clippedMean μ| ≤ 1 / 4) (t : ℝ) :
    ‖charFun (μ.map fun x ↦ x - clippedMean μ) t - 1‖ ≤
      ((t ^ 2 / 2 + 2 + |t|) * 36 + |t| * 64) * boundedDiffMoment μ := by
  set c := clippedMean μ
  set B := t ^ 2 / 2 + 2 + |t|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let g : ℝ → ℂ := fun y ↦
    Complex.exp (t * (y - c) * Complex.I) - 1 - (t : ℂ) * (clipUnit (y - c) : ℂ) * Complex.I
  have hg (y : ℝ) : ‖g y‖ ≤ B * min 1 ((y - c) ^ 2) := by
    have h := norm_cexp_sub_one_sub_max_neg_min_le t (y - c)
    rw [min_comm (y - c) 1, ← clipUnit_def] at h
    refine (le_of_eq ?_).trans (h.trans (le_of_eq ?_))
    · simp only [g, Complex.ofReal_sub]
    · dsimp only [B]; ring
  have hic : Integrable (fun y : ℝ ↦ clipUnit (y - c)) μ := integrable_clipUnit_sub_const c
  have hil : Integrable (fun y : ℝ ↦ clipUnit (y - c) - clipUnit y + c) μ :=
    (hic.sub integrable_clipUnit).add (integrable_const _)
  have hig : Integrable g μ := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by dsimp [g]; fun_prop)) B ?_
    filter_upwards with y
    refine (hg y).trans ?_
    exact mul_le_of_le_one_right hB (min_le_left _ _)
  have hinner : Integrable (fun y : ℝ ↦ ∫ x, min 1 ((x - y) ^ 2) ∂μ) μ :=
    integrable_prod_min_one_sq_sub.integral_prod_right
  have hQ : ∫ y, min 1 ((y - c) ^ 2) ∂μ ≤ 36 * boundedDiffMoment μ := by
    have hpt (y : ℝ) : min 1 ((y - c) ^ 2) ≤
        36 * ∫ x, min 1 ((x - y) ^ 2) ∂μ := by
      linarith [min_one_sq_sub_center_le (μ := μ) hp y, sq_clip_sub_center_le (μ := μ) y]
    have := integral_mono (integrable_min_one_sq_sub (μ := μ) c)
      (hinner.const_mul 36) hpt
    rwa [integral_const_mul, ← boundedDiffMoment_def μ] at this
  have hG : ‖∫ y, g y ∂μ‖ ≤ B * (36 * boundedDiffMoment μ) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono hig.norm ((integrable_min_one_sq_sub (μ := μ) c).const_mul B) hg).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hQ hB
  have hL : |∫ y, clipUnit (y - c) - clipUnit y + c ∂μ| ≤ 64 * boundedDiffMoment μ := by
    refine abs_integral_le_integral_abs.trans ?_
    have := integral_mono hil.abs (hinner.const_mul 64) (abs_clip_sub_center_le hp hc)
    rwa [integral_const_mul, ← boundedDiffMoment_def μ] at this
  rw [charFun_map_sub_center_sub_one (μ := μ) t]
  refine (norm_add_le _ _).trans ?_
  have hn : ‖(t : ℂ) * ((∫ y, clipUnit (y - c) - clipUnit y + c ∂μ : ℝ) : ℂ) * Complex.I‖ =
      |t| * |∫ y, clipUnit (y - c) - clipUnit y + c ∂μ| := by simp
  rw [hn]
  have := mul_le_mul_of_nonneg_left hL (abs_nonneg t)
  dsimp [B] at hG ⊢
  nlinarith

/-! ### The accompanying infinitely divisible laws -/

/-- The jump measure of the accompanying law of a finite family of laws `ρ i`: the sum of the laws
`ρ i` centred at their clipped means `clippedMean (ρ i)`. -/
def accompanyingJumpMeasure {ι : Type*} [Fintype ι] (ρ : ι → Measure ℝ) : Measure ℝ :=
  ∑ i, (ρ i).map fun x ↦ x - clippedMean (ρ i)

/-- Unfolding `accompanyingJumpMeasure`. -/
theorem accompanyingJumpMeasure_def {ι : Type*} [Fintype ι] (ρ : ι → Measure ℝ) :
    accompanyingJumpMeasure ρ = ∑ i, (ρ i).map fun x ↦ x - clippedMean (ρ i) := (rfl)

/-- The accompanying jump measure of a finite family of finite measures is finite. -/
instance isFiniteMeasure_accompanyingJumpMeasure {ι : Type*} [Fintype ι] (ρ : ι → Measure ℝ)
    [∀ i, IsFiniteMeasure (ρ i)] : IsFiniteMeasure (accompanyingJumpMeasure ρ) := by
  rw [accompanyingJumpMeasure_def]
  infer_instance

/-- The **accompanying compound Poisson law** of a finite family of measures `ρ i` on `ℝ`.
Centre each `ρ i` at `clippedMean (ρ i)`, take the compound Poisson law with jump measure equal
to the sum of the centred measures, and translate it by the sum of the centres. If the total
jump mass is infinite, the Poisson rate is zero and the result is the point mass at the sum of
the centres. -/
def accompanyingCompoundPoisson {ι : Type*} [Fintype ι] (ρ : ι → Measure ℝ) : Measure ℝ :=
  (compoundPoissonMeasure (accompanyingJumpMeasure ρ univ).toNNReal
    (cond (accompanyingJumpMeasure ρ) univ)).map fun x ↦ x + ∑ i, clippedMean (ρ i)

/-- Unfolding `accompanyingCompoundPoisson`. -/
theorem accompanyingCompoundPoisson_def {ι : Type*} [Fintype ι] (ρ : ι → Measure ℝ) :
    accompanyingCompoundPoisson ρ =
      (compoundPoissonMeasure (accompanyingJumpMeasure ρ univ).toNNReal
        (cond (accompanyingJumpMeasure ρ) univ)).map fun x ↦ x + ∑ i, clippedMean (ρ i) := (rfl)

/-- The accompanying compound Poisson law of a finite family of measures is a probability
measure. -/
instance isProbabilityMeasure_accompanyingCompoundPoisson {ι : Type*} [Fintype ι]
    (ρ : ι → Measure ℝ) : IsProbabilityMeasure (accompanyingCompoundPoisson ρ) := by
  rw [accompanyingCompoundPoisson_def]
  infer_instance

/-- The accompanying compound Poisson law of a finite family of finite measures is infinitely
divisible. -/
theorem isInfinitelyDivisible_accompanyingCompoundPoisson {ι : Type*} [Fintype ι]
    (ρ : ι → Measure ℝ) [∀ i, IsFiniteMeasure (ρ i)] :
    IsInfinitelyDivisible (accompanyingCompoundPoisson ρ) := by
  have hK := (hasLevyTriplet_compoundPoissonMeasure
    (accompanyingJumpMeasure ρ)).isInfinitelyDivisible.map_smul_add 1 (∑ i, clippedMean (ρ i))
  rw [accompanyingCompoundPoisson_def]
  simpa only [one_smul] using hK

/-- The characteristic function at `t` of the accompanying compound Poisson law of a finite
family of probability measures. -/
theorem charFun_accompanyingCompoundPoisson {ι : Type*} [Fintype ι] (ρ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)] (t : ℝ) :
    charFun (accompanyingCompoundPoisson ρ) t =
      ∏ i, (Complex.exp (t * clippedMean (ρ i) * Complex.I) *
        Complex.exp (charFun ((ρ i).map fun x ↦ x - clippedMean (ρ i)) t - 1)) := by
  let b : ℝ := ∑ i, clippedMean (ρ i)
  rw [accompanyingCompoundPoisson_def, charFun_map_add_const, charFun_compoundPoissonMeasure_cond]
  have hki (i : ι) : Integrable (fun x : ℝ ↦ Complex.exp (inner ℝ x t * Complex.I) - 1)
      ((ρ i).map fun x ↦ x - clippedMean (ρ i)) :=
    (integrable_exp_inner_mul_I t).sub (integrable_const _)
  have hsum : (∫ x, Complex.exp (inner ℝ x t * Complex.I) - 1 ∂accompanyingJumpMeasure ρ) =
      ∑ i, ∫ x, Complex.exp (inner ℝ x t * Complex.I) - 1
        ∂((ρ i).map fun x ↦ x - clippedMean (ρ i)) := by
    rw [accompanyingJumpMeasure_def]
    exact integral_finsetSum_measure fun i _ ↦ hki i
  rw [hsum]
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
    have hinner : inner ℝ b t = t * b := (Real.inner_apply b t).trans (mul_comm _ _)
    rw [hinner]
    simp only [b, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  rw [hshift]
  exact mul_comm _ _

/-- The product of the characteristic functions of a row differs from the characteristic
function of its accompanying law by at most twice the sum of the squared distances from `1` of the
centred characteristic functions. -/
private theorem norm_prod_charFun_sub_accompanying_le {ι : Type*} [Fintype ι] (ρ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (ρ i)] (t : ℝ) :
    ‖(∏ i, charFun (ρ i) t) - charFun (accompanyingCompoundPoisson ρ) t‖ ≤
      2 * ∑ i, ‖charFun ((ρ i).map fun x ↦ x - clippedMean (ρ i)) t - 1‖ ^ 2 := by
  rw [charFun_accompanyingCompoundPoisson]
  have he (i : ι) : ‖Complex.exp (t * clippedMean (ρ i) * Complex.I)‖ = 1 := by
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have hz (i : ι) : charFun (ρ i) t = Complex.exp (t * clippedMean (ρ i) * Complex.I) *
      charFun ((ρ i).map fun x ↦ x - clippedMean (ρ i)) t := by
    simp only [sub_eq_add_neg]
    rw [← (ρ i).charFun_mul_exp_neg_eq_charFun_map_add_const (clippedMean (ρ i)) t,
      mul_left_comm, ← Complex.exp_add]
    rw [show (t : ℂ) * clippedMean (ρ i) * Complex.I +
        -((t : ℂ) * clippedMean (ρ i)) * Complex.I = 0 by ring,
      Complex.exp_zero, mul_one]
  rw [Finset.prod_congr rfl fun i _ ↦ hz i, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    ← mul_sub, norm_mul, norm_prod]
  simp only [he, Finset.prod_const_one, one_mul]
  rw [← Complex.exp_sum]
  exact Complex.norm_prod_sub_exp_sum_sub_one_le _ fun i _ ↦ norm_charFun_le_one t

/-- Suppose each row consists of independent, almost everywhere measurable real random
variables on a probability space, and the row sums converge in distribution to a variable on
a probability space. Then the sums over the rows of `boundedDiffMoment` of the summands' laws
are eventually bounded. -/
theorem exists_eventually_sum_boundedDiffMoment_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Fin (m n) → Ω n → ℝ}
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → ℝ}
    (hX : ∀ n j, AEMeasurable (X n j) (μ n))
    (hindep : ∀ n, iIndepFun (X n) (μ n))
    (h : TendstoInDistribution (fun n ω ↦ ∑ j, X n j ω) atTop Z μ μ') :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∑ j, boundedDiffMoment ((μ n).map (X n j)) ≤ D := by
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
  have hdisp : ∀ᶠ n in atTop, ∑ j, boundedDiffMoment (ρ n j) ≤ 28 * r⁻¹ ^ 2 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 huniform (1 / 4) (by norm_num)] with n hn
    apply sum_boundedDiffMoment_le_of_prod_charFun (ρ n) hr hr1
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

private theorem eventually_centered_charFun_bounds
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Fin (m n) → Ω n → ℝ}
    (hX : ∀ n j, AEMeasurable (X n j) (μ n))
    (hinf : IsInfinitesimalArray μ X) (t : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ j,
      ‖charFun (((μ n).map (X n j)).map fun x ↦ x - clippedMean ((μ n).map (X n j))) t - 1‖ ≤
          η ∧
        ‖charFun (((μ n).map (X n j)).map fun x ↦ x - clippedMean ((μ n).map (X n j))) t - 1‖ ≤
          ((t ^ 2 / 2 + 2 + |t|) * 36 + |t| * 64) * boundedDiffMoment ((μ n).map (X n j)) := by
  let ρ : ∀ n, Fin (m n) → Measure ℝ := fun n j ↦ (μ n).map (X n j)
  let z : ∀ n, Fin (m n) → ℂ := fun n j ↦
    charFun ((ρ n j).map fun x ↦ x - clippedMean (ρ n j)) t
  let B : ℝ := (t ^ 2 / 2 + 2 + |t|) * 36 + |t| * 64
  let ε : ℝ := min (1 / 8) (η / (4 * (|t| + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hchar := (isInfinitesimalArray_iff_charFun hX).1 hinf t
  have hche := hchar.eventually (Iio_mem_nhds (show (0 : ℝ) < η / 2 by positivity))
  filter_upwards [hinf.eventually_measureReal_map_norm_gt_le (ε := 1 / 4)
      (η := min ε (1 / 2)) hX (by norm_num) (lt_min hε (by norm_num)),
    hinf.eventually_measureReal_map_norm_gt_le hX hε hε,
    hche] with n ht1 ht2 htc
  simp only [Real.norm_eq_abs] at ht1 ht2
  have hsmall (j : Fin (m n)) : ‖z n j - 1‖ ≤ η := by
    have hcen : |clippedMean (ρ n j)| ≤ ε + ε :=
      (abs_clippedMean_le hε.le).trans (by linarith [ht2 j])
    have h1 : ‖1 - charFun (ρ n j) t‖ ≤ η / 2 := by
      refine le_trans ?_ htc.le
      exact le_ciSup (f := fun k ↦ ‖1 - charFun ((μ n).map (X n k)) t‖)
        (Set.finite_range _).bddAbove j
    calc ‖z n j - 1‖
        ≤ ‖1 - charFun (ρ n j) t‖ + |t| * |clippedMean (ρ n j)| := by
          simpa only [Real.norm_eq_abs] using
            norm_charFun_map_sub_const_sub_one_le (μ := ρ n j) _ t
      _ ≤ η / 2 + |t| * (ε + ε) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left hcen (abs_nonneg t))
      _ ≤ η := by
        have hε' : ε ≤ η / (4 * (|t| + 1)) := min_le_right _ _
        have : ε * (4 * (|t| + 1)) ≤ η := (le_div_iff₀ (by positivity)).1 hε'
        nlinarith [hε]
  have hbound (j : Fin (m n)) : ‖z n j - 1‖ ≤ B * boundedDiffMoment (ρ n j) := by
    apply norm_centered_charFun_sub_one_le
    · exact (ht1 j).trans (min_le_right _ _)
    · refine (abs_clippedMean_le hε.le).trans ?_
      have : ε ≤ 1 / 8 := min_le_left _ _
      linarith [ht2 j]
  intro j
  exact ⟨hsmall j, hbound j⟩

/-- **Accompanying laws under bounded second moments of the symmetrized laws**
(adapted from Kallenberg, Proposition 7.11). Let `X n j`, `j < m n`, be an infinitesimal
triangular array of almost everywhere measurable real random variables on probability spaces
whose rows have eventually bounded sums of `boundedDiffMoment`. Then for every `t`, the
product of the characteristic functions of row `n` at `t` differs from the characteristic
function of its accompanying compound Poisson law by an amount tending to `0`. This form does
not assume that the row sums converge. -/
theorem tendsto_prod_charFun_sub_charFun_accompanyingCompoundPoisson_of_sum_boundedDiffMoment_le
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {m : ℕ → ℕ}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Fin (m n) → Ω n → ℝ}
    (hX : ∀ n j, AEMeasurable (X n j) (μ n)) (hinf : IsInfinitesimalArray μ X) {D : ℝ}
    (hdisp : ∀ᶠ n in atTop, ∑ j, boundedDiffMoment ((μ n).map (X n j)) ≤ D) (t : ℝ) :
    Tendsto (fun n ↦ (∏ j, charFun ((μ n).map (X n j)) t) -
      charFun (accompanyingCompoundPoisson fun j ↦ (μ n).map (X n j)) t) atTop (𝓝 0) := by
  let ρ : ∀ n, Fin (m n) → Measure ℝ := fun n j ↦ (μ n).map (X n j)
  let z : ∀ n, Fin (m n) → ℂ := fun n j ↦
    charFun ((ρ n j).map fun x ↦ x - clippedMean (ρ n j)) t
  let B : ℝ := (t ^ 2 / 2 + 2 + |t|) * 36 + |t| * 64
  have : 0 ≤ B := by dsimp [B]; positivity
  have herr (n : ℕ) :
      ‖(∏ j, charFun (ρ n j) t) - charFun (accompanyingCompoundPoisson (ρ n)) t‖ ≤
        2 * ∑ j, ‖z n j - 1‖ ^ 2 :=
    norm_prod_charFun_sub_accompanying_le (ρ n) t
  rw [Metric.tendsto_atTop]
  intro η hη
  rw [← eventually_atTop]
  have hD : 0 ≤ D := hdisp.exists.elim fun n hn ↦
    (Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ boundedDiffMoment_nonneg (ρ n j)).trans hn
  let η' : ℝ := η / (2 * (B * D + 1) + 1)
  have hη' : 0 < η' := by dsimp [η']; positivity
  have hb := eventually_centered_charFun_bounds hX hinf t hη'
  filter_upwards [hdisp, hb] with n hn hbn
  have hsmall (j : Fin (m n)) : ‖z n j - 1‖ ≤ η' := (hbn j).1
  have hbound (j : Fin (m n)) : ‖z n j - 1‖ ≤ B * boundedDiffMoment (ρ n j) := (hbn j).2
  have hsum : ∑ j, ‖z n j - 1‖ ^ 2 ≤ η' * (B * D) := by
    calc ∑ j, ‖z n j - 1‖ ^ 2
        ≤ ∑ j, η' * (B * boundedDiffMoment (ρ n j)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [sq]
          exact mul_le_mul (hsmall j) (hbound j) (norm_nonneg _) hη'.le
      _ = η' * (B * ∑ j, boundedDiffMoment (ρ n j)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ η' * (B * D) := by gcongr
  rw [dist_zero_right]
  calc ‖(∏ j, charFun (ρ n j) t) - charFun (accompanyingCompoundPoisson (ρ n)) t‖
      ≤ 2 * ∑ j, ‖z n j - 1‖ ^ 2 := herr n
    _ ≤ 2 * (η' * (B * D)) := by gcongr
    _ < η := by
      have hden : 0 < 2 * (B * D + 1) + 1 := by positivity
      dsimp [η']
      rw [show 2 * (η / (2 * (B * D + 1) + 1) * (B * D)) =
        (η * (2 * (B * D))) / (2 * (B * D + 1) + 1) by ring]
      rw [div_lt_iff₀ hden]
      nlinarith

/-- **Accompanying laws for convergent row sums** (adapted from Kallenberg, Proposition 7.11).
Let `X n j`, `j < m n`, be an infinitesimal triangular array of almost everywhere measurable real
random variables on probability spaces, independent within each row, whose row sums converge
in distribution to a random variable on a probability space. Then for every `t`, the product of the
characteristic functions of row `n` at `t` differs from the characteristic function of its
accompanying compound Poisson law `accompanyingCompoundPoisson (fun j ↦ (μ n).map (X n j))`
by an amount tending to `0`. -/
theorem tendsto_prod_charFun_sub_charFun_accompanyingCompoundPoisson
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
      charFun (accompanyingCompoundPoisson fun j ↦ (μ n).map (X n j)) t) atTop (𝓝 0) := by
  obtain ⟨D, -, hdisp⟩ := exists_eventually_sum_boundedDiffMoment_le hX hindep h
  exact tendsto_prod_charFun_sub_charFun_accompanyingCompoundPoisson_of_sum_boundedDiffMoment_le
    hX hinf hdisp t

/-! ### Khintchine's theorem -/

/-- **Khintchine's theorem.** Let `X n j`, for `j < m n`, be an infinitesimal triangular array
of almost everywhere measurable real random variables on the probability spaces `(Ω n, μ n)`,
and let the variables in each row be independent. If the row sums converge in distribution to a
real random variable `Z` on a probability space `(Ω', μ')`, then the law of `Z` is infinitely
divisible. -/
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
    ⟨accompanyingCompoundPoisson (ρ n),
      inferInstance⟩
  have hk (n : ℕ) : IsInfinitelyDivisible (k n : Measure ℝ) := by
    simpa only [k, ProbabilityMeasure.coe_mk] using
      isInfinitelyDivisible_accompanyingCompoundPoisson (ρ n)
  suffices hlim : Tendsto k atTop (𝓝 ν) from
    hν ▸ isInfinitelyDivisible_of_tendsto hlim hk
  rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
  intro t
  have hzero := tendsto_prod_charFun_sub_charFun_accompanyingCompoundPoisson hX hindep hinf h t
  have hlim := (h.tendsto_charFun t).sub hzero
  rw [sub_zero] at hlim
  rw [hν]
  refine hlim.congr fun n ↦ ?_
  simp only [k, ProbabilityMeasure.coe_mk]
  rw [← hprod n t]
  exact sub_sub_cancel _ _

end TauCeti
