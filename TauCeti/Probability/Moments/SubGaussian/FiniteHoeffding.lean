/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Mul
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Ring

/-!
# Hoeffding's lemma and inequality for finite distributions

`Convexity.StdSimplex.sum_weights_mul_exp_le` bounds the weighted sum of `Real.exp (t * f i)`
for simplex weights `p` and values `f i ∈ Set.Icc a b` on their support by
`Real.exp (t * (⇑p.weights ⬝ᵥ f) + t ^ 2 * (b - a) ^ 2 / 8)`.
This bound applies to potential arguments such as the regret analysis of Hedge.

`Convexity.StdSimplex.sum_filter_prod_weights_le_exp` is Hoeffding's inequality for independent
draws from finitely many finite distributions, written as a finite sum: the tuples at which the
sum of bounded functions exceeds the sum of their means by at least `t ≥ 0` have total product
weight at most `Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2)`. This is the form used by sampling
arguments that pick a tuple outside finitely many such events.
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Convexity.StdSimplex

/-- For weights `p` in the standard simplex and values `f` in `Set.Icc a b` on their support,
the weighted exponential sum is bounded by the exponential of the weighted mean times `t` plus the
Hoeffding correction `t ^ 2 * (b - a) ^ 2 / 8`. -/
theorem sum_weights_mul_exp_le {ι : Type*} [Fintype ι] (p : StdSimplex ℝ ι) {f : ι → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ p.weights.support, f i ∈ Set.Icc a b) (t : ℝ) :
    ∑ i, p.weights i * Real.exp (t * f i) ≤
      Real.exp (t * (⇑p.weights ⬝ᵥ f) + t ^ 2 * (b - a) ^ 2 / 8) := by
  classical
  let : MeasurableSpace ι := ⊤
  let q : PMF ι := PMF.ofFintype (fun i ↦ ENNReal.ofReal (p.weights i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ p.weights_nonneg i), p.total_of_fintype,
      ENNReal.ofReal_one])
  have hIntegral (g : ι → ℝ) : ∫ i, g i ∂q.toMeasure = ⇑p.weights ⬝ᵥ g := by
    rw [q.integral_eq_sum, dotProduct]
    simp only [q, PMF.ofFintype_apply, ENNReal.toReal_ofReal (p.weights_nonneg _), smul_eq_mul]
  have hBounded : ∀ᵐ i ∂q.toMeasure, f i ∈ Set.Icc a b := by
    rw [ae_iff, q.toMeasure_apply_eq_zero_iff MeasurableSpace.measurableSet_top]
    refine Set.disjoint_left.2 fun i hi hbad ↦ hbad (hf i ?_)
    exact Finsupp.mem_support_iff.2 fun hz ↦ (q.mem_support_iff i).1 hi (by simp [q, hz])
  have hBound := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
    (μ := q.toMeasure) measurable_from_top.aemeasurable hBounded
  have hShift : ProbabilityTheory.mgf f q.toMeasure t =
      ProbabilityTheory.mgf (fun i ↦ f i - (∫ j, f j ∂q.toMeasure)) q.toMeasure t *
        Real.exp (t * (∫ j, f j ∂q.toMeasure)) := by
    rw [← ProbabilityTheory.mgf_add_const]
    simp only [sub_add_cancel]
  have hVariance : (((‖b - a‖₊ / 2) ^ 2 : NNReal) : ℝ) = ((b - a) / 2) ^ 2 := by
    push_cast
    simp only [Real.norm_eq_abs, div_pow, sq_abs]
  have hCorrection : ((b - a) / 2) ^ 2 * t ^ 2 / 2 = t ^ 2 * (b - a) ^ 2 / 8 := by ring
  calc
    _ = ProbabilityTheory.mgf f q.toMeasure t := by
      rw [ProbabilityTheory.mgf, hIntegral, dotProduct]
    _ ≤ _ := by
      rw [hShift, hIntegral f, add_comm, Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [← hCorrection, ← hVariance, ← hIntegral f]
      exact hBound.mgf_le t

/-- **Hoeffding's inequality** for independent draws from finite distributions, as a finite sum.
Draw the coordinate `x i` from the weights of `p i`, independently, and let `X i` take values in
`Set.Icc (a i) (b i)`. Then the tuples `x` at which `∑ i, (X i (x i) - ⇑(p i).weights ⬝ᵥ X i)` is
at least `t ≥ 0` have total probability `∑ x, ∏ i, (p i).weights (x i)` at most
`Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2)`. -/
theorem sum_filter_prod_weights_le_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (p : ∀ i, StdSimplex ℝ (Ω i)) (X : ∀ i, Ω i → ℝ) {a b : ι → ℝ}
    (hX : ∀ i x, X i x ∈ Set.Icc (a i) (b i)) {t : ℝ} (ht : 0 ≤ t) :
    ∑ x : (∀ i, Ω i) with t ≤ ∑ i, (X i (x i) - ⇑(p i).weights ⬝ᵥ X i),
        ∏ i, (p i).weights (x i) ≤
      Real.exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  -- Realize the draws as the coordinates of a product of probability measures.
  let (i : ι) : MeasurableSpace (Ω i) := ⊤
  have (i : ι) : MeasurableSingletonClass (Ω i) := ⟨fun _ ↦ trivial⟩
  let q (i : ι) : PMF (Ω i) := PMF.ofFintype (fun y ↦ ENNReal.ofReal ((p i).weights y)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ (p i).weights_nonneg y),
      (p i).total_of_fintype, ENNReal.ofReal_one])
  let μ (i : ι) : Measure (Ω i) := (q i).toMeasure
  have hmeas (i : ι) : Measurable (X i) := measurable_of_countable _
  let Y (i : ι) (y : Ω i) := X i y - ⇑(p i).weights ⬝ᵥ X i
  have hindep : iIndepFun (fun i (x : ∀ i, Ω i) ↦ Y i (x i)) (Measure.pi μ) :=
    iIndepFun_pi fun i ↦ (measurable_of_countable (Y i)).aemeasurable
  have hsub (i : ι) :
      HasSubgaussianMGF (fun x : ∀ i, Ω i ↦ Y i (x i))
        ((‖b i - a i‖₊ / 2) ^ 2) (Measure.pi μ) := by
    have hx : AEMeasurable (fun x : ∀ i, Ω i ↦ X i (x i)) (Measure.pi μ) :=
      ((hmeas i).comp (measurable_pi_apply i)).aemeasurable
    have hmean : ∫ x : ∀ i, Ω i, X i (x i) ∂Measure.pi μ = ⇑(p i).weights ⬝ᵥ X i := by
      rw [integral_comp_eval (hmeas i).aestronglyMeasurable, PMF.integral_eq_sum, dotProduct]
      simp [q, ENNReal.toReal_ofReal ((p i).weights_nonneg _)]
    simpa only [Y, hmean] using hasSubgaussianMGF_of_mem_Icc hx (ae_of_all _ fun x ↦ hX i (x i))
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
    hindep (s := univ) (fun i _ ↦ hsub i) ht
  -- The probability of the event is the sum of the weights of its tuples.
  have hmass : (Measure.pi μ).real {x | t ≤ ∑ i, Y i (x i)} =
      ∑ x : (∀ i, Ω i) with t ≤ ∑ i, (X i (x i) - ⇑(p i).weights ⬝ᵥ X i),
        ∏ i, (p i).weights (x i) := by
    have hset : {x : ∀ i, Ω i | t ≤ ∑ i, Y i (x i)} =
        ↑(univ.filter fun x : ∀ i, Ω i ↦ t ≤ ∑ i, (X i (x i) - ⇑(p i).weights ⬝ᵥ X i)) := by
      ext; simp [Y]
    rw [hset, ← sum_measureReal_singleton]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.ofFintype_apply,
      ENNReal.toReal_ofReal ((p i).weights_nonneg _)]
  have hvariance : (2 * ∑ i, ((((‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ))) =
      (∑ i, (b i - a i) ^ 2) / 2 := by
    rw [div_eq_mul_inv, sum_mul, mul_sum]
    congr 1
    ext i
    simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
      Real.norm_eq_abs, div_pow, sq_abs]
    ring
  simp only [NNReal.coe_sum] at htail
  rw [hvariance, hmass] at htail
  refine htail.trans_eq (congr_arg Real.exp ?_)
  ring

end Convexity.StdSimplex
