/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Mul
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Ring

/-!
# Hoeffding's lemma for finite distributions

`Convexity.StdSimplex.sum_weights_mul_exp_le` bounds a weighted sum of exponentials
by applying `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` to a finite probability measure.
-/

public section

open Finset Matrix MeasureTheory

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
  have hMean : (∫ i, f i ∂q.toMeasure) = ⇑p.weights ⬝ᵥ f := hIntegral f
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
  have hab : a ≤ b := by
    obtain ⟨i, hi⟩ := p.support_weights_nonempty
    exact (hf i hi).1.trans (hf i hi).2
  have hCorrection : ((b - a) / 2) ^ 2 * t ^ 2 / 2 = t ^ 2 * (b - a) ^ 2 / 8 := by ring
  calc
    _ = ProbabilityTheory.mgf f q.toMeasure t := by
      rw [ProbabilityTheory.mgf, hIntegral, dotProduct]
    _ ≤ _ := by
      rw [hShift, hMean, add_comm, Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      simpa only [hMean, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), hCorrection] using hBound.mgf_le t

end Convexity.StdSimplex
