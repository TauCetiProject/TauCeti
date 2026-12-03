/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.StdSimplex.DotProduct
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Hoeffding's lemma for mixed strategies

A point `p` of the probability simplex `TauCeti.simplex ι` is a probability distribution on the
finite type `ι`. Hoeffding's lemma for this distribution bounds the expectation of `exp (t * v)`,
for values `v i` in an interval `[a, b]`, by `exp (t * (p ⬝ᵥ v) + t ^ 2 * (b - a) ^ 2 / 8)`. It is
the step bounding the growth of the exponential weights in the analysis of exponential-weights
online learning.

## Main results

* `TauCeti.sum_mul_exp_mul_le_of_mem_simplex`: Hoeffding's lemma for a mixed strategy, obtained
  from Mathlib's `ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc` for the measure of `p`.

## References

* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, J. Amer. Statist.
  Assoc. **58** (1963), 13–30, inequality (4.16).
-/

public section

open Finset Matrix MeasureTheory ProbabilityTheory Real

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- **Hoeffding's lemma** for a mixed strategy: if the values `v i` lie in `[a, b]`, then the
expectation of `exp (t * v)` under `p ∈ simplex ι` is at most
`exp (t * (p ⬝ᵥ v) + t ^ 2 * (b - a) ^ 2 / 8)`. -/
theorem sum_mul_exp_mul_le_of_mem_simplex {p v : ι → ℝ} (hp : p ∈ simplex ι) {a b : ℝ}
    (hv : ∀ i, v i ∈ Set.Icc a b) (t : ℝ) :
    ∑ i, p i * exp (t * v i) ≤ exp (t * (p ⬝ᵥ v) + t ^ 2 * (b - a) ^ 2 / 8) := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  -- The distribution `p` as a probability measure on `ι` with every set measurable.
  let _ : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let μ := (PMF.ofFintype (fun i ↦ ENNReal.ofReal (p i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hp0 i, hp1, ENNReal.ofReal_one])).toMeasure
  have hint (f : ι → ℝ) : ∫ i, f i ∂μ = ∑ i, p i * f i := by
    simp [μ, PMF.integral_eq_sum, ENNReal.toReal_ofReal (hp0 _)]
  have hmean : ∫ i, v i ∂μ = p ⬝ᵥ v := hint v
  have h := (hasSubgaussianMGF_of_mem_Icc (μ := μ) (measurable_of_countable v).aemeasurable
    (ae_of_all _ hv)).mgf_le t
  rw [mgf, hint, hmean] at h
  have hsplit : ∑ i, p i * exp (t * v i) =
      exp (t * (p ⬝ᵥ v)) * ∑ i, p i * exp (t * (v i - p ⬝ᵥ v)) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub, exp_sub]
    field_simp
  rw [hsplit, exp_add]
  gcongr
  refine h.trans_eq (congrArg exp ?_)
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, norm_eq_abs, NNReal.coe_ofNat, div_pow,
    sq_abs]
  ring

end TauCeti
