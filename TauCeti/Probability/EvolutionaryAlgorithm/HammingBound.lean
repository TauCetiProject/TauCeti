/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.EvolutionaryAlgorithm.ElitistKernel
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.InformationTheory.Hamming

/-!
# Hamming distance after one elitist mutation

For a target string `z` and `a ∈ [0, 1]`, the potential `a ^ hammingDist x z` gives a factor
of `a` to each bit that differs from the target. Suppose each bit of `x` flips independently
with probability `p ∈ [0, 1]`. For any objective,
`TauCeti.integral_pow_hammingDist_elitistKernel_le` bounds the expected potential after
elitist selection by `(p + (1 - p) * a) ^ hammingDist x z`.

This is the one-step estimate for bounding the probability of reaching a target by time `t`.
The base `1 - (1 - p) ^ t` becomes `1 - (1 - p) ^ (t + 1)` under this update.

## References

* B. Doerr, *Probabilistic tools for the analysis of randomized optimization heuristics*,
  arXiv:1801.06733v6 (2021), proof of Theorem 1.9.4. We use the observation that an unflipped
  bit cannot be corrected, here for arbitrary mutation rates and targets.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

/-- For any objective `f` and target `z`, after one elitist step with independent bit flips
of probability `p`, the expected value of `a` to the power of the new Hamming distance is at
most `p + (1 - p) * a` to the power of the initial distance, for `0 ≤ a ≤ 1`. -/
theorem integral_pow_hammingDist_elitistKernel_le {n : ℕ} {β : Type*} [LE β] [DecidableLE β]
    (f : (Fin n → Bool) → β) (x z : Fin n → Bool) (p : unitInterval) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    (∫ y, a ^ hammingDist y z ∂elitistKernel f (bitFlipMask n p) x) ≤
      ((p : ℝ) + (1 - p) * a) ^ hammingDist x z := by
  -- Count only initial disagreements that the mask leaves untouched.
  let w (i : Fin n) (b : Bool) : ℝ := if b then 1 else if x i = z i then 1 else a
  rw [elitistKernel_apply, integral_map .of_discrete .of_discrete]
  calc
    _ ≤ ∫ m, ∏ i, w i (m i) ∂bitFlipMask n p := by
      refine integral_mono .of_finite .of_finite fun m ↦ ?_
      calc
        _ = ∏ i, (if elitistStep f x m i = z i then 1 else a) := by
          simp [prod_ite_eq_pow_mul_pow_hammingDist]
        _ ≤ _ := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ ite_nonneg zero_le_one ha.1) fun i _ ↦ ?_
          cases hm : m i with
          | true => simp [w, ite_le_one le_rfl ha.2]
          | false => simp [w, hm]
    _ = ∏ i, (if x i = z i then 1 else (p : ℝ) + (1 - p) * a) := by
      rw [bitFlipMask_def, integral_fintype_prod_eq_prod w]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases h : x i = z i <;> simp [integral_bernoulliMeasure, w, h]
    _ = _ := by simp [prod_ite_eq_pow_mul_pow_hammingDist]

end TauCeti
