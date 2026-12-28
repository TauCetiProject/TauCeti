/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Distributions.Uniform.IntegerInterval
import TauCeti.Probability.LocalLimit.Lattice.WeakConvergence

/-!
# The uniform law on a fine grid

If `X n` is uniform on `{0, …, n}`, then `X n / (n + 1)` converges in distribution to the uniform
law on `[0, 1)`. The probability that `X n = ⌊(n + 1) x⌋`, multiplied by `n + 1`, is `1` for
`0 ≤ x < 1` and `0` for every other `x`.
-/

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology

example {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {X : ∀ n, Ω n → ℤ}
    (hX : ∀ n : ℕ, HasLaw (X n) (uniformOn (Icc 0 n)) (μ n))
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {Z : Ω' → Unit → ℝ}
    (hZ : HasLaw Z (volume.withDensity fun x ↦ ENNReal.ofReal ((Ico 0 1).indicator 1 (x ()))) μ') :
    TendstoInDistribution (fun n ω _ ↦ (X n ω : ℝ) / (n + 1)) atTop Z μ μ' := by
  have h := tendstoInDistribution_of_localLimit_lattice (l := atTop)
    (Y := fun n ω (_ : Unit) ↦ X n ω) (a := fun _ _ ↦ 0) (h := fun n _ ↦ 1 / ((n : ℝ) + 1)) (μ := μ)
    (fun n ↦ (Measurable.of_discrete (f := fun (k : ℤ) (_ : Unit) ↦ k)).comp_aemeasurable
      (hX n).aemeasurable) (fun _ ↦ tendsto_one_div_add_atTop_nhds_zero_nat)
    (.of_forall fun x ↦ tendsto_const_nhds.congr fun n ↦ ?_) hZ
  · simpa only [zero_add, one_div, inv_mul_eq_div] using h
  · have hn : (0 : ℝ) < n + 1 := by positivity
    have hcell : 0 ≤ ⌊x () * (n + 1)⌋ ∧ ⌊x () * (n + 1)⌋ ≤ n ↔ 0 ≤ x () ∧ x () < 1 := by
      rw [Int.floor_nonneg, ← Int.lt_add_one_iff, Int.floor_lt]
      push_cast
      rw [mul_nonneg_iff_of_pos_right hn, mul_lt_iff_lt_one_left hn]
    have hset : {ω | (fun _ : Unit ↦ X n ω) = fun r ↦ ⌊(x r - 0) / (1 / ((n : ℝ) + 1))⌋} =
        {ω | X n ω = ⌊x () * (n + 1)⌋} := by
      ext ω
      simpa [funext_iff] using Unique.forall_iff
    rw [hset, (hX n).measureReal_eq (p := (· = ⌊x () * (n + 1)⌋)) .of_discrete,
      ofPred_eq_eq_singleton, measureReal_def, uniformOn_Icc_int_apply_singleton]
    by_cases hx : 0 ≤ x () ∧ x () < 1
    · simp [hcell, hx, ENNReal.toReal_add, abs_of_pos hn, hn.ne']
    · simp [hcell, hx]
