/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.TwoState
public import TauCeti.Probability.MarkovChain.Mixing

/-!
# Exact mixing distances for the two-state chain

The worst-case normalized total variation distance between starts of `twoStateChain a b`
after `n` steps is `|1 - a - b| ^ n`. The distance to `twoStateEquilibrium a b` is this
factor times `max q (1 - q)`, where `q = a / (a + b)`. This formula includes the identity
chain `a = b = 0`: its chosen equilibrium is the point mass at `false`, so the worst-case
distance is `1`. When `a + b ≠ 0`, the coefficient is the usual `max a b / (a + b)`.

Both distances tend to zero exactly when `0 < a + b < 2`, allowing absorbing chains as well
as irreducible ones. The identity chain and the deterministic exchange chain are excluded.

## Main results

* `TauCeti.Probability.tvBetweenStarts_twoStateChain`: the exact distance between starts.
* `TauCeti.Probability.tvToStationary_twoStateChain`: the exact distance to equilibrium.
* `TauCeti.Probability.tendsto_tvBetweenStarts_twoStateChain_iff`: convergence of the distance
  between starts precisely for `0 < a + b < 2`.
* `TauCeti.Probability.tendsto_tvToStationary_twoStateChain_iff`: the same criterion for the
  distance to equilibrium.

## References

D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
second edition, American Mathematical Society, 2017, §1.1 and Chapter 4.

Formal inputs: `tvDist_twoStateChain_pow_comp`, the two row-to-equilibrium formulas, and
Mathlib's `tendsto_pow_atTop_nhds_zero_iff`.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TauCeti.Probability

variable (a b : unitInterval)

/-- The exact worst-case normalized total variation distance between starts of a two-state
chain. This includes time zero, the identity chain, and the deterministic exchange chain. -/
theorem tvBetweenStarts_twoStateChain (n : ℕ) :
    (twoStateChain a b).tvBetweenStarts n = |1 - (a : ℝ) - b| ^ n := by
  have hdirac (x : Bool) : (twoStateChain a b ^ n) ∘ₘ Measure.dirac x =
      (twoStateChain a b ^ n) x :=
    Measure.dirac_bind (twoStateChain a b ^ n).measurable x
  have hpair (x y : Bool) :
      tvDist ((twoStateChain a b ^ n) x) ((twoStateChain a b ^ n) y) =
        |1 - (a : ℝ) - b| ^ n * tvDist (Measure.dirac x) (Measure.dirac y) := by
    simpa only [hdirac] using
      tvDist_twoStateChain_pow_comp a b n (ν := Measure.dirac x) (ν' := Measure.dirac y) (by simp)
  apply le_antisymm
  · apply Kernel.tvBetweenStarts_le_iff.mpr
    intro x y
    rw [hpair]
    have h := tvDist_div_two_le_one (μ := Measure.dirac x) (ν := Measure.dirac y)
    nlinarith [pow_nonneg (abs_nonneg (1 - (a : ℝ) - b)) n]
  · have h := (twoStateChain a b).tvDist_pow_apply_div_two_le_tvBetweenStarts
      (t := n) false true
    simpa [hpair, tvDist_dirac_left, Measure.dirac_real_apply] using h

/-- The exact worst-case normalized total variation distance to the chosen equilibrium law.
The coefficient `max q (1 - q)` remains valid when both switching probabilities vanish. -/
theorem tvToStationary_twoStateChain (n : ℕ) :
    (twoStateChain a b).tvToStationary (twoStateEquilibrium a b) n =
      max ((a : ℝ) / (a + b)) (1 - a / (a + b)) * |1 - (a : ℝ) - b| ^ n := by
  rw [Kernel.tvToStationary_def, iSup, Bool.range_eq, csSup_pair,
    tvDist_twoStateChain_pow_false_twoStateEquilibrium,
    tvDist_twoStateChain_pow_true_twoStateEquilibrium,
    max_mul_of_nonneg _ _ (pow_nonneg (abs_nonneg _) n)]
  congr 1 <;> ring

/-- The two-state chain forgets its starting state exactly when the sum of its switching
probabilities is strictly between zero and two. -/
theorem tendsto_tvBetweenStarts_twoStateChain_iff :
    Tendsto (fun n ↦ (twoStateChain a b).tvBetweenStarts n) atTop (𝓝 0) ↔
      0 < (a : ℝ) + b ∧ (a : ℝ) + b < 2 := by
  simp only [tvBetweenStarts_twoStateChain, tendsto_pow_atTop_nhds_zero_iff, abs_abs, abs_lt]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The worst-case distance of the two-state chain to its chosen equilibrium tends to zero
exactly when the sum of its switching probabilities is strictly between zero and two. -/
theorem tendsto_tvToStationary_twoStateChain_iff :
    Tendsto (fun n ↦ (twoStateChain a b).tvToStationary (twoStateEquilibrium a b) n)
      atTop (𝓝 0) ↔ 0 < (a : ℝ) + b ∧ (a : ℝ) + b < 2 := by
  rw [Kernel.tendsto_tvToStationary_zero_iff _
    (twoStateChain_invariant_twoStateEquilibrium a b), tendsto_tvBetweenStarts_twoStateChain_iff]

end TauCeti.Probability
