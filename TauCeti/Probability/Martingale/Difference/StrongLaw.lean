/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
import Mathlib.Analysis.PSeries
import TauCeti.Probability.StochasticApproximation.Noise

/-!
# The strong law of large numbers for martingale differences

Let `w t` be square-integrable martingale differences: `w t` is `ℱ (t + 1)`-measurable and
`P[w t | ℱ t] = 0`. If almost surely the conditional second moments `P[(w t) ^ 2 | ℱ t]` are
bounded in `t`, then the averages `(∑ s < t, w s) / t` tend to `0` almost surely. The bound may
depend on the path, and the differences need not be independent or identically distributed.

The averages follow the recursion `W (t + 1) = (1 - α t) W t + α t w t` with the steps
`α t = 1 / (t + 1)`, so this is a case of the scalar noise lemma of stochastic approximation.

## Main results

* `TauCeti.ae_tendsto_sum_range_div_of_condExp_eq_zero`: the strong law for martingale differences
  with almost surely bounded conditional second moments.

## References

* J. N. Tsitsiklis, *Asynchronous stochastic approximation and Q-learning*, Mach. Learn. **16**
  (1994), 185–202, Lemma 1, for the noise lemma.
-/

public section

open Filter Finset Topology MeasureTheory

namespace TauCeti

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ m₀}

/-- **The strong law of large numbers for martingale differences.** Let `w t` be an
`ℱ (t + 1)`-measurable square-integrable martingale difference whose conditional second moments
are bounded by `B t`, with `B` almost surely bounded in `t`. Then the averages of the `w t` tend
to `0` almost surely. -/
theorem ae_tendsto_sum_range_div_of_condExp_eq_zero [IsFiniteMeasure P] {w B : ℕ → Ω → ℝ}
    (hw : ∀ t, Measurable[ℱ (t + 1)] (w t)) (hw₂ : ∀ t, MemLp (w t) 2 P)
    (hw_condExp : ∀ t, P[w t | ℱ t] =ᵐ[P] 0) (hw_sq : ∀ t, P[w t ^ 2 | ℱ t] ≤ᵐ[P] B t)
    (hB : ∀ᵐ ω ∂P, BddAbove (Set.range fun t ↦ B t ω)) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℕ ↦ (∑ s ∈ range t, w s ω) / t) atTop (𝓝 0) := by
  refine ae_tendsto_zero_noise (α := fun t _ ↦ ((t : ℝ) + 1)⁻¹) (fun _ ↦ measurable_const)
    (fun _ _ ↦ by positivity) hw hw₂ hw_condExp hw_sq hB (.of_forall fun _ ↦ fun hs ↦ ?_)
    (.of_forall fun _ ↦ ?_) fun t ω ↦ ?_
  · exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp (by simpa using hs))
  · simpa using (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
  · rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [sum_range_succ]
      push_cast
      field_simp
      ring

end TauCeti
