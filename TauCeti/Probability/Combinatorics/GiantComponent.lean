/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Connectivity.LargeComponents
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.SimpleGraph
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The giant component of a random graph from a gap in the component sizes

Let `μ` be the law of a random graph on a finite vertex set, and let `Z` be the number of vertices
in components with at least `κ` vertices. Suppose that no component has between `κ` and `β`
vertices, and that `Z` is within `r` of a number `x` with `r ≤ x` and `x + r ≤ 2 β`. Then there is
exactly one component with at least `κ` vertices: there is one because `Z > 0`, and two would have
more than `2 β > Z` vertices together. This component is the largest one, and it has `Z` vertices.
So the probability that a random graph fails to have a unique component with at least `κ` vertices,
of size within `r` of `x`, is at most the sum of the probabilities that there is a component of
intermediate size and that `Z` deviates from `x` by at least `r`.

For a random graph on `n` vertices whose giant component has about `ζ n` vertices, the relevant
scales are `x = ζ n` with `ζ > 0`, `r = n ^ a` with `a < 1`, and `β = α n` with `ζ / 2 < α`. They
satisfy the two conditions for all large `n`, whatever the laws and the thresholds `κ` are.

## Main results

* `MeasureTheory.Measure.measureReal_not_exists_giant_component_le`: the bound for the law of a
  random graph.
* `TauCeti.RandomGraph.eventually_measureReal_not_exists_giant_component_le`: the bound at the
  scales `ζ n`, `n ^ a` and `α n`, for all large `n`.

The statement for one graph is
`SimpleGraph.exists_forall_le_componentSize_iff_reachable_and_abs_sub_lt`.

## References

* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Cambridge University Press
  (2017), Lemma 4.14 and the proof of Theorem 4.8.
-/

public section

open Filter Finset MeasureTheory

namespace MeasureTheory.Measure

/-- **The giant component of a random graph.** Let `r ≤ x` and `x + r ≤ 2 β`. A random graph has
exactly one component with at least `κ` vertices, which is a largest component and has size within
`r` of `x`, except with at most the probability that some component has between `κ` and `β` vertices
plus the probability that the number of vertices in components with at least `κ` vertices differs
from `x` by at least `r`. -/
theorem measureReal_not_exists_giant_component_le {V : Type*} [Fintype V]
    (μ : Measure (SimpleGraph V)) [IsFiniteMeasure μ] (κ : ℝ) {β x r : ℝ} (hrx : r ≤ x)
    (hxr : x + r ≤ 2 * β) :
    μ.real {G | ¬ ∃ v, (∀ w, κ ≤ (G.componentSize w : ℝ) ↔ G.Reachable v w) ∧
        (∀ w, G.componentSize w ≤ G.componentSize v) ∧ |(G.componentSize v : ℝ) - x| < r} ≤
      μ.real {G | ∃ v, (G.componentSize v : ℝ) ∈ Set.Icc κ β} +
        μ.real {G | r ≤ |(#{v | κ ≤ (G.componentSize v : ℝ)} : ℝ) - x|} := by
  refine (measureReal_mono fun G hG ↦ ?_).trans (measureReal_union_le _ _)
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at h
  exact hG (SimpleGraph.exists_forall_le_componentSize_iff_reachable_and_abs_sub_lt hrx hxr h.1 h.2)

end MeasureTheory.Measure

namespace TauCeti.RandomGraph

/-- **The giant component at the scale `n`.** Let `ζ > 0`, `ζ / 2 < α` and `a < 1`. For all large
`n`, a random graph on `n` vertices, of any law `μ n`, has exactly one component with at least `κ n`
vertices, which is a largest component and has size within `n ^ a` of `ζ n`, except with at most the
probability that some component has between `κ n` and `α n` vertices plus the probability that the
number of vertices in components with at least `κ n` vertices differs from `ζ n` by at least
`n ^ a`. -/
theorem eventually_measureReal_not_exists_giant_component_le
    (μ : ∀ n, Measure (SimpleGraph (Fin n))) [∀ n, IsFiniteMeasure (μ n)] (κ : ℕ → ℝ)
    {ζ α a : ℝ} (hζ : 0 < ζ) (hα : ζ / 2 < α) (ha : a < 1) :
    ∀ᶠ n : ℕ in atTop,
      (μ n).real {G | ¬ ∃ v, (∀ w, κ n ≤ (G.componentSize w : ℝ) ↔ G.Reachable v w) ∧
          (∀ w, G.componentSize w ≤ G.componentSize v) ∧
            |(G.componentSize v : ℝ) - ζ * n| < (n : ℝ) ^ a} ≤
        (μ n).real {G | ∃ v, (G.componentSize v : ℝ) ∈ Set.Icc (κ n) (α * n)} +
          (μ n).real {G | (n : ℝ) ^ a ≤ |(#{v | κ n ≤ (G.componentSize v : ℝ)} : ℝ) - ζ * n|} := by
  have hsmall : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ a ≤ min ζ (2 * α - ζ) * n := by
    have h := ((isLittleO_rpow_rpow_atTop ha).comp_tendsto tendsto_natCast_atTop_atTop).def
      (lt_min hζ (by linarith : 0 < 2 * α - ζ))
    filter_upwards [h] with n hn
    simpa [abs_of_nonneg (Real.rpow_nonneg n.cast_nonneg a)] using hn
  filter_upwards [hsmall] with n hn
  have h₁ := mul_le_mul_of_nonneg_right (min_le_left ζ (2 * α - ζ)) (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right ζ (2 * α - ζ)) (Nat.cast_nonneg (α := ℝ) n)
  exact (μ n).measureReal_not_exists_giant_component_le (κ n) (hn.trans h₁) (by linarith)

end TauCeti.RandomGraph
