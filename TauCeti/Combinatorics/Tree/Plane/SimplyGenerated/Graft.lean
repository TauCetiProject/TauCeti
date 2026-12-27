/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.OffSubtree
public import TauCeti.Combinatorics.Tree.Plane.SimplyGenerated.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Grafts and simply generated plane trees

Let `x` be a vertex of a plane tree `t`, and let `ℓ` be the number of vertices of `t` that do not
extend `x`. The trees `t.graft x s` are the trees that agree with `t` off the subtree at `x`. This
file computes the probability that a simply generated tree with `n = ℓ + m` vertices is one of them,
and identifies its subtree at `x` on this event: given that the tree is a graft of `t` at `x`, when
this has positive probability, the grafted tree is a simply generated tree with `m` vertices for the
same weights. This is the spatial Markov property of simply generated trees at a vertex.

A graft of `t` at `x` has more than `ℓ` vertices, so the probability is `0` for sizes `n ≤ ℓ`
(`TauCeti.PlaneTree.simplyGeneratedLaw_range_graft_of_le`).

## Main results

* `TauCeti.PlaneTree.simplyGeneratedLaw_range_graft`: the probability of being a graft of `t` at `x`
  is `∏ w (k_u) * Z_m / Z_n`, over the vertices `u` of `t` that do not extend `x`, where `k_u` is
  the number of children of `u` and `Z` is the partition function.
* `TauCeti.PlaneTree.simplyGeneratedLaw_image_graft`: the probability that the tree is a graft
  `t.graft x s` with `s ∈ A`.
* `TauCeti.PlaneTree.cond_range_graft_simplyGeneratedLaw`: **the spatial Markov property**.

## References

* R. Abraham, J.-F. Delmas, *An introduction to Bienaymé–Galton–Watson trees and their
  local limits*, arXiv:1506.05571v3, §3.1.2, (23) and (24), p. 15, for Galton–Watson trees and a
  leaf `x`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.PlaneTree

variable {t : PlaneTree Unit} {x : List ℕ}

/-- **The probability of a set of grafts.** Let `x` be a vertex of `t`. The simply generated tree
with `n = ℓ + m` vertices is a graft of `t` at `x` with probability `∏ w (k_u) * Z_m / Z_n`, over
the `ℓ` vertices `u` of `t` that do not extend `x`. Both sides are `0` when `Z_n` is `0` or `∞`. -/
theorem simplyGeneratedLaw_range_graft (w : ℕ → ℝ≥0∞) (hx : x ∈ t.vertices) (m : ℕ) :
    simplyGeneratedLaw w ((t.degreesOffSubtree x).length + m) (Set.range (t.graft x)) =
      ((t.degreesOffSubtree x).map w).prod * partitionFunction w m /
        partitionFunction w ((t.degreesOffSubtree x).length + m) := by
  rw [simplyGeneratedLaw_apply, ← Set.image_univ, tsum_indicator_image_graft_weight w hx,
    partitionFunction_def w m]
  simp only [Set.indicator_univ]

/-- A graft of `t` at a vertex `x` has more vertices than the `ℓ` vertices of `t` that do not
extend `x`: the simply generated tree with `n ≤ ℓ` vertices is almost surely not such a graft. -/
theorem simplyGeneratedLaw_range_graft_of_le (w : ℕ → ℝ≥0∞) (hx : x ∈ t.vertices) {n : ℕ}
    (hn : n ≤ (t.degreesOffSubtree x).length) :
    simplyGeneratedLaw w n (Set.range (t.graft x)) = 0 := by
  refine measure_mono_null ?_ (ae_iff.1 (ae_size_eq_simplyGeneratedLaw w n))
  rintro _ ⟨s, rfl⟩ hs
  have := s.size_pos
  rw [size_graft hx] at hs
  omega

/-- Let `x` be a vertex of `t`. The probability that the simply generated tree with `n = ℓ + m`
vertices is a graft `t.graft x s` with `s ∈ A` is the probability that it is a graft of `t` at `x`,
times the probability that the simply generated tree with `m` vertices lies in `A`. No assumption is
made on the partition functions. -/
theorem simplyGeneratedLaw_image_graft (w : ℕ → ℝ≥0∞) (hx : x ∈ t.vertices) (m : ℕ)
    (A : Set (PlaneTree Unit)) :
    simplyGeneratedLaw w ((t.degreesOffSubtree x).length + m) (t.graft x '' A) =
      simplyGeneratedLaw w ((t.degreesOffSubtree x).length + m) (Set.range (t.graft x)) *
        simplyGeneratedLaw w m A := by
  by_cases hZ : partitionFunction w m = 0 ∨ partitionFunction w m = ∞
  · -- the law at size `m` is zero, and the grafts have total weight `0` or `∞`
    rw [(simplyGeneratedLaw_eq_zero_iff w m).2 hZ, _root_.zero_apply, mul_zero]
    refine measure_mono_null (Set.image_subset_range _ _) ?_
    rw [simplyGeneratedLaw_range_graft w hx]
    obtain h0 | h0 := eq_or_ne (((t.degreesOffSubtree x).map w).prod * partitionFunction w m) 0
    · rw [h0, ENNReal.zero_div]
    · -- the total weight `∞` is not normalized, since probabilities are finite
      have hfin := measure_ne_top (simplyGeneratedLaw w ((t.degreesOffSubtree x).length + m))
        (Set.range (t.graft x))
      rw [simplyGeneratedLaw_range_graft w hx, hZ.resolve_left (right_ne_zero_of_mul h0),
        ENNReal.mul_top (left_ne_zero_of_mul h0), ENNReal.top_div] at hfin
      rw [hZ.resolve_left (right_ne_zero_of_mul h0), ENNReal.mul_top (left_ne_zero_of_mul h0),
        ENNReal.top_div]
      split_ifs at hfin ⊢ with h
      · rfl
      · exact absurd rfl hfin
  · rw [not_or] at hZ
    rw [simplyGeneratedLaw_apply, simplyGeneratedLaw_apply w m,
      tsum_indicator_image_graft_weight w hx, simplyGeneratedLaw_range_graft w hx,
      ← ENNReal.mul_div_right_comm, mul_assoc, ENNReal.mul_div_cancel hZ.1 hZ.2]

/-- **The spatial Markov property of simply generated trees.** Let `x` be a vertex of `t`, and let
`ℓ` be the number of vertices of `t` that do not extend `x`. Given that the simply generated tree
with `ℓ + m` vertices is a graft of `t` at `x`, an event assumed to have positive probability, the
grafted tree is the simply generated tree with `m` vertices for the same weights. -/
theorem cond_range_graft_simplyGeneratedLaw {w : ℕ → ℝ≥0∞} (hx : x ∈ t.vertices) {m : ℕ}
    (h : simplyGeneratedLaw w ((t.degreesOffSubtree x).length + m)
      (Set.range (t.graft x)) ≠ 0) :
    (simplyGeneratedLaw w ((t.degreesOffSubtree x).length + m))[|Set.range (t.graft x)] =
      (simplyGeneratedLaw w m).map (t.graft x) := by
  ext B hB
  rw [cond_apply .of_discrete, Measure.map_apply measurable_from_top hB, Set.inter_comm,
    ← Set.image_preimage_eq_inter_range, simplyGeneratedLaw_image_graft w hx,
    ENNReal.inv_mul_cancel_left h (measure_ne_top _ _)]

end TauCeti.PlaneTree
