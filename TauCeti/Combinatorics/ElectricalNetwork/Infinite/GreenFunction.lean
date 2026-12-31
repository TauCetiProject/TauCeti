/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Infinite.Transience

/-!
# The Green function of an infinite network

Let `N` be a preconnected network with finite weights (the conductances at every vertex are
summable) and infinitely many vertices; a vertex may have infinitely many neighbours. The expected
number of visits to `x` of the walk started at `a` is `c x * R * P_x(τ_a < ∞)`, where `c x` is the
weight of `x`, `R` the resistance from `a` to infinity and `τ_a` the first time, counting time
zero, at which the walk is at `a`. For `x = a` it is `c a * R`. All values are in `[0, ∞]`, and
the walk may be recurrent.

## Main results

* `TauCeti.ElectricalNetwork.tsum_pow_walk_apply_singleton_self`: the expected number of visits to
  the starting vertex.
* `TauCeti.ElectricalNetwork.tsum_pow_walk_apply_singleton`: the expected number of visits to any
  vertex.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, CUP, 2016, Theorem 2.3 and
  Proposition 2.12.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [MeasurableSpace V] [DiscreteMeasurableSpace V] [Infinite V]
  {N : ElectricalNetwork V}

/-- **The Green function on the diagonal.** On a preconnected network with finite weights and
infinitely many vertices, the walk started at `a` visits `a` an expected number `c a * R` of times,
counting time zero, where `c a` is the weight of `a` and `R` its resistance to infinity. -/
theorem tsum_pow_walk_apply_singleton_self (hsum : ∀ x, Summable (N.cond x))
    (hN : N.graph.Preconnected) (a : V) :
    ∑' n, (N.walk ^ n) a {a} = ENNReal.ofReal (N.weight a) * N.resistanceToInfty a := by
  rw [Kernel.tsum_pow_apply_singleton_self, ← prob_compl_eq_one_sub
    (measurableSet_hittingAfter_coord_ne_top (measurableSet_singleton a) 1)]
  simp only [Set.compl_ofPred, not_not,
    markovChainLaw_dirac_hittingAfter_one_eq_top_eq_weight_mul_resistanceToInfty_inv hsum hN a,
    inv_inv]

/-- **The Green function** (Lyons–Peres, Proposition 2.12). On a preconnected network with finite
weights and infinitely many vertices, the walk started at `a` visits `x` an expected number
`c x * R * P_x(τ_a < ∞)` of times, counting time zero, where `c x` is the weight of `x`, `R` the
resistance from `a` to infinity and `P_x(τ_a < ∞)` the probability that the walk started at `x` is
ever at `a`. -/
theorem tsum_pow_walk_apply_singleton (hsum : ∀ x, Summable (N.cond x))
    (hN : N.graph.Preconnected) (a x : V) :
    ∑' n, (N.walk ^ n) a {x} = ENNReal.ofReal (N.weight x) * N.resistanceToInfty a *
      markovChainLaw (Measure.dirac x) N.walk {ω | Function.hittingAfter ω {a} 0 ≠ ⊤} := by
  have := N.isIrreducible_walk hN fun x => (hsum x).tsum_ofReal_ne_top
  have := Kernel.countable_of_isIrreducible_count (κ := N.walk)
  have hw : ENNReal.ofReal (N.weight a) ≠ 0 := (ENNReal.ofReal_pos.2
    (N.weight_pos_of_preconnected hN a (hsum a))).ne'
  -- By reversibility, `c a * G(a, x) = c x * G(x, a)`.
  have hrev : ENNReal.ofReal (N.weight a) * ∑' n, (N.walk ^ n) a {x} =
      ENNReal.ofReal (N.weight x) * ∑' n, (N.walk ^ n) x {a} := by
    simp_rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun n => ?_
    simpa [withDensity_apply _ (measurableSet_singleton _), lintegral_singleton] using
      Kernel.isReversible_iff_singleton.1 ((N.isReversible_walk_withDensity_weight hsum).pow n) a x
  -- The walk from `x` first has to reach `a`.
  have hhit := N.walk.tsum_pow_comp_apply_singleton (Measure.dirac x) a
  simp_rw [Measure.dirac_bind (Kernel.measurable _)] at hhit
  rw [← ENNReal.mul_right_inj hw ENNReal.ofReal_ne_top, hrev, hhit,
    tsum_pow_walk_apply_singleton_self hsum hN a]
  ring

end TauCeti.ElectricalNetwork
