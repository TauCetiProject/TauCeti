/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EscapeProbability
public import TauCeti.Probability.MarkovChain.MeanHittingTime.Basic
import TauCeti.Combinatorics.ElectricalNetwork.Capacity
import TauCeti.Combinatorics.ElectricalNetwork.HittingTime

/-!
# Metastable points of a network and the mean time to reach them

A set `M` of vertices of a finite electrical network is a set of **metastable points** for the
random walk if `M` is reached easily from every vertex outside it, while transitions between two
points of `M` are rare: from `z ∉ M` the walk enters `M` before it returns to `z` with probability
at least `b`, and from `x ∈ M` it enters another point `y ∈ M` before it returns to `x` with
probability at most `1 / a`, where the ratio of `1 / a` to `b` is at most a small number `ε`.

The first condition alone bounds the mean time to reach `M` from every vertex by `|V \ M| / b`. If
every vertex can reach `M`, then

`E_z τ_M = ∑ y ∉ M, P_z(τ_y < τ_M) / P_y(τ_M < τ_y⁺)`,

where `τ_y⁺` is the first time after time zero at which the walk is at `y`. Every probability in the
numerators is at most `1`, which gives the bound. The formula is the expression of the mean hitting
times through the Green function
(`TauCeti.ElectricalNetwork.toReal_meanHittingTime_walk_eq_sum_dirichletGreen`), with the Green
function written through capacities. The related formula
`TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum_hitBefore_div_capacity` sums over the
starting points of `P_·(τ_z < τ_M)` instead. No connectedness is assumed.

## Main definitions

* `TauCeti.ElectricalNetwork.IsMetastableSet`: sets of metastable points with constants `ε`, `a`
  and `b`.

## Main results

* `TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum_hitBefore_div`: the mean hitting time as
  the sum of the quotients.
* `TauCeti.ElectricalNetwork.meanHittingTime_le_card_div`: if every escape probability to `M` is at
  least `b > 0`, the mean hitting time of `M` is at most `|V \ M| / b`, and
  `TauCeti.ElectricalNetwork.IsMetastableSet.meanHittingTime_le`: this holds for metastable points.

## References

* A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, *Metastability and low lying spectra in
  reversible Markov chains*, Comm. Math. Phys. 228 (2002), 219–255; arXiv:math/0007160v1,
  Definition 1.1, where the first condition is asked at every vertex, and Corollary 3.4, where the
  bound is `3 |Γ| / b` with the set `Γ` of all vertices, for the hitting time counted from time one.
-/

public section

open MeasureTheory ProbabilityTheory Finset

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {N : ElectricalNetwork V} {M : Finset V} {ε a b : ℝ}

omit [DecidableEq V] in
/-- A set `M` of **metastable points** with constants `a`, `b` and ratio `ε`: from every vertex
outside `M` the walk enters `M` before it returns with probability at least `b`, between distinct
points of `M` the escape probability is at most `1 / a`, and `1 / a ≤ ε b`. A family of networks is
metastable if its members satisfy this with ratios `ε` that tend to `0`. -/
structure IsMetastableSet (N : ElectricalNetwork V) (M : Finset V) (ε a b : ℝ) : Prop where
  /-- The constant `a` is positive. -/
  a_pos : 0 < a
  /-- The constant `b` is positive. -/
  b_pos : 0 < b
  /-- The constant `b` is at most `1`, as a lower bound on probabilities. -/
  b_le_one : b ≤ 1
  /-- The ratio of the two scales is at most `ε`. -/
  ratio : a⁻¹ ≤ ε * b
  /-- From every vertex outside `M` the walk enters `M` before it returns with probability at least
  `b`. -/
  recurrence : ∀ z ∉ M, b ≤ N.escapeProb {z} M z
  /-- From a point of `M` the walk enters another given point of `M` before it returns with
  probability at most `1 / a`. -/
  rare : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → N.escapeProb {x} {y} x ≤ a⁻¹

/-- **The mean hitting time through escape probabilities.** If every vertex can reach `M`, then
`E_z τ_M = ∑ y ∉ M, P_z(τ_y < τ_M) / P_y(τ_M < τ_y⁺)` for every vertex `z`. For `z ∈ M` both sides
are `0`. -/
theorem meanHittingTime_walk_eq_sum_hitBefore_div (hM : ∀ v, ∃ b ∈ M, N.graph.Reachable v b)
    (z : V) :
    N.walk.meanHittingTime (Measure.dirac z) (M : Set V) =
      ENNReal.ofReal (∑ y ∈ Mᶜ, N.hitBefore {y} M z / N.escapeProb {y} M y) := by
  by_cases hz : z ∈ M
  · rw [Kernel.meanHittingTime_dirac_of_mem M.measurableSet (mem_coe.2 hz),
      sum_eq_zero fun y _ => by rw [hitBefore_eq_zero_of_mem (mem_coe.2 hz), zero_div],
      ENNReal.ofReal_zero]
  rw [← ENNReal.ofReal_toReal (N.meanHittingTime_walk_ne_top_of_forall_reachable hM z)]
  refine congrArg _ ((N.toReal_meanHittingTime_walk_eq_sum_dirichletGreen hM ⟨z, hz⟩).trans ?_)
  rw [sum_subtype (Mᶜ : Finset V) (p := (· ∉ M)) (fun _ => mem_compl)
    fun y => N.hitBefore {y} M z / N.escapeProb {y} M y]
  refine sum_congr rfl fun y _ => ?_
  -- `g_M z y = P_z(τ_y < τ_M) / cap({y}, M)`, and `cap({y}, M) = c y * P_y(τ_M < τ_y⁺)`.
  obtain ⟨b, hb, hyb⟩ := hM y
  have hcap := capacity_pos_of_reachable (disjoint_singleton_left.2 y.property)
    (mem_singleton_self (y : V)) hb hyb
  rw [capacity_singleton_left] at hcap
  rw [dirichletGreen_apply_comm, dirichletGreen_apply hM, capacity_singleton_left,
    div_mul_eq_mul_div, mul_comm (N.weight y), mul_div_mul_right _ _ (left_ne_zero_of_mul hcap.ne')]

/-- **Metastable points are reached fast**: if `b > 0` and from every vertex `y ∉ M` the walk enters
`M` before it returns to `y` with probability at least `b`, then from every vertex the mean hitting
time of `M` is at most `|V \ M| / b`. -/
theorem meanHittingTime_le_card_div (hb : 0 < b) (hM : ∀ y ∉ M, b ≤ N.escapeProb {y} M y) (z : V) :
    N.walk.meanHittingTime (Measure.dirac z) (M : Set V) ≤ ENNReal.ofReal (#(Mᶜ) / b) := by
  have hreach (v : V) : ∃ m ∈ M, N.graph.Reachable v m := by
    by_cases hv : v ∈ M
    · exact ⟨v, hv, .rfl⟩
    · exact exists_reachable_of_escapeProb_pos (hb.trans_le (hM v hv))
  refine (meanHittingTime_walk_eq_sum_hitBefore_div hreach z).trans_le
    (ENNReal.ofReal_le_ofReal ?_)
  rw [div_eq_mul_inv, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun y hy => ?_
  rw [← one_div]
  gcongr
  · exact hitBefore_le_one _ _ _
  · exact hM y (by simpa using hy)

omit [DecidableEq V] in
/-- Metastable points with ratio `ε` are metastable points with every larger ratio. -/
theorem IsMetastableSet.mono (h : N.IsMetastableSet M ε a b) {ε' : ℝ} (hε : ε ≤ ε') :
    N.IsMetastableSet M ε' a b :=
  { h with ratio := h.ratio.trans (mul_le_mul_of_nonneg_right hε h.b_pos.le) }

/-- The mean hitting time of a set `M` of metastable points is at most `|V \ M| / b`. -/
theorem IsMetastableSet.meanHittingTime_le (h : N.IsMetastableSet M ε a b) (z : V) :
    N.walk.meanHittingTime (Measure.dirac z) (M : Set V) ≤ ENNReal.ofReal (#(Mᶜ) / b) :=
  meanHittingTime_le_card_div h.b_pos h.recurrence z

end TauCeti.ElectricalNetwork
