/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Capacity
public import TauCeti.Combinatorics.ElectricalNetwork.CommuteTime
import TauCeti.Combinatorics.ElectricalNetwork.HittingTime

/-!
# Mean hitting times through capacities

Let `A` and `B` be disjoint finite sets of vertices of a finite electrical network such that every
vertex can reach `B`. Started from the equilibrium measure `ν_{A,B}` on `A`, which gives `x ∈ A` the
mass `c x * P_x(τ_B < τ_A⁺) / cap(A, B)`, the random walk hits `B` in mean time

`E_{ν_{A,B}} τ_B = (∑ y, c y * h y) / cap(A, B)`,

where `c y` is the weight of `y` and `h = P_·(τ_A < τ_B)` is the equilibrium potential. For a single
starting vertex `x ∉ B` the equilibrium measure is the point mass at `x`, so

`E_x τ_B = (∑ y, c y * P_y(τ_x < τ_B)) / cap({x}, B)`,

and for `x ∈ B` both sides are `0`. This expresses a mean hitting time through one capacity and one
equilibrium potential, both of which have variational descriptions or bounds, and it is how mean
exit times of metastable chains are estimated. When `B = {z}` as well, the normalized potential
`P_y(τ_x < τ_z) / cap({x}, {z})` is the voltage of a unit current from `x` to `z`
(`TauCeti.ElectricalNetwork.hitBefore_singleton_div_capacity`) and the formula is the hitting time
identity `TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum`.

A second formula for a single starting vertex sums over the vertices that the walk visits:

`E_x τ_B = ∑ y ∉ B, P_x(τ_y < τ_B) / P_y(τ_B < τ_y⁺)`,

where `τ_y⁺` is the first time after time zero at which the walk is at `y`. It is the expression of
the mean hitting times through the Green function
(`TauCeti.ElectricalNetwork.toReal_meanHittingTime_walk_eq_sum_dirichletGreen`), with the Green
function written through capacities.

The proof of the first formula is Green's identity for the Laplacian `L` of the network. The mean
hitting times `u y = E_y τ_B` vanish on `B` and satisfy `(L u) y = c y` outside `B`, while `h`
vanishes on `B`, is harmonic outside `A ∪ B`, and has `(L h) x = c x * P_x(τ_B < τ_A⁺)` on `A`.
Hence

`∑ y, c y * h y = ⟪h, L u⟫ = ⟪u, L h⟫ = ∑ x ∈ A, c x * P_x(τ_B < τ_A⁺) * u x`,

and dividing by the capacity gives the formula.

The sets must be disjoint: on the unit edge between `0` and `1`, with `A = {0, 1}` and `B = {1}`,
the equilibrium measure is the point mass at `1`, which hits `B` at time zero, while the right side
is `1`. Some reachability of `B` is needed too: when `A` meets a component that does not meet `B`,
the escape probabilities on that component vanish while the equilibrium potential is `1` there.

## Main results

* `TauCeti.ElectricalNetwork.sum_weight_mul_escapeProb_mul_toReal_meanHittingTime`: the formula
  before normalization, `∑ x ∈ A, c x * P_x(τ_B < τ_A⁺) * E_x τ_B = ∑ y, c y * P_y(τ_A < τ_B)`.
* `TauCeti.ElectricalNetwork.meanHittingTime_equilibriumMeasure`: **the mean hitting time formula**
  from the equilibrium measure.
* `TauCeti.ElectricalNetwork.meanHittingTime_equilibriumMeasure_of_union_eq_univ`: if `A ∪ B` is
  every vertex, the mean hitting time is the weight of `A` over the capacity.
* `TauCeti.ElectricalNetwork.capacity_mul_toReal_meanHittingTime`,
  `TauCeti.ElectricalNetwork.ofReal_capacity_mul_meanHittingTime` and
  `TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum_hitBefore_div_capacity`: the formula for a
  single starting vertex.
* `TauCeti.ElectricalNetwork.meanHittingTime_walk_eq_sum_hitBefore_div`: the mean hitting time from
  a vertex as a sum of quotients of hitting and escape probabilities.

## References

* A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, *Metastability and low lying spectra in
  reversible Markov chains*, Comm. Math. Phys. 228 (2002), 219–255, (3.26).
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {N : ElectricalNetwork V} {A B : Finset V}

/-- **The mean hitting time formula before normalization.** For disjoint `A` and `B` such that every
vertex can reach `B`, the mean hitting times of `B` from the vertices of `A`, weighted by
`c x * P_x(τ_B < τ_A⁺)`, add up to `∑ y, c y * P_y(τ_A < τ_B)`. -/
theorem sum_weight_mul_escapeProb_mul_toReal_meanHittingTime (hAB : Disjoint A B)
    (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) :
    ∑ x ∈ A, N.weight x * N.escapeProb A B x *
        (N.walk.meanHittingTime (Measure.dirac x) B).toReal =
      ∑ y, N.weight y * N.hitBefore A B y := by
  classical
  set u : V → ℝ := fun x => (N.walk.meanHittingTime (Measure.dirac x) B).toReal
  have huB (b : V) (hb : b ∈ B) : u b = 0 := by
    simp [u, Kernel.meanHittingTime_dirac_of_mem B.measurableSet (mem_coe.2 hb)]
  calc ∑ x ∈ A, N.weight x * N.escapeProb A B x * u x
      = u ⬝ᵥ (N.laplacian *ᵥ N.hitBefore A B) := by
        simp_rw [dotProduct_laplacian_mulVec_hitBefore hAB huB, mul_comm]
    _ = N.hitBefore A B ⬝ᵥ (N.laplacian *ᵥ u) := N.isSymm_laplacian.dotProduct_mulVec_comm
    _ = ∑ y, N.weight y * N.hitBefore A B y := sum_congr rfl fun y _ => ?_
  -- On `B` the equilibrium potential vanishes, and off `B` the Laplacian of `u` is the weight.
  by_cases hy : y ∈ (B : Set V)
  · rw [hitBefore_eq_zero_of_mem hy, zero_mul, mul_zero]
  · rw [laplacian_mulVec_apply, N.sum_cond_mul_toReal_meanHittingTime_sub_eq_weight hy
      (N.meanHittingTime_walk_ne_top_of_forall_reachable hB y), mul_comm]

/-- **The mean hitting time formula.** For disjoint `A` and `B` such that every vertex can reach
`B`, as on a connected network with `B` nonempty, the walk started from the equilibrium measure on
`A` hits `B` in mean time `(∑ y, c y * P_y(τ_A < τ_B)) / cap(A, B)`. For `A` empty both sides are
`0`. -/
theorem meanHittingTime_equilibriumMeasure (hAB : Disjoint A B)
    (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) :
    N.walk.meanHittingTime (N.equilibriumMeasure A B) B =
      ENNReal.ofReal ((∑ y, N.weight y * N.hitBefore A B y) / N.capacity A B) := by
  have hmass (x : V) : 0 ≤ N.weight x * N.escapeProb A B x / N.capacity A B :=
    div_nonneg (mul_nonneg (N.weight_nonneg x) (escapeProb_nonneg _ _ x)) (capacity_nonneg A B)
  rw [Kernel.meanHittingTime_eq_sum, ← sum_subset (subset_univ A) fun x _ hx => by
      rw [equilibriumMeasure_singleton_of_notMem hx, zero_mul],
    ← sum_weight_mul_escapeProb_mul_toReal_meanHittingTime hAB hB, sum_div,
    ENNReal.ofReal_sum_of_nonneg fun x _ => by
      rw [mul_div_right_comm]
      exact mul_nonneg (hmass x) ENNReal.toReal_nonneg]
  refine sum_congr rfl fun x hx => ?_
  rw [equilibriumMeasure_singleton_of_mem hx, mul_div_right_comm _ (ENNReal.toReal _),
    ENNReal.ofReal_mul (hmass x),
    ENNReal.ofReal_toReal (N.meanHittingTime_walk_ne_top_of_forall_reachable hB x)]

/-- If every vertex can reach `B` and the disjoint sets `A` and `B` cover all the vertices, the walk
started from the equilibrium measure on `A` hits `B` in mean time
`(∑ x ∈ A, c x) / cap(A, B)`. -/
theorem meanHittingTime_equilibriumMeasure_of_union_eq_univ [DecidableEq V] (hAB : Disjoint A B)
    (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (hcover : A ∪ B = univ) :
    N.walk.meanHittingTime (N.equilibriumMeasure A B) B =
      ENNReal.ofReal ((∑ x ∈ A, N.weight x) / N.capacity A B) := by
  rw [meanHittingTime_equilibriumMeasure hAB hB, ← hcover, sum_union hAB,
    sum_congr rfl fun x hx => by
      rw [hitBefore_eq_one_of_mem_of_disjoint (disjoint_coe.2 hAB) (mem_coe.2 hx), mul_one],
    sum_eq_zero (s := B) fun x hx => by rw [hitBefore_eq_zero_of_mem (mem_coe.2 hx), mul_zero],
    add_zero]

/-- **The mean hitting time formula from a vertex, before division.** If every vertex can reach `B`,
then `cap({x}, B) * E_x τ_B = ∑ y, c y * P_y(τ_x < τ_B)` for every vertex `x`. For `x ∈ B` both
sides are `0`. -/
theorem capacity_mul_toReal_meanHittingTime (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (x : V) :
    N.capacity {x} B * (N.walk.meanHittingTime (Measure.dirac x) B).toReal =
      ∑ y, N.weight y * N.hitBefore {x} B y := by
  by_cases hx : x ∈ B
  · -- The walk cannot enter `{x} ⊆ B` strictly before `B`, and from `x` it is in `B` at time zero.
    simp [hitBefore_eq_zero_of_subset (Set.singleton_subset_iff.2 (mem_coe.2 hx)),
      Kernel.meanHittingTime_dirac_of_mem B.measurableSet (mem_coe.2 hx)]
  · simpa [capacity_singleton_left] using
      sum_weight_mul_escapeProb_mul_toReal_meanHittingTime (disjoint_singleton_left.2 hx) hB

/-- **The mean hitting time formula from a vertex, before division**, in `[0, ∞]`. If every vertex
can reach `B`, then `cap({x}, B) * E_x τ_B = ∑ y, c y * P_y(τ_x < τ_B)` for every vertex `x`. -/
theorem ofReal_capacity_mul_meanHittingTime (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (x : V) :
    ENNReal.ofReal (N.capacity {x} B) * N.walk.meanHittingTime (Measure.dirac x) B =
      ENNReal.ofReal (∑ y, N.weight y * N.hitBefore {x} B y) := by
  rw [← capacity_mul_toReal_meanHittingTime hB x, ENNReal.ofReal_mul (capacity_nonneg _ _),
    ENNReal.ofReal_toReal (N.meanHittingTime_walk_ne_top_of_forall_reachable hB x)]

/-- **The mean hitting time formula from a vertex** (Bovier–Eckhoff–Gayrard–Klein, (3.26)). If every
vertex can reach `B`, as on a connected network with `B` nonempty, the walk started at `x` hits `B`
in mean time `(∑ y, c y * P_y(τ_x < τ_B)) / cap({x}, B)`. For `x ∈ B` both sides are `0`. -/
theorem meanHittingTime_walk_eq_sum_hitBefore_div_capacity
    (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (x : V) :
    N.walk.meanHittingTime (Measure.dirac x) B =
      ENNReal.ofReal ((∑ y, N.weight y * N.hitBefore {x} B y) / N.capacity {x} B) := by
  by_cases hx : x ∈ B
  · simp [← capacity_mul_toReal_meanHittingTime hB x,
      Kernel.meanHittingTime_dirac_of_mem B.measurableSet (mem_coe.2 hx)]
  obtain ⟨b, hb, hxb⟩ := hB x
  have hxB : Disjoint {x} B := disjoint_singleton_left.2 hx
  have hcap := capacity_pos_of_reachable hxB (mem_singleton_self x) hb hxb
  rw [← equilibriumMeasure_singleton_left hcap.ne', meanHittingTime_equilibriumMeasure hxB hB,
    coe_singleton]

/-- **The mean hitting time through escape probabilities.** If every vertex can reach `B`, then
`E_x τ_B = ∑ y ∉ B, P_x(τ_y < τ_B) / P_y(τ_B < τ_y⁺)` for every vertex `x`. For `x ∈ B` both sides
are `0`. -/
theorem meanHittingTime_walk_eq_sum_hitBefore_div [DecidableEq V]
    (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (x : V) :
    N.walk.meanHittingTime (Measure.dirac x) B =
      ENNReal.ofReal (∑ y ∈ Bᶜ, N.hitBefore {y} B x / N.escapeProb {y} B y) := by
  by_cases hx : x ∈ B
  · rw [Kernel.meanHittingTime_dirac_of_mem B.measurableSet (mem_coe.2 hx),
      sum_eq_zero fun y _ => by rw [hitBefore_eq_zero_of_mem (mem_coe.2 hx), zero_div],
      ENNReal.ofReal_zero]
  rw [← ENNReal.ofReal_toReal (N.meanHittingTime_walk_ne_top_of_forall_reachable hB x)]
  refine congrArg _ ((N.toReal_meanHittingTime_walk_eq_sum_dirichletGreen hB ⟨x, hx⟩).trans ?_)
  rw [sum_subtype (Bᶜ : Finset V) (p := (· ∉ B)) (fun _ => mem_compl)
    fun y => N.hitBefore {y} B x / N.escapeProb {y} B y]
  refine sum_congr rfl fun y _ => ?_
  -- `g_B x y = P_x(τ_y < τ_B) / cap({y}, B)`, and `cap({y}, B) = c y * P_y(τ_B < τ_y⁺)`.
  obtain ⟨b, hb, hyb⟩ := hB y
  have hcap := capacity_pos_of_reachable (disjoint_singleton_left.2 y.property)
    (mem_singleton_self (y : V)) hb hyb
  rw [capacity_singleton_left] at hcap
  rw [dirichletGreen_apply_comm, dirichletGreen_apply hB, capacity_singleton_left,
    div_mul_eq_mul_div, mul_comm (N.weight y), mul_div_mul_right _ _ (left_ne_zero_of_mul hcap.ne')]

end TauCeti.ElectricalNetwork
