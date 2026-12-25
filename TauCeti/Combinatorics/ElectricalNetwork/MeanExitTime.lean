/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.EquilibriumHittingTime

/-!
# Two-sided bounds on mean exit times through capacities

Let `B` be a finite set of vertices of a finite electrical network that every vertex can reach, and
let `x` be a vertex. The mean hitting time formula

`cap({x}, B) * E_x τ_B = ∑ y, c y * P_y(τ_x < τ_B)`

(`TauCeti.ElectricalNetwork.ofReal_capacity_mul_meanHittingTime`) turns estimates of the equilibrium
potential `P_·(τ_x < τ_B)` into estimates of the mean time `E_x τ_B`. The potential is close to `1`
at the vertices from which the walk typically visits `x` before `B`, the valley of `x`, and close to
`0` at those from which it typically enters `B` first. The renewal bound
`TauCeti.ElectricalNetwork.hitBefore_le_capacity_div` measures both in capacities from a single
vertex:

* if `cap({y}, B) ≤ δ * cap({y}, {x})`, then `P_y(τ_x < τ_B) ≥ 1 - δ`;
* if `cap({y}, {x}) ≤ δ * cap({y}, B)`, then `P_y(τ_x < τ_B) ≤ δ`.

Summing against the weights bounds `cap({x}, B) * E_x τ_B` from below by `1 - δ` times the weight of
a set `U` of vertices of the first kind, and from above by the weight of the vertices outside `B`,
those of a set `W` of vertices of the second kind counting only with the factor `δ`. For
`U` and `W` disjoint from each other and from `B`, the product therefore differs from
`∑ y ∈ U, c y` by at most `δ * ∑ y ∈ U, c y` downwards and by at most `δ * ∑ y ∈ W, c y` plus the
weight outside `U ∪ W ∪ B` upwards. When these errors are small compared with `∑ y ∈ U, c y`, this
gives the mean exit time `E_x τ_B` as approximately `(∑ y ∈ U, c y) / cap({x}, B)`, the form in
which mean exit times of metastable chains are computed.

In the lower bound the hypothesis `0 ≤ δ` is needed: on two vertices `x` and `z` joined by a unit
edge, with `U = {x}` and `B = {z}`, the product `cap({x}, B) * E_x τ_B` is `1 = c x`.

## Main results

* `TauCeti.ElectricalNetwork.one_sub_le_hitBefore_singleton_of_capacity_le` and
  `TauCeti.ElectricalNetwork.hitBefore_singleton_le_of_capacity_le`: the two estimates of the
  equilibrium potential through capacities.
* `TauCeti.ElectricalNetwork.le_capacity_mul_meanHittingTime`: the lower bound.
* `TauCeti.ElectricalNetwork.capacity_mul_meanHittingTime_le`: the upper bound.

## References

* A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, *Metastability and low lying spectra in
  reversible Markov chains*, Comm. Math. Phys. 228 (2002), 219–255, Theorem 3.5 and its proof.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {N : ElectricalNetwork V} {B U W : Finset V} {x y : V} {δ : ℝ}

/-- If `y` can reach `B` and `cap({y}, {x}) ≤ δ * cap({y}, B)`, the walk from `y ∉ B` enters `x`
before `B` with probability at most `δ`. -/
theorem hitBefore_singleton_le_of_capacity_le (hyB : y ∉ B)
    (hy : ∃ b ∈ B, N.graph.Reachable y b)
    (h : N.capacity {y} {x} ≤ δ * N.capacity {y} B) : N.hitBefore {x} B y ≤ δ := by
  obtain ⟨b, hb, hyb⟩ := hy
  have hcap := capacity_pos_of_reachable (disjoint_singleton_left.2 hyB) (mem_singleton_self y)
    hb hyb
  refine le_of_mul_le_mul_right (le_trans ?_ h) hcap
  simpa using hitBefore_mul_capacity_le (N := N) {x} B y

/-- If `y` can reach `B` and `cap({y}, B) ≤ δ * cap({y}, {x})`, the walk from `y ∉ B` enters `x`
before `B` with probability at least `1 - δ`. -/
theorem one_sub_le_hitBefore_singleton_of_capacity_le (hyB : y ∉ B)
    (hy : ∃ b ∈ B, N.graph.Reachable y b)
    (h : N.capacity {y} B ≤ δ * N.capacity {y} {x}) : 1 - δ ≤ N.hitBefore {x} B y := by
  obtain ⟨b, hb, hyb⟩ := hy
  have hcap := capacity_pos_of_reachable (disjoint_singleton_left.2 hyB) (mem_singleton_self y)
    hb hyb
  -- The capacity to `B` is positive, so the capacity to `x` does not vanish either.
  have hcapx : 0 < N.capacity {y} {x} :=
    (capacity_nonneg _ _).lt_of_ne' fun h0 => by simp [h0] at h; exact h.not_gt hcap
  by_cases hxB : x ∈ B
  · -- Then `cap({y}, {x}) ≤ cap({y}, B) ≤ δ * cap({y}, {x})`, so `1 ≤ δ`.
    have hmono := (capacity_mono_right (N := N) (disjoint_singleton_left.2 hyB)
      (singleton_subset_iff.2 hxB)).trans h
    linarith [N.hitBefore_nonneg {x} B y, (le_mul_iff_one_le_left hcapx).1 hmono]
  have hle : N.hitBefore B {x} y ≤ δ := by
    refine le_of_mul_le_mul_right (le_trans ?_ h) hcapx
    simpa using hitBefore_mul_capacity_le (N := N) B {x} y
  have hadd := hitBefore_add_hitBefore (N := N) (A := {x}) (B := (B : Set V)) (x := y)
    (Set.disjoint_singleton_left.2 (mem_coe.not.2 hxB)) ⟨b, Or.inr hb, hyb⟩
  linarith

/-- **Lower bound on the mean exit time** (after Bovier–Eckhoff–Gayrard–Klein, Theorem 3.5).
Suppose every vertex can reach `B`, as on a connected network with `B` nonempty, and `x ∉ B`. Let
`U` be a set of vertices, for instance a valley of `x` disjoint from `B`, and let `0 ≤ δ` be such
that `cap({y}, B) ≤ δ * cap({y}, {x})` for every `y ∈ U` other than `x`. Then
`(1 - δ) * ∑ y ∈ U, c y ≤ cap({x}, B) * E_x τ_B`. -/
theorem le_capacity_mul_meanHittingTime (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b)
    (hxB : x ∉ B) (hδ : 0 ≤ δ)
    (hU : ∀ y ∈ U, y ≠ x → N.capacity {y} B ≤ δ * N.capacity {y} {x}) :
    ENNReal.ofReal ((1 - δ) * ∑ y ∈ U, N.weight y) ≤
      ENNReal.ofReal (N.capacity {x} B) * N.walk.meanHittingTime (Measure.dirac x) B := by
  rw [ofReal_capacity_mul_meanHittingTime hB x, mul_sum]
  refine ENNReal.ofReal_le_ofReal ((sum_le_sum fun y hy => ?_).trans
    (sum_le_univ_sum_of_nonneg fun y => mul_nonneg (N.weight_nonneg y) (hitBefore_nonneg _ _ y)))
  rw [mul_comm]
  rcases eq_or_ne y x with rfl | hyx
  · rw [hitBefore_eq_one_of_mem_of_notMem (Set.mem_singleton y) (mem_coe.not.2 hxB)]
    exact mul_le_mul_of_nonneg_left (by linarith) (N.weight_nonneg y)
  by_cases hyB : y ∈ B
  · -- On `B` the potential vanishes, and `c y = cap({y}, B) ≤ δ * cap({y}, {x}) ≤ δ * c y`.
    have h := (hU y hy hyx).trans (mul_le_mul_of_nonneg_left (capacity_le_sum_weight {y} {x}) hδ)
    rw [capacity_of_subset (singleton_subset_iff.2 hyB), sum_singleton] at h
    rw [hitBefore_eq_zero_of_mem (mem_coe.2 hyB)]
    linarith
  · exact mul_le_mul_of_nonneg_left
      (one_sub_le_hitBefore_singleton_of_capacity_le hyB (hB y) (hU y hy hyx))
      (N.weight_nonneg y)

/-- **Upper bound on the mean exit time** (after Bovier–Eckhoff–Gayrard–Klein, Theorem 3.5).
Suppose every vertex can reach `B`, as on a connected network with `B` nonempty. Let `W` be a set
of vertices such that `cap({y}, {x}) ≤ δ * cap({y}, B)` for every `y ∈ W`. Then
`cap({x}, B) * E_x τ_B ≤ ∑ y ∉ B ∪ W, c y + δ * ∑ y ∈ W, c y`. -/
theorem capacity_mul_meanHittingTime_le [DecidableEq V]
    (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b)
    (hW : ∀ y ∈ W, N.capacity {y} {x} ≤ δ * N.capacity {y} B) :
    ENNReal.ofReal (N.capacity {x} B) * N.walk.meanHittingTime (Measure.dirac x) B ≤
      ENNReal.ofReal (∑ y ∈ (B ∪ W)ᶜ, N.weight y + δ * ∑ y ∈ W, N.weight y) := by
  rw [ofReal_capacity_mul_meanHittingTime hB x, ← sum_compl_add_sum W, mul_sum]
  refine ENNReal.ofReal_le_ofReal (add_le_add ?_ (sum_le_sum fun y hy => ?_))
  · -- Off `W` the potential is at most `1`, and it vanishes on `B`.
    rw [← sum_subset (compl_subset_compl.2 subset_union_right) fun y hyW hy => ?_]
    · exact sum_le_sum fun y _ => mul_le_of_le_one_right (N.weight_nonneg y)
        (hitBefore_le_one _ _ y)
    · have hyB : y ∈ B := by simp_all
      rw [hitBefore_eq_zero_of_mem (mem_coe.2 hyB), mul_zero]
  · by_cases hyB : y ∈ B
    · -- On `B` the potential vanishes and `cap({y}, B) = c y`, so `0 ≤ δ * c y`.
      have h := (capacity_nonneg _ _).trans (hW y hy)
      rw [capacity_of_subset (singleton_subset_iff.2 hyB), sum_singleton] at h
      rwa [hitBefore_eq_zero_of_mem (mem_coe.2 hyB), mul_zero]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (hitBefore_singleton_le_of_capacity_le hyB (hB y) (hW y hy)) (N.weight_nonneg y)

end TauCeti.ElectricalNetwork
