/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Capacity

/-!
# The renewal bound for hitting probabilities

For the random walk on a finite electrical network, the probability `h_{A,B}(y) = P_y(τ_A < τ_B)` of
entering a set `A` before a set `B` from a vertex `y` is at most the ratio `cap({y}, A) / cap({y},
B)` of capacities whenever `cap({y}, B) > 0`. The probabilistic argument is a renewal at the returns
to `y`: the walk enters `A` before `B` only if it enters `A` before returning to `y` on some
excursion, and it makes a new excursion only if the last one did not enter `B`.

The proof here compares functions instead. Let `y` lie outside `A` and `B`; the other cases are
immediate. The function `h_{A,B}` is at most
`(1 - h_{{y},A}) + h_{A,B}(y) h_{{y},B}`, since this holds on `A`, on `B` and, with equality, at
`y`, and all three hitting probabilities are harmonic elsewhere. As `h_{A,B}` is harmonic at `y`,
the bound at the neighbours of `y` gives `h_{A,B}(y) cap({y}, B) ≤ cap({y}, A)`. This form needs no
connectedness.

## Main results

* `TauCeti.ElectricalNetwork.hitBefore_mul_capacity_le`:
  `h_{A,B}(y) * cap({y}, B) ≤ cap({y}, A)`, on every finite network.
* `TauCeti.ElectricalNetwork.hitBefore_le_capacity_div_of_capacity_pos` and
  `TauCeti.ElectricalNetwork.hitBefore_le_capacity_div`: **the renewal bound**
  `h_{A,B}(y) ≤ cap({y}, A) / cap({y}, B)`, if the denominator is positive, and in particular on a
  preconnected network for nonempty `B`.

## References

* A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, *Metastability and low lying spectra in
  reversible Markov chains*, Comm. Math. Phys. 228 (2002), 219–255; arXiv:math/0007160v1,
  Corollary 2.3 at `u = 0` and (2.14).
-/

public section

open Finset

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {N : ElectricalNetwork V} {A B : Finset V} {y : V}

/-- The comparison behind the renewal bound: `h_{A,B} ≤ (1 - h_{{y},A}) + h_{A,B}(y) h_{{y},B}` at
every vertex `z` connected to `y`. -/
private theorem hitBefore_le_add (A B : Finset V) {z : V} (hz : N.graph.Reachable z y) :
    N.hitBefore A B z ≤
      1 - N.hitBefore {y} A z + N.hitBefore A B y * N.hitBefore {y} B z := by
  -- The difference of the two sides is harmonic off `{y} ∪ A ∪ B` and nonpositive on this set.
  let f : V → ℝ := N.hitBefore A B + N.hitBefore {y} A + (-N.hitBefore A B y) • N.hitBefore {y} B
  obtain ⟨b, hb, -, hle⟩ := N.exists_mem_le_of_harmonicAt (f := f) (B := {y} ∪ (A ∪ B)) z
    ⟨y, .inl rfl, hz⟩ fun v _ hv => by
      simp only [Set.mem_union, not_or] at hv
      exact ((harmonicAt_hitBefore hv.2.1 hv.2.2).add (harmonicAt_hitBefore hv.1 hv.2.1)).add
        ((harmonicAt_hitBefore hv.1 hv.2.2).const_smul _)
  have hb1 : f b ≤ 1 := by
    have h0 := mul_nonneg (hitBefore_nonneg (N := N) A B y) (hitBefore_nonneg (N := N) {y} B b)
    have h1 := hitBefore_le_one (N := N) A B b
    have h2 := hitBefore_le_one (N := N) {y} A b
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hbA : b ∈ (A : Set V)
    · rw [hitBefore_eq_zero_of_mem (A := {y}) hbA]
      linarith
    by_cases hbB : b ∈ (B : Set V)
    · rw [hitBefore_eq_zero_of_mem (A := (A : Set V)) hbB]
      linarith
    obtain rfl : b = y := hb.resolve_right fun h => h.elim hbA hbB
    simp [hbA, hbB]
  have := hle.trans hb1
  simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  linarith

/-- **The renewal bound**, product form: `P_y(τ_A < τ_B) * cap({y}, B) ≤ cap({y}, A)`. No
connectedness is assumed. -/
theorem hitBefore_mul_capacity_le (A B : Finset V) (y : V) :
    N.hitBefore A B y * N.capacity {y} B ≤ N.capacity {y} A := by
  by_cases hyB : y ∈ B
  · rw [hitBefore_eq_zero_of_mem (mem_coe.2 hyB), zero_mul]
    exact capacity_nonneg _ _
  by_cases hyA : y ∈ A
  · rw [capacity_singleton_left, capacity_singleton_left, escapeProb_eq_one_of_mem (mem_coe.2 hyA),
      hitBefore_eq_one_of_mem_of_notMem (mem_coe.2 hyA) (by simpa using hyB), one_mul]
    exact mul_le_mul_of_nonneg_left (escapeProb_le_one _ _ _) (N.weight_nonneg y)
  have hharm := N.harmonicAt_def.1 (harmonicAt_hitBefore (N := N) (A := A) (B := B)
    (by simpa using hyA) (by simpa using hyB))
  rw [capacity_singleton_left_eq_sum, capacity_singleton_left_eq_sum]
  refine sub_nonneg.1 (hharm.ge.trans ?_)
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun z _ => ?_
  rcases (N.nonneg y z).eq_or_lt with hc | hc
  · simp [← hc]
  · have := mul_le_mul_of_nonneg_left
      (hitBefore_le_add A B (N.reachable_of_cond_pos hc).symm) hc.le
    linarith

/-- **The renewal bound**, quotient form: if `cap({y}, B) > 0`, the probability from `y` of entering
`A` before `B` is at most `cap({y}, A) / cap({y}, B)`. -/
theorem hitBefore_le_capacity_div_of_capacity_pos (hB : 0 < N.capacity {y} B) (A : Finset V) :
    N.hitBefore A B y ≤ N.capacity {y} A / N.capacity {y} B :=
  (le_div_iff₀ hB).2 (hitBefore_mul_capacity_le A B y)

/-- **The renewal bound**: on a preconnected network, for `B` nonempty, the probability from `y` of
entering `A` before `B` is at most `cap({y}, A) / cap({y}, B)`. -/
theorem hitBefore_le_capacity_div (hN : N.graph.Preconnected) (hB : B.Nonempty) (A : Finset V)
    (y : V) : N.hitBefore A B y ≤ N.capacity {y} A / N.capacity {y} B := by
  by_cases hyB : y ∈ B
  · rw [hitBefore_eq_zero_of_mem (mem_coe.2 hyB)]
    exact div_nonneg (capacity_nonneg _ _) (capacity_nonneg _ _)
  · exact hitBefore_le_capacity_div_of_capacity_pos
      (capacity_pos hN (disjoint_singleton_left.2 hyB) (singleton_nonempty y) hB) A

end TauCeti.ElectricalNetwork
