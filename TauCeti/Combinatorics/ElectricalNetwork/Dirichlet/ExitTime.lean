/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Dirichlet.Eigenvalue
public import TauCeti.Combinatorics.ElectricalNetwork.EquilibriumHittingTime
public import TauCeti.Combinatorics.ElectricalNetwork.SpectralGap

/-!
# The principal Dirichlet eigenvalue and mean exit times

Let `B` be a finite set of vertices of a finite electrical network with weights `c y`, and let
`λ_B` be the principal Dirichlet eigenvalue: the least Dirichlet energy `D(f)` of a potential `f`
vanishing on `B` with `∑ y, c y * f y ^ 2 = 1`. In terms of the random walk, `λ_B` is the least
eigenvalue of `1 - P` with Dirichlet conditions on `B`, and `1 / λ_B` is the time scale on which
the walk killed at `B` dies. This file compares that time scale with the mean exit times
`E_y τ_B` of the walk, in both directions.

* If every vertex can reach `B` and some vertex lies outside `B`, then
  `1 ≤ λ_B * max_y E_y τ_B`. This is Barta's bound
  `∑ y, c y * f y ^ 2 ≤ (max_y E_y τ_B) * D(f)` applied to an eigenfunction.
* For disjoint `A` and `B`, the equilibrium potential `h = P_·(τ_A < τ_B)` vanishes on `B` and has
  energy `cap(A, B)`, so its Rayleigh quotient gives `λ_B * ∑ y, c y * h y ^ 2 ≤ cap(A, B)`.
* With the mean hitting time formula `E_x τ_B = (∑ y, c y * h y) / cap({x}, B)` for
  `h = P_·(τ_x < τ_B)`, this becomes `λ_B * E_x τ_B ≤ (∑ y, c y * h y) / ∑ y, c y * h y ^ 2`.

Together, `E_x τ_B / max_y E_y τ_B ≤ λ_B * E_x τ_B ≤ (∑ y, c y * h y) / ∑ y, c y * h y ^ 2`. When
`x` attains the largest mean exit time the lower end is `1`, and the upper end exceeds `1` by
`(∑ y, c y * h y * (1 - h y)) / ∑ y, c y * h y ^ 2`. So if such an `x` also has a potential `h`
close to an indicator, then `E_x τ_B` is close to `1 / λ_B`.

## Main results

* `TauCeti.ElectricalNetwork.one_le_dirichletEigenvalue_mul_iSup_meanHittingTime`:
  `1 ≤ λ_B * max_y E_y τ_B`.
* `TauCeti.ElectricalNetwork.dirichletEigenvalue_mul_sum_weight_mul_hitBefore_sq_le_capacity`:
  `λ_B * ∑ y, c y * P_y(τ_A < τ_B) ^ 2 ≤ cap(A, B)` for disjoint `A` and `B`, and its form
  `TauCeti.ElectricalNetwork.dirichletEigenvalue_mul_sum_weight_mul_hitBefore_singleton_sq_le_capacity`
  for a single vertex, with no hypothesis.
* `TauCeti.ElectricalNetwork.ofReal_dirichletEigenvalue_mul_meanHittingTime_le`:
  `λ_B * E_x τ_B ≤ (∑ y, c y * h y) / ∑ y, c y * h y ^ 2`.

## References

* A. Bovier, M. Eckhoff, V. Gayrard and M. Klein, *Metastability and low lying spectra in
  reversible Markov chains*, Comm. Math. Phys. 228 (2002), 219–255; arXiv:math/0007160v1,
  Lemma 4.2 and (4.9).
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  {N : ElectricalNetwork V} {A B : Finset V}

/-- **The eigenvalue against the largest mean exit time** (Bovier–Eckhoff–Gayrard–Klein,
Lemma 4.2). If every vertex can reach `B`, as on a connected network with `B` nonempty, and some
vertex lies outside `B`, then `1 ≤ λ_B * max_y E_y τ_B`. -/
theorem one_le_dirichletEigenvalue_mul_iSup_meanHittingTime
    (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (hBc : ∃ x, x ∉ B) :
    1 ≤ ENNReal.ofReal (N.dirichletEigenvalue B) *
      ⨆ y, N.walk.meanHittingTime (Measure.dirac y) B := by
  obtain ⟨x, hx⟩ := hBc
  obtain ⟨b, hb, hxb⟩ := hB x
  -- An eigenfunction has weighted sum of squares `1` and energy `λ_B`.
  obtain ⟨f, hf, h1, hE⟩ := exists_dirichletEnergy_eq_dirichletEigenvalue
    ⟨x, hx, N.weight_pos_of_reachable hxb (ne_of_mem_of_not_mem hb hx).symm⟩
  have h := N.sum_weight_mul_sq_le_iSup_meanHittingTime_mul (B := (B : Set V)) hB hf
  rwa [h1, hE, ENNReal.ofReal_one, mul_comm] at h

/-- **The eigenvalue against a capacity.** For disjoint `A` and `B`, the Rayleigh quotient of the
equilibrium potential `h = P_·(τ_A < τ_B)` bounds the principal Dirichlet eigenvalue:
`λ_B * ∑ y, c y * h y ^ 2 ≤ cap(A, B)`. -/
theorem dirichletEigenvalue_mul_sum_weight_mul_hitBefore_sq_le_capacity (hAB : Disjoint A B) :
    N.dirichletEigenvalue B * ∑ y, N.weight y * N.hitBefore A B y ^ 2 ≤ N.capacity A B := by
  rw [capacity_eq_dirichletEnergy hAB]
  exact N.dirichletEigenvalue_mul_le fun y hy => hitBefore_eq_zero_of_mem (mem_coe.2 hy)

/-- **The eigenvalue against the capacity of a vertex** (Bovier–Eckhoff–Gayrard–Klein, Lemma 4.2).
For every vertex `x`, `λ_B * ∑ y, c y * P_y(τ_x < τ_B) ^ 2 ≤ cap({x}, B)`. For `x ∈ B` the
potential vanishes. -/
theorem dirichletEigenvalue_mul_sum_weight_mul_hitBefore_singleton_sq_le_capacity (x : V) :
    N.dirichletEigenvalue B * ∑ y, N.weight y * N.hitBefore {x} B y ^ 2 ≤ N.capacity {x} B := by
  by_cases hx : x ∈ B
  · simp [hitBefore_eq_zero_of_subset (Set.singleton_subset_iff.2 (mem_coe.2 hx)),
      capacity_nonneg]
  · simpa using
      dirichletEigenvalue_mul_sum_weight_mul_hitBefore_sq_le_capacity (N := N)
        (disjoint_singleton_left.2 hx)

/-- **The eigenvalue times a mean exit time.** If every vertex can reach `B`, then for every vertex
`x`, with `h = P_·(τ_x < τ_B)`, `λ_B * E_x τ_B ≤ (∑ y, c y * h y) / ∑ y, c y * h y ^ 2`. For `x ∈ B`
the left side is `0`. -/
theorem ofReal_dirichletEigenvalue_mul_meanHittingTime_le
    (hB : ∀ v, ∃ b ∈ B, N.graph.Reachable v b) (x : V) :
    ENNReal.ofReal (N.dirichletEigenvalue B) * N.walk.meanHittingTime (Measure.dirac x) B ≤
      ENNReal.ofReal ((∑ y, N.weight y * N.hitBefore {x} B y) /
        ∑ y, N.weight y * N.hitBefore {x} B y ^ 2) := by
  by_cases hx : x ∈ B
  · simp [Kernel.meanHittingTime_dirac_of_mem B.measurableSet (mem_coe.2 hx)]
  obtain ⟨b, hb, hxb⟩ := hB x
  have hcap := capacity_pos_of_reachable (N := N) (disjoint_singleton_left.2 hx)
    (mem_singleton_self x) hb hxb
  -- The potential is `1` at `x`, which has positive weight.
  have hsq : 0 < ∑ y, N.weight y * N.hitBefore {x} B y ^ 2 := by
    refine lt_of_lt_of_le ?_ (single_le_sum (fun y _ => mul_nonneg (N.weight_nonneg y)
      (sq_nonneg (N.hitBefore {x} B y))) (mem_univ x))
    rw [hitBefore_eq_one_of_mem_of_notMem (Set.mem_singleton x) (mem_coe.not.2 hx), one_pow,
      mul_one]
    exact N.weight_pos_of_reachable hxb (ne_of_mem_of_not_mem hb hx).symm
  have hsum : 0 ≤ ∑ y, N.weight y * N.hitBefore {x} B y :=
    sum_nonneg fun y _ => mul_nonneg (N.weight_nonneg y) (hitBefore_nonneg _ _ y)
  have hle := dirichletEigenvalue_mul_sum_weight_mul_hitBefore_singleton_sq_le_capacity
    (N := N) (B := B) x
  rw [meanHittingTime_walk_eq_sum_hitBefore_div_capacity hB x,
    ← ENNReal.ofReal_mul (N.dirichletEigenvalue_nonneg B)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', div_le_div_iff₀ hcap hsq]
  nlinarith [mul_le_mul_of_nonneg_right hle hsum]

end TauCeti.ElectricalNetwork
