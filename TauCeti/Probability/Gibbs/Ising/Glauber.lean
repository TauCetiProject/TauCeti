/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.NeighborSum
public import TauCeti.Probability.Distributions.Gibbs.Glauber

/-!
# The Ising law of a finite graph

Let `G` be a simple graph on a finite type `V`. A configuration `x : V → Bool` has the spin
`TauCeti.spin x v`, equal to `-1` when `x v` is true and `1` otherwise. The Ising law
`SimpleGraph.isingGibbs G β` at inverse temperature `β` is the Gibbs law `TauCeti.gibbs` of the
Ising energy `TauCeti.ising (-(1 / 2) • G.adjMatrix ℝ) 0`, which counts each edge once. Its
Glauber dynamics redraws the spin at a uniform vertex `v` with the probability
`(1 + tanh (β * G.neighborSum x v)) / 2` of the spin `1`.

## Main definitions

* `SimpleGraph.isingGibbs`: the Ising law of a finite simple graph, with no external field.

## Main statements

* `SimpleGraph.isingGibbs_singleton_pos`: every configuration has positive mass.
* `SimpleGraph.isingGibbs_singleton`: the mass of a configuration.
* `SimpleGraph.glauber_isingGibbs_apply`: **the heat-bath formula**. The Glauber dynamics of the
  Ising law picks a uniform vertex `v` and gives it the spin `1` with probability
  `(1 + tanh (β * G.neighborSum x v)) / 2`, for every real `β`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, Section 3.3.5 and (15.1).
-/

public section

open Finset MeasureTheory Real TauCeti
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The Ising law -/

/-- The Ising law of a finite simple graph `G` at inverse temperature `β`, with no external
field: the Gibbs law of the energy `ising (-(1 / 2) • A) 0`, where `A` is the adjacency matrix of
`G`. It gives `x` a mass proportional to `exp (β * ∑ v, spin x v * G.neighborSum x v / 2)`. -/
noncomputable def isingGibbs [MeasurableSpace (V → Bool)] (β : ℝ) : Measure (V → Bool) :=
  gibbs (ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0) β

theorem isingGibbs_def [MeasurableSpace (V → Bool)] (β : ℝ) :
    G.isingGibbs β = gibbs (ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0) β :=
  (rfl)

instance isProbabilityMeasure_isingGibbs [MeasurableSpace (V → Bool)] (β : ℝ) :
    IsProbabilityMeasure (G.isingGibbs β) :=
  isProbabilityMeasure_gibbs _ _

/-- The Ising law gives every configuration positive mass, for every σ-algebra. -/
theorem isingGibbs_singleton_pos [MeasurableSpace (V → Bool)] (β : ℝ) (x : V → Bool) :
    0 < G.isingGibbs β {x} := by
  classical
  -- the atom at `x` alone gives `{x}` a positive mass
  rw [isingGibbs_def, gibbs_eq_sum_smul_dirac, FunLike.coe_sum, Finset.sum_apply]
  refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ ↦ zero_le) (mem_univ x))
  rw [_root_.smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton x), mul_one]
  exact ENNReal.ofReal_pos.2 (div_pos (exp_pos _) (sum_pos (fun _ _ ↦ exp_pos _) ⟨x, mem_univ x⟩))

/-- The mass of a configuration under the Ising law: it is proportional to
`exp (β * (∑ v, spin x v * G.neighborSum x v) / 2)`, the exponential of `β` times the sum over
the edges of the products of the spins at their ends. -/
theorem isingGibbs_singleton [DecidableEq V] [MeasurableSpace (V → Bool)]
    [MeasurableSingletonClass (V → Bool)] (β : ℝ) (x : V → Bool) :
    G.isingGibbs β {x} = ENNReal.ofReal (exp (β * (∑ v, spin x v * G.neighborSum x v) / 2) /
      ∑ y, exp (β * (∑ v, spin y v * G.neighborSum y v) / 2)) := by
  have h (y : V → Bool) : -(β * ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 y) =
      β * (∑ v, spin y v * G.neighborSum y v) / 2 := by
    rw [ising_neg_half_smul_adjMatrix]
    ring
  simp only [isingGibbs_def, gibbs_singleton, h]

/-! ### The heat-bath formula -/

/-- **The heat-bath formula**: the Glauber dynamics of the Ising law picks a uniform vertex `v`
and gives it the spin `1` (the value `false`) with probability `(1 + tanh (β * S)) / 2` and the
spin `-1` (the value `true`) with probability `(1 - tanh (β * S)) / 2`, where
`S = G.neighborSum x v`. Every real `β` is allowed. -/
theorem glauber_isingGibbs_apply [DecidableEq V] [MeasurableSpace (V → Bool)]
    [MeasurableSingletonClass (V → Bool)] (β : ℝ) (x : V → Bool) :
    (G.isingGibbs β).glauber x = (Fintype.card V : ℝ≥0∞)⁻¹ • ∑ v : V,
      (ENNReal.ofReal ((1 + tanh (β * G.neighborSum x v)) / 2) •
          Measure.dirac (Function.update x v false) +
        ENNReal.ofReal ((1 - tanh (β * G.neighborSum x v)) / 2) •
          Measure.dirac (Function.update x v true)) := by
  rw [isingGibbs_def, glauber_gibbs_apply]
  congr 1
  refine sum_congr rfl fun v _ ↦ ?_
  have hU := G.ising_update_true_sub_ising_update_false x v
  set U := ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0
  set t := β * G.neighborSum x v with ht
  -- both weights are `E * exp (± t)` for a common factor `E`
  set E := exp (-(β * U (Function.update x v false)) - t)
  have hfalse : exp (-(β * U (Function.update x v false))) = E * exp t := by
    rw [← exp_add, sub_add_cancel]
  have htrue : exp (-(β * U (Function.update x v true))) = E * exp (-t) := by
    rw [← exp_add, eq_add_of_sub_eq hU, ht]
    ring_nf
  have hE : 0 < E := exp_pos _
  rw [Fintype.sum_bool, Fintype.sum_bool, hfalse, htrue, add_comm, tanh_eq]
  congr 3 <;> field_simp <;> ring

end SimpleGraph
