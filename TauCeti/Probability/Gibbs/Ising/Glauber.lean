/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import TauCeti.Probability.Distributions.Gibbs.Glauber

/-!
# The Ising law of a finite graph

Let `G` be a simple graph on a finite type `V`. A configuration `x : V → Bool` has the spin
`TauCeti.spin x v`, equal to `-1` when `x v` is true and `1` otherwise. The Ising law
`SimpleGraph.isingGibbs G β` at inverse temperature `β` is the Gibbs law `TauCeti.gibbs` of the
Ising energy `TauCeti.ising (-(1 / 2) • G.adjMatrix ℝ) 0`. The energy sums over ordered pairs,
so the factor `1 / 2` makes it count each edge once: it is
`-(1 / 2) * ∑ v, spin x v * G.neighborSum x v` (`SimpleGraph.ising_neg_half_smul_adjMatrix`), where
`G.neighborSum x v` is the sum of the spins of the neighbours of `v`.

## Main definitions

* `SimpleGraph.isingGibbs`: the Ising law of a finite simple graph, with no external field.
* `SimpleGraph.neighborSum`: the sum of the spins of the neighbours of a vertex.

## Main statements

* `SimpleGraph.isingGibbs_singleton_pos`: every configuration has positive mass.
* `SimpleGraph.isingGibbs_singleton`: the mass of a configuration.
* `SimpleGraph.neighborSum_update_self`: the sum at `v` does not depend on the spin at `v`.
* `SimpleGraph.neighborSum_eq_degree_sub`: the sum at `v` is the degree of `v` minus twice the
  number of neighbours with spin `-1`; so it has the parity of the degree.
* `SimpleGraph.abs_neighborSum_le_degree` and `SimpleGraph.abs_neighborSum_le_maxDegree`.
* `SimpleGraph.ising_update_true_sub_ising_update_false`: a change of the spin at `v` from `1`
  to `-1` increases the energy by `2 * G.neighborSum x v`.
* `SimpleGraph.glauber_isingGibbs_apply`: **the heat-bath formula**. The Glauber dynamics of the
  Ising law picks a uniform vertex `v` and gives it the spin `1` with probability
  `(1 + tanh (β * G.neighborSum x v)) / 2`, for every real `β`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, Section 3.3.5 and (15.1).
-/

public section

open Finset MeasureTheory Real TauCeti
open scoped ENNReal Matrix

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

/-! ### The sum of the spins of the neighbours -/

/-- The sum `∑ w ∈ G.neighborFinset v, spin x w` of the spins of the neighbours of `v`. -/
noncomputable def neighborSum (x : V → Bool) (v : V) : ℝ :=
  ∑ w ∈ G.neighborFinset v, spin x w

theorem neighborSum_def (x : V → Bool) (v : V) :
    G.neighborSum x v = ∑ w ∈ G.neighborFinset v, spin x w :=
  (rfl)

/-- The sum of the spins of the neighbours is a row of the adjacency matrix applied to the
spins. -/
theorem neighborSum_eq_adjMatrix_mulVec (x : V → Bool) (v : V) :
    G.neighborSum x v = (G.adjMatrix ℝ *ᵥ spin x) v :=
  (G.adjMatrix_mulVec_apply v (spin x)).symm

/-- The sum at `v` does not depend on the spin at `v`, because a simple graph has no loops. -/
@[simp]
theorem neighborSum_update_self [DecidableEq V] (x : V → Bool) (v : V) (b : Bool) :
    G.neighborSum (Function.update x v b) v = G.neighborSum x v := by
  refine sum_congr rfl fun w hw ↦ ?_
  rw [spin_def, spin_def,
    Function.update_of_ne (G.ne_of_adj ((G.mem_neighborFinset v w).1 hw)).symm]

/-- The sum at `v` is the degree of `v` minus twice the number of neighbours with spin `-1`. In
particular it has the parity of the degree. -/
theorem neighborSum_eq_degree_sub (x : V → Bool) (v : V) :
    G.neighborSum x v = G.degree v - 2 * #{w ∈ G.neighborFinset v | x w} := by
  simp only [neighborSum_def, spin_eq_one_sub_two_mul_bit, sum_sub_distrib, ← mul_sum,
    sum_bit_eq_card_filter, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]

/-- The sum at `v` is at most the degree of `v` in absolute value. -/
theorem abs_neighborSum_le_degree (x : V → Bool) (v : V) : |G.neighborSum x v| ≤ G.degree v := by
  refine (abs_sum_le_sum_abs _ _).trans_eq ?_
  simp only [abs_spin, sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]

/-- The sum at `v` is at most the maximum degree in absolute value. -/
theorem abs_neighborSum_le_maxDegree (x : V → Bool) (v : V) :
    |G.neighborSum x v| ≤ G.maxDegree :=
  (G.abs_neighborSum_le_degree x v).trans (Nat.cast_le.2 (G.degree_le_maxDegree v))

/-! ### The energy -/

/-- The Ising energy of the graph is minus half the sum over the vertices of the spin times the
sum of the spins of the neighbours: it counts each edge once. -/
theorem ising_neg_half_smul_adjMatrix (x : V → Bool) :
    ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 x = -(1 / 2) * ∑ v, spin x v * G.neighborSum x v := by
  simp only [ising_def, neighborSum_eq_adjMatrix_mulVec, Matrix.mulVec, dotProduct,
    Matrix.smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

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

/-- A change of the spin at `v` from `1` to `-1` increases the Ising energy of the graph by
`2 * G.neighborSum x v`. -/
theorem ising_update_true_sub_ising_update_false [DecidableEq V] (x : V → Bool) (v : V) :
    ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 (Function.update x v true) -
      ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 (Function.update x v false) =
      2 * G.neighborSum x v := by
  set f := spin (Function.update x v false)
  set e : V → ℝ := Pi.single v 1
  have ht : spin (Function.update x v true) = f - (2 : ℝ) • e := by
    funext w
    rcases eq_or_ne w v with rfl | hw
    · norm_num [f, e, spin_def]
    · simp [f, e, spin_def, hw]
  -- the three dot products against the indicator `e` of `v`
  have hfe : f ⬝ᵥ (G.adjMatrix ℝ *ᵥ e) = G.neighborSum x v := by
    rw [Matrix.dotProduct_mulVec, dotProduct_single, mul_one, adjMatrix_vecMul_apply,
      ← neighborSum_def, neighborSum_update_self]
  have hef : e ⬝ᵥ (G.adjMatrix ℝ *ᵥ f) = G.neighborSum x v := by
    rw [single_dotProduct, one_mul, ← neighborSum_eq_adjMatrix_mulVec, neighborSum_update_self]
  have hee : e ⬝ᵥ (G.adjMatrix ℝ *ᵥ e) = 0 := by
    rw [single_dotProduct, one_mul, adjMatrix_mulVec_apply]
    exact sum_eq_zero fun w hw ↦
      Pi.single_eq_of_ne (G.ne_of_adj ((G.mem_neighborFinset v w).1 hw)).symm 1
  have hU (y : V → Bool) : ising (-(1 / 2 : ℝ) • G.adjMatrix ℝ) 0 y =
      -(1 / 2) * (spin y ⬝ᵥ (G.adjMatrix ℝ *ᵥ spin y)) := by
    rw [ising_neg_half_smul_adjMatrix, dotProduct]
    simp only [neighborSum_eq_adjMatrix_mulVec]
  rw [hU, hU, ht, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
    sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hfe, hef,
    hee]
  simp only [smul_eq_mul]
  ring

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
