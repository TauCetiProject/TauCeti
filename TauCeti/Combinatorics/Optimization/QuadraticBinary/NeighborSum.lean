/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic

/-!
# The Ising energy of a graph and the sums of the spins of the neighbours

Let `G` be a simple graph on a finite type `V`, with adjacency matrix `A`. For a configuration
`x : V → Bool`, `G.neighborSum x v` is the sum of the spins `TauCeti.spin x w` of the neighbours
`w` of `v`. The Ising energy `TauCeti.ising (-(1 / 2) • A) 0` sums over ordered pairs, so the
factor `1 / 2` makes it count each edge once: it is `-(1 / 2) * ∑ v, spin x v * G.neighborSum x v`.

## Main definitions

* `SimpleGraph.neighborSum`: the sum of the spins of the neighbours of a vertex.

## Main statements

* `SimpleGraph.neighborSum_update_of_not_adj` and `SimpleGraph.neighborSum_update_of_adj`: the
  change of the sum at `v` when the spin at an other vertex `w` changes.
* `SimpleGraph.neighborSum_update_self`: the sum at `v` does not depend on the spin at `v`.
* `SimpleGraph.neighborSum_eq_degree_sub`: the sum at `v` is the degree of `v` minus twice the
  number of neighbours with spin `-1`; so it has the parity of the degree.
* `SimpleGraph.abs_neighborSum_le_degree` and `SimpleGraph.abs_neighborSum_le_maxDegree`.
* `SimpleGraph.ising_neg_half_smul_adjMatrix`: the energy as a sum over the vertices.
* `SimpleGraph.ising_update_true_sub_ising_update_false`: a change of the spin at `v` from `1`
  to `-1` increases the energy by `2 * G.neighborSum x v`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov chains and mixing times*,
  second edition, American Mathematical Society, 2017, Section 3.3.5.
-/

public section

open Finset TauCeti
open scoped Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### The sum of the spins of the neighbours -/

/-- The sum `∑ w ∈ G.neighborFinset v, spin x w` of the spins of the neighbours of `v`. -/
noncomputable def neighborSum (x : V → Bool) (v : V) : ℝ :=
  ∑ w ∈ G.neighborFinset v, spin x w

theorem neighborSum_def (x : V → Bool) (v : V) :
    G.neighborSum x v = ∑ w ∈ G.neighborFinset v, spin x w :=
  (rfl)

/-- The local field is antitone in the configuration: more spins `-1` give a smaller field. -/
theorem antitone_neighborSum (v : V) : Antitone fun x ↦ G.neighborSum x v := by
  intro x y hxy
  simp only [neighborSum_def]
  exact sum_le_sum fun w _ => antitone_spin w hxy

/-- The sum of the spins of the neighbours is a row of the adjacency matrix applied to the
spins. -/
theorem neighborSum_eq_adjMatrix_mulVec (x : V → Bool) (v : V) :
    G.neighborSum x v = (G.adjMatrix ℝ *ᵥ spin x) v :=
  (G.adjMatrix_mulVec_apply v (spin x)).symm

/-- The sum at `v` does not depend on the spin at a vertex `w` that is not a neighbour of `v`. -/
theorem neighborSum_update_of_not_adj [DecidableEq V] {v w : V} (h : ¬G.Adj v w) (x : V → Bool)
    (b : Bool) : G.neighborSum (Function.update x w b) v = G.neighborSum x v := by
  refine sum_congr rfl fun u hu ↦ ?_
  have hu : u ≠ w := by
    rintro rfl
    exact h ((G.mem_neighborFinset v u).1 hu)
  rw [spin_def, spin_def, Function.update_of_ne hu]

/-- A change of the spin at a neighbour `w` of `v` changes the sum at `v` by the change of the
spin at `w`. -/
theorem neighborSum_update_of_adj [DecidableEq V] {v w : V} (h : G.Adj v w) (x : V → Bool)
    (b : Bool) : G.neighborSum (Function.update x w b) v =
      G.neighborSum x v - spin x w + spin (Function.update x w b) w := by
  have hw : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).2 h
  have hrest : ∑ u ∈ (G.neighborFinset v).erase w, spin (Function.update x w b) u =
      ∑ u ∈ (G.neighborFinset v).erase w, spin x u :=
    sum_congr rfl fun u hu ↦ by rw [spin_def, spin_def, Function.update_of_ne (ne_of_mem_erase hu)]
  rw [neighborSum_def, neighborSum_def, ← add_sum_erase _ _ hw, ← add_sum_erase _ _ hw, hrest]
  ring

/-- The sum at `v` does not depend on the spin at `v`, because a simple graph has no loops. -/
@[simp]
theorem neighborSum_update_self [DecidableEq V] (x : V → Bool) (v : V) (b : Bool) :
    G.neighborSum (Function.update x v b) v = G.neighborSum x v :=
  G.neighborSum_update_of_not_adj G.irrefl x b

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
  rw [ising_zero_eq_dotProduct_mulVec, ising_zero_eq_dotProduct_mulVec, ht]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
    sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hfe, hef, hee]
  ring

end SimpleGraph
