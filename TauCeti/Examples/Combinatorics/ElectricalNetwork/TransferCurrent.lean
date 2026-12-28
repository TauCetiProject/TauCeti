/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
public import TauCeti.Combinatorics.ElectricalNetwork.Complete
public import TauCeti.Combinatorics.ElectricalNetwork.TransferCurrent
public import TauCeti.Examples.Combinatorics.ElectricalNetwork.CommuteTime

/-!
# Transfer currents on small networks

The transfer current `Y(e, f) = c(f) (v_e(f.1) - v_e(f.2))`
(`TauCeti.ElectricalNetwork.transferCurrent`), computed on complete graphs, on a weighted
triangle and on a triangle with a pendant edge.

* On the unit complete graph on `n` vertices, the network `(⊤ : SimpleGraph V).unitNetwork`, the
  voltage of the unit current from `a` to `b ≠ a` is `2/n` at `a`, `0` at `b` and `1/n` elsewhere.
  Hence `Y(e, e) = 2/n` for every edge `e`, `Y(e, f) = ± 1/n` for edges sharing one vertex, and
  `Y(e, f) = 0` for disjoint edges.
* Unit triangle, the complete graph on three vertices: `Y((0, 1), (0, 1)) = 2/3`, which is
  `R(0 ↔ 1)` by `TauCeti.ElectricalNetwork.transferCurrent_self`, `Y((0, 1), (1, 2)) = -1/3` and
  `Y((0, 1), (1, 0)) = -2/3`. The projection identity at `e = (0, 1)`, `f = (1, 2)`, written over
  the three edges, is `(2/3)(-1/3) + (-1/3)(2/3) + (1/3)(1/3) = -1/3 = Y(e, f)`.
* Unit `K₄`: `Y(e, e) = 1/2`, `Y((0, 1), (0, 2)) = 1/4` and `Y((0, 1), (2, 3)) = 0`. The
  projection identity at `e = f = (0, 1)`, over the six edges, is `4 · (1/4)² + (1/2)² = 1/2`.
* Weighted triangle with `c(0, 1) = 1`, `c(1, 2) = 2` and `c(0, 2) = 3`: for the edges
  `(0, 1), (1, 2), (0, 2)` the matrix `(Y(e_i, e_j))` has rows `(5, -6, 6)/11`, `(-3, 8, 3)/11` and
  `(2, 2, 9)/11`. It is not symmetric, `Y((0, 1), (1, 2)) = -6/11` while
  `Y((1, 2), (0, 1)) = -3/11`, and `1 · (-6/11) = 2 · (-3/11)` is the reciprocity law
  `c(e) Y(e, f) = c(f) Y(f, e)`. Its trace is `2` and its determinant is `0`.
* Triangle `0, 1, 2` with a pendant edge `23`: all of the unit current from `2` to `3` crosses the
  bridge, `Y((2, 3), (2, 3)) = 1`, and none of the unit current from `0` to `1` does,
  `Y((0, 1), (2, 3)) = 0`.

The voltages are identified by `TauCeti.ElectricalNetwork.voltage_eq_of_harmonicAt`: a potential
vanishing at `b`, harmonic away from `a` and `b` and sending a unit current out of `a` is the
voltage.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016;
  corrected and updated paperback edition, author's version of 19 August 2026,
  `rdlyons.pages.iu.edu/prbtree/book.pdf`: §2.4, (2.11)-(2.12), pp. 34-35.
-/

public section

open Finset

namespace TauCeti.Examples.ElectricalNetworkTransferCurrent

open TauCeti ElectricalNetwork ElectricalNetworkCommuteTime

/-! ### Unit complete graphs -/

section Complete

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- On the unit complete graph the conductance-weighted sum of differences at `x` is the plain sum
of the differences, since the term `y = x` vanishes. -/
private theorem sum_cond_complete_mul (f : V → ℝ) (x : V) :
    ∑ y, (⊤ : SimpleGraph V).unitNetwork.cond x y * (f y - f x) = ∑ y, (f y - f x) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · simp [SimpleGraph.unitNetwork_cond, hxy]

/-- **Voltages of the unit complete graph.** On the unit complete graph on `n` vertices, the
voltage of the unit current from `a` to `b ≠ a` is `2/n` at `a`, `0` at `b` and `1/n` at every
other vertex. -/
theorem voltage_complete {a b : V} (hab : a ≠ b) (x : V) :
    (⊤ : SimpleGraph V).unitNetwork.voltage a b x =
      (1 + (if x = a then 1 else 0) - (if x = b then 1 else 0)) / Fintype.card V := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨a⟩).ne'
  set W : V → ℝ := fun x => (1 + (if x = a then 1 else 0) - (if x = b then 1 else 0)) /
    Fintype.card V
  -- The values of `W` add up to `1`.
  have hsum : ∑ y, W y = 1 := by
    simp only [W, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one]
    field_simp
    ring
  refine congrFun ((⊤ : SimpleGraph V).unitNetwork.voltage_eq_of_harmonicAt (W := W)
    (by simp) (fun x hx => ?_) ?_ ?_) x
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rw [harmonicAt_def, sum_cond_complete_mul, Finset.sum_sub_distrib, hsum]
    simp only [W, hx.1, hx.2, ite_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring
  · simp [W, hab.symm]
  · have h := sum_cond_complete_mul (fun y => -W y) a
    simp only [neg_sub_neg] at h
    rw [h, Finset.sum_sub_distrib, hsum]
    simp only [W, hab, ite_true, ite_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring

/-- **Transfer currents of the unit complete graph.** On the unit complete graph on `n` vertices,
`Y((a, b), (x, y)) = ([x = a] - [x = b] - [y = a] + [y = b]) / n`. Both sides vanish when `a = b` or
`x = y`. -/
theorem transferCurrent_complete (a b x y : V) :
    (⊤ : SimpleGraph V).unitNetwork.transferCurrent (a, b) (x, y) =
      ((if x = a then 1 else 0) - (if x = b then 1 else 0) - (if y = a then 1 else 0) +
        (if y = b then 1 else 0)) / Fintype.card V := by
  rcases eq_or_ne a b with rfl | hab
  · simp
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rw [transferCurrent_apply, voltage_complete hab, voltage_complete hab]
  simp only [SimpleGraph.unitNetwork_cond, SimpleGraph.top_adj, ne_eq, hxy, not_false_eq_true,
    ite_true, one_mul]
  ring

/-- On the unit complete graph on `n` vertices every edge has `Y(e, e) = R(a ↔ b) = 2/n`. -/
theorem transferCurrent_complete_self {a b : V} (hab : a ≠ b) :
    (⊤ : SimpleGraph V).unitNetwork.transferCurrent (a, b) (a, b) = 2 / Fintype.card V := by
  rw [transferCurrent_self, SimpleGraph.effResistance_unitNetwork_top hab]
  simp [SimpleGraph.unitNetwork_cond, hab]

end Complete

/-! ### The unit triangle -/

/-- The unit triangle is the unit complete graph on three vertices. -/
theorem unitTriangle_eq_complete : unitTriangle = (⊤ : SimpleGraph (Fin 3)).unitNetwork := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [unitTriangle_cond, SimpleGraph.unitNetwork_cond]

/-- The unit triangle has `Y((0, 1), (0, 1)) = 2/3`. -/
theorem transferCurrent_unitTriangle_zero_one_zero_one :
    unitTriangle.transferCurrent (0, 1) (0, 1) = 2 / 3 := by
  rw [unitTriangle_eq_complete, transferCurrent_complete_self (by decide)]
  norm_num

/-- The unit triangle has `Y((0, 1), (1, 2)) = -1/3`. -/
theorem transferCurrent_unitTriangle_zero_one_one_two :
    unitTriangle.transferCurrent (0, 1) (1, 2) = -1 / 3 := by
  rw [unitTriangle_eq_complete, transferCurrent_complete]
  norm_num

/-- Reversing `f` changes the sign: the unit triangle has `Y((0, 1), (1, 0)) = -2/3`. -/
theorem transferCurrent_unitTriangle_zero_one_one_zero :
    unitTriangle.transferCurrent (0, 1) (1, 0) = -2 / 3 := by
  rw [unitTriangle_eq_complete, transferCurrent_complete]
  norm_num

/-- **The projection identity on the unit triangle**, over its three edges `01`, `12` and `02`, at
`e = (0, 1)` and `f = (1, 2)`: `(2/3)(-1/3) + (-1/3)(2/3) + (1/3)(1/3) = -1/3 = Y(e, f)`. -/
theorem sum_transferCurrent_mul_transferCurrent_unitTriangle :
    unitTriangle.transferCurrent (0, 1) (0, 1) * unitTriangle.transferCurrent (0, 1) (1, 2) +
        unitTriangle.transferCurrent (0, 1) (1, 2) * unitTriangle.transferCurrent (1, 2) (1, 2) +
        unitTriangle.transferCurrent (0, 1) (0, 2) * unitTriangle.transferCurrent (0, 2) (1, 2) =
      unitTriangle.transferCurrent (0, 1) (1, 2) := by
  simp only [unitTriangle_eq_complete, transferCurrent_complete]
  norm_num

/-! ### The unit `K₄` -/

/-- Every edge of the unit `K₄` has `Y(e, e) = 1/2`. -/
theorem transferCurrent_complete_fin_four_self {a b : Fin 4} (hab : a ≠ b) :
    (⊤ : SimpleGraph (Fin 4)).unitNetwork.transferCurrent (a, b) (a, b) = 1 / 2 := by
  rw [transferCurrent_complete_self hab]
  norm_num

/-- Two edges of the unit `K₄` sharing the vertex `0`: `Y((0, 1), (0, 2)) = 1/4`. -/
theorem transferCurrent_complete_fin_four_zero_one_zero_two :
    (⊤ : SimpleGraph (Fin 4)).unitNetwork.transferCurrent (0, 1) (0, 2) = 1 / 4 := by
  rw [transferCurrent_complete]
  norm_num

/-- Two disjoint edges of the unit `K₄`: `Y((0, 1), (2, 3)) = 0`. -/
theorem transferCurrent_complete_fin_four_zero_one_two_three :
    (⊤ : SimpleGraph (Fin 4)).unitNetwork.transferCurrent (0, 1) (2, 3) = 0 := by
  rw [transferCurrent_complete]
  norm_num

/-- The six edges of `K₄`, each with one orientation. -/
def edgesK4 : Fin 6 → Fin 4 × Fin 4 :=
  ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- **The projection identity on the unit `K₄`**, over its six edges, at `e = f = (0, 1)`: the four
edges meeting `01` in one vertex give `4 · (1/4)² = 1/4`, the edge `23` gives `0` and the edge `01`
itself gives `(1/2)² = 1/4`, for a total of `1/2 = Y(e, e)`. -/
theorem sum_transferCurrent_mul_transferCurrent_complete_fin_four :
    ∑ i, (⊤ : SimpleGraph (Fin 4)).unitNetwork.transferCurrent (0, 1) (edgesK4 i) *
        (⊤ : SimpleGraph (Fin 4)).unitNetwork.transferCurrent (edgesK4 i) (0, 1) = 1 / 2 := by
  norm_num [Fin.sum_univ_six, edgesK4, transferCurrent_complete]

/-! ### A weighted triangle -/

/-- The triangle on `0, 1, 2` with conductances `c(0, 1) = 1`, `c(1, 2) = 2` and `c(0, 2) = 3`. -/
noncomputable def weightedTriangle : ElectricalNetwork (Fin 3) where
  cond i j := ![![0, 1, 3], ![1, 0, 2], ![3, 2, 0]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The conductances of the weighted triangle. -/
theorem weightedTriangle_cond (i j : Fin 3) :
    weightedTriangle.cond i j = ![![0, 1, 3], ![1, 0, 2], ![3, 2, 0]] i j :=
  (rfl)

/-- The graph of the weighted triangle is the complete graph on `0, 1, 2`. -/
theorem graph_weightedTriangle : weightedTriangle.graph = ⊤ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [weightedTriangle_cond]

/-- The weighted triangle is preconnected, through its edges `01` and `12`. -/
theorem weightedTriangle_preconnected : weightedTriangle.graph.Preconnected :=
  graph_preconnected_of_adj (by simp [weightedTriangle_cond]) (by simp [weightedTriangle_cond])

/-- The weights of the vertices of the weighted triangle are `4`, `3` and `5`. -/
theorem weight_weightedTriangle (r : Fin 3) : weightedTriangle.weight r = ![4, 3, 5] r := by
  rw [weight_eq_sum, Fin.sum_univ_three]
  fin_cases r <;> norm_num [weightedTriangle_cond]

/-- On the weighted triangle, the voltage of the unit current from `0` to `1` is
`(5/11, 0, 3/11)`. -/
theorem voltage_weightedTriangle_zero_one :
    weightedTriangle.voltage 0 1 = ![5 / 11, 0, 3 / 11] := by
  refine weightedTriangle.voltage_eq_of_harmonicAt weightedTriangle_preconnected
    (fun x hx => ?_) (by simp) ?_
  · fin_cases x
    · simp at hx
    · simp at hx
    · norm_num [harmonicAt_def, Fin.sum_univ_three, weightedTriangle_cond]
  · norm_num [Fin.sum_univ_three, weightedTriangle_cond]

/-- On the weighted triangle, the voltage of the unit current from `1` to `2` is
`(1/11, 4/11, 0)`. -/
theorem voltage_weightedTriangle_one_two :
    weightedTriangle.voltage 1 2 = ![1 / 11, 4 / 11, 0] := by
  refine weightedTriangle.voltage_eq_of_harmonicAt weightedTriangle_preconnected
    (fun x hx => ?_) (by simp) ?_
  · fin_cases x
    · norm_num [harmonicAt_def, Fin.sum_univ_three, weightedTriangle_cond]
    · simp at hx
    · simp at hx
  · norm_num [Fin.sum_univ_three, weightedTriangle_cond]

/-- On the weighted triangle, the voltage of the unit current from `0` to `2` is
`(3/11, 1/11, 0)`. -/
theorem voltage_weightedTriangle_zero_two :
    weightedTriangle.voltage 0 2 = ![3 / 11, 1 / 11, 0] := by
  refine weightedTriangle.voltage_eq_of_harmonicAt weightedTriangle_preconnected
    (fun x hx => ?_) (by simp) ?_
  · fin_cases x
    · simp at hx
    · norm_num [harmonicAt_def, Fin.sum_univ_three, weightedTriangle_cond]
    · simp at hx
  · norm_num [Fin.sum_univ_three, weightedTriangle_cond]

/-- The three edges `(0, 1)`, `(1, 2)` and `(0, 2)` of the triangle. -/
def edgesTriangle : Fin 3 → Fin 3 × Fin 3 :=
  ![(0, 1), (1, 2), (0, 2)]

/-- The entries of the list of edges of the triangle. -/
theorem edgesTriangle_def : edgesTriangle = ![(0, 1), (1, 2), (0, 2)] :=
  (rfl)

/-- **The transfer-current matrix of the weighted triangle**: for the edges `(0, 1)`, `(1, 2)`
and `(0, 2)`, the matrix `(Y(e_i, e_j))` has rows `(5, -6, 6)/11`, `(-3, 8, 3)/11` and
`(2, 2, 9)/11`. -/
theorem transferCurrent_weightedTriangle :
    Matrix.of (fun i j => weightedTriangle.transferCurrent (edgesTriangle i) (edgesTriangle j)) =
      !![5 / 11, -6 / 11, 6 / 11; -3 / 11, 8 / 11, 3 / 11; 2 / 11, 2 / 11, 9 / 11] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [edgesTriangle_def, transferCurrent_apply, voltage_weightedTriangle_zero_one,
      voltage_weightedTriangle_one_two, voltage_weightedTriangle_zero_two, weightedTriangle_cond]

/-- On the weighted triangle `Y((0, 1), (1, 2)) = -6/11` while `Y((1, 2), (0, 1)) = -3/11`: the
transfer-current matrix is not symmetric. -/
theorem transferCurrent_weightedTriangle_zero_one_one_two :
    weightedTriangle.transferCurrent (0, 1) (1, 2) = -6 / 11 ∧
      weightedTriangle.transferCurrent (1, 2) (0, 1) = -3 / 11 := by
  have h := congrFun₂ transferCurrent_weightedTriangle
  exact ⟨by simpa [edgesTriangle_def] using h 0 1, by simpa [edgesTriangle_def] using h 1 0⟩

/-- **The reciprocity law on the weighted triangle**: `c(0, 1) Y((0, 1), (1, 2)) = 1 · (-6/11)`
equals `c(1, 2) Y((1, 2), (0, 1)) = 2 · (-3/11)`. -/
theorem cond_mul_transferCurrent_weightedTriangle :
    weightedTriangle.cond 0 1 * weightedTriangle.transferCurrent (0, 1) (1, 2) = -6 / 11 ∧
      weightedTriangle.cond 1 2 * weightedTriangle.transferCurrent (1, 2) (0, 1) = -6 / 11 := by
  obtain ⟨h₁, h₂⟩ := transferCurrent_weightedTriangle_zero_one_one_two
  rw [h₁, h₂]
  norm_num [weightedTriangle_cond]

/-- The diagonal of the transfer-current matrix of the weighted triangle adds up to
`5/11 + 8/11 + 9/11 = 2`, one less than the number of vertices. -/
theorem trace_transferCurrent_weightedTriangle :
    (Matrix.of fun i j =>
      weightedTriangle.transferCurrent (edgesTriangle i) (edgesTriangle j)).trace = 2 := by
  rw [transferCurrent_weightedTriangle, Matrix.trace_fin_three]
  norm_num

/-- The transfer-current matrix of the three edges of the weighted triangle is singular. -/
theorem det_transferCurrent_weightedTriangle :
    (Matrix.of fun i j =>
      weightedTriangle.transferCurrent (edgesTriangle i) (edgesTriangle j)).det = 0 := by
  rw [transferCurrent_weightedTriangle, Matrix.det_fin_three]
  norm_num

/-! ### A triangle with a pendant edge -/

/-- The unit triangle on `0, 1, 2` with a pendant unit edge `23`. -/
noncomputable def pendantTriangle : ElectricalNetwork (Fin 4) where
  cond i j := ![![0, 1, 1, 0], ![1, 0, 1, 0], ![1, 1, 0, 1], ![0, 0, 1, 0]] i j
  symm i j := by fin_cases i <;> fin_cases j <;> rfl
  nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num

/-- The conductances of the triangle with a pendant edge. -/
theorem pendantTriangle_cond (i j : Fin 4) :
    pendantTriangle.cond i j =
      ![![0, 1, 1, 0], ![1, 0, 1, 0], ![1, 1, 0, 1], ![0, 0, 1, 0]] i j :=
  (rfl)

/-- The triangle with a pendant edge is preconnected: every vertex is joined to `2`. -/
theorem pendantTriangle_preconnected : pendantTriangle.graph.Preconnected := by
  have h2 (x : Fin 4) : pendantTriangle.graph.Reachable 2 x := by
    fin_cases x
    · exact SimpleGraph.Adj.reachable (by norm_num [pendantTriangle_cond])
    · exact SimpleGraph.Adj.reachable (by norm_num [pendantTriangle_cond])
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by norm_num [pendantTriangle_cond])
  exact fun x y => (h2 x).symm.trans (h2 y)

/-- The unit current from `2` to `3` crosses the bridge alone: its voltage is `1` on the
triangle and `0` at `3`. -/
theorem voltage_pendantTriangle_two_three : pendantTriangle.voltage 2 3 = ![1, 1, 1, 0] := by
  refine pendantTriangle.voltage_eq_of_harmonicAt pendantTriangle_preconnected
    (fun x hx => ?_) (by simp) ?_
  · fin_cases x
    · norm_num [harmonicAt_def, Fin.sum_univ_four, pendantTriangle_cond]
    · norm_num [harmonicAt_def, Fin.sum_univ_four, pendantTriangle_cond]
    · simp at hx
    · simp at hx
  · norm_num [Fin.sum_univ_four, pendantTriangle_cond]

/-- The voltage of the unit current from `0` to `1` is `(2/3, 0, 1/3, 1/3)`: it is constant
along the pendant edge. -/
theorem voltage_pendantTriangle_zero_one :
    pendantTriangle.voltage 0 1 = ![2 / 3, 0, 1 / 3, 1 / 3] := by
  refine pendantTriangle.voltage_eq_of_harmonicAt pendantTriangle_preconnected
    (fun x hx => ?_) (by simp) ?_
  · fin_cases x
    · simp at hx
    · simp at hx
    · norm_num [harmonicAt_def, Fin.sum_univ_four, pendantTriangle_cond]
    · norm_num [harmonicAt_def, Fin.sum_univ_four, pendantTriangle_cond]
  · norm_num [Fin.sum_univ_four, pendantTriangle_cond]

/-- All of the unit current from `2` to `3` crosses the bridge `23`: `Y((2, 3), (2, 3)) = 1`. -/
theorem transferCurrent_pendantTriangle_two_three_two_three :
    pendantTriangle.transferCurrent (2, 3) (2, 3) = 1 := by
  norm_num [transferCurrent_apply, voltage_pendantTriangle_two_three, pendantTriangle_cond]

/-- None of the unit current from `0` to `1` crosses the bridge `23`: `Y((0, 1), (2, 3)) = 0`. -/
theorem transferCurrent_pendantTriangle_zero_one_two_three :
    pendantTriangle.transferCurrent (0, 1) (2, 3) = 0 := by
  norm_num [transferCurrent_apply, voltage_pendantTriangle_zero_one, pendantTriangle_cond]

end TauCeti.Examples.ElectricalNetworkTransferCurrent
