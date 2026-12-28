/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Flow
public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric

/-!
# The transfer-current matrix

The transfer current `Y(e, f)` between two ordered pairs `e` and `f` of vertices is the unit
current from `e.1` to `e.2`, evaluated across `f` from `f.1` to `f.2`. It is
`c(f) (v_e(f.1) - v_e(f.2))`, where `v_e` is the voltage of the unit current from `e.1` to `e.2`.

By the four-point reciprocity of voltages, also `Y(e, f) = c(f) (v_f(e.1) - v_f(e.2))`. On a
connected network Green's identity and the Poisson equation `L v_f = δ_{f.1} - δ_{f.2}` then give
the projection identity `½ ∑_{x, y} Y(e, (x, y)) Y((x, y), f) = Y(e, f)`, where the sum runs over
all ordered pairs; on a disconnected network both sides are `0`. On a connected network, take the
unit flows along the edges of `N.graph`, each with one orientation, as a basis of the antisymmetric
functions on these edges. In this basis the projection onto the star space that is orthogonal for
the inner product weighted by the resistances sends the unit flow along `e` to the function
`Y(e, ·)`, so its matrix, acting on column vectors, is the transpose of `Y`.

The matrix `Y` need not be symmetric, but rescaling by the square roots of the conductances makes it
so: the symmetrized transfer current `K(e, f) = √c(e) √c(f) (v_e(f.1) - v_e(f.2))` is symmetric
by the reciprocity of voltages, satisfies the same projection identity, and is therefore positive
semidefinite, being half its own Gram matrix. For pairs of positive conductance
`K(e, f) = √(c(e) / c(f)) Y(e, f)`, a diagonal similarity, so the minor of `Y` on any family of
pairs is the minor of `K` on it, also when some pair has conductance `0`. Hence these minors are
nonnegative and obey the Hadamard--Fischer inequality: the minor on the concatenation of two
families of pairs is at most the product of the two minors. For distinct edges of a connected
network the minors are the probabilities that the weighted uniform spanning tree contains them (the
transfer-current theorem of Burton and Pemantle), and the inequality is the negative correlation of
disjoint edge sets.

## Main definitions

* `TauCeti.ElectricalNetwork.transferCurrent`: the transfer current `Y(e, f)`.
* `TauCeti.ElectricalNetwork.symmTransferCurrent`: the symmetrized transfer current `K(e, f)`.

## Main statements

* `TauCeti.ElectricalNetwork.transferCurrent_self`: `Y(e, e) = c(e) R(e.1 ↔ e.2)`.
* `TauCeti.ElectricalNetwork.cond_mul_transferCurrent_comm`: the reciprocity law
  `c(e) Y(e, f) = c(f) Y(f, e)`.
* `TauCeti.ElectricalNetwork.sum_transferCurrent_mul_transferCurrent`: the projection identity.
* `TauCeti.ElectricalNetwork.posSemidef_symmTransferCurrent`: `K` is positive semidefinite.
* `TauCeti.ElectricalNetwork.det_transferCurrent_eq_det_symmTransferCurrent`: the minors of `Y`
  and of `K` on a family of pairs agree.
* `TauCeti.ElectricalNetwork.det_transferCurrent_nonneg`: the minors of `Y` are nonnegative.
* `TauCeti.ElectricalNetwork.det_transferCurrent_sumElim_le`: the Hadamard--Fischer inequality for
  the minors of `Y`; `det_transferCurrent_union_le` is its form for disjoint finite sets.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016;
  corrected and updated paperback edition, author's version of 19 August 2026,
  `rdlyons.pages.iu.edu/prbtree/book.pdf`: §2.4, (2.11)-(2.12), pp. 34-35; §4.2, the
  transfer-current theorem (4.5) and negative correlation, p. 108.
* R. Lyons, *Determinantal probability measures*, Publ. Math. IHÉS 98 (2003), 167-212, the remark
  after Theorem 6.5.
-/

public section

open Finset Matrix

namespace TauCeti.ElectricalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (N : ElectricalNetwork V)

/-- The transfer current `Y(e, f)`: the unit current from `e.1` to `e.2`, evaluated across `f`
from `f.1` to `f.2`. -/
noncomputable def transferCurrent (e f : V × V) : ℝ :=
  N.current e.1 e.2 f.1 f.2

/-- The transfer current is the unit current from `e.1` to `e.2` across `f`. -/
theorem transferCurrent_def (e f : V × V) :
    N.transferCurrent e f = N.current e.1 e.2 f.1 f.2 := (rfl)

/-- Ohm's law for the transfer current: `Y(e, f) = c(f) (v_e(f.1) - v_e(f.2))`. -/
theorem transferCurrent_apply (e f : V × V) :
    N.transferCurrent e f =
      N.cond f.1 f.2 * (N.voltage e.1 e.2 f.1 - N.voltage e.1 e.2 f.2) :=
  N.current_apply e.1 e.2 f.1 f.2

/-- The transfer current through the voltage of `f`: `Y(e, f) = c(f) (v_f(e.1) - v_f(e.2))`. -/
theorem transferCurrent_eq_cond_mul_voltage_sub (e f : V × V) :
    N.transferCurrent e f =
      N.cond f.1 f.2 * (N.voltage f.1 f.2 e.1 - N.voltage f.1 f.2 e.2) := by
  rw [transferCurrent_apply, N.voltage_sub_voltage_comm]

/-- A loop `e` drives no transfer current. -/
@[simp]
theorem transferCurrent_self_left (a : V) (f : V × V) : N.transferCurrent (a, a) f = 0 := by
  simp [transferCurrent_def]

/-- No transfer current flows across a loop `f`. -/
@[simp]
theorem transferCurrent_self_right (e : V × V) (x : V) : N.transferCurrent e (x, x) = 0 := by
  simp [transferCurrent_apply]

/-- No transfer current flows across a pair `f` of zero conductance. -/
theorem transferCurrent_eq_zero_of_cond_eq_zero {f : V × V} (hf : N.cond f.1 f.2 = 0)
    (e : V × V) : N.transferCurrent e f = 0 := by
  simp [transferCurrent_apply, hf]

/-- On a disconnected network every transfer current is `0`. -/
theorem transferCurrent_eq_zero_of_not_connected (hN : ¬N.graph.Connected) (e f : V × V) :
    N.transferCurrent e f = 0 := by
  simp [transferCurrent_def, N.current_eq_zero_of_not_connected hN]

/-- Reversing `f` changes the sign of the transfer current. -/
theorem transferCurrent_swap_right (e f : V × V) :
    N.transferCurrent e f.swap = -N.transferCurrent e f := by
  rw [transferCurrent_apply, transferCurrent_apply, Prod.fst_swap, Prod.snd_swap, N.symm f.2 f.1]
  ring

/-- Reversing `e` changes the sign of the transfer current. -/
theorem transferCurrent_swap_left (e f : V × V) :
    N.transferCurrent e.swap f = -N.transferCurrent e f := by
  rw [transferCurrent_eq_cond_mul_voltage_sub, transferCurrent_eq_cond_mul_voltage_sub,
    Prod.fst_swap, Prod.snd_swap]
  ring

/-- The transfer current of a pair across itself: `Y(e, e) = c(e) R(e.1 ↔ e.2)`. -/
theorem transferCurrent_self (e : V × V) :
    N.transferCurrent e e = N.cond e.1 e.2 * N.effResistance e.1 e.2 := by
  rw [transferCurrent_apply, voltage_apply_right, sub_zero, effResistance_def]

/-- **The reciprocity law**: `c(e) Y(e, f) = c(f) Y(f, e)`. -/
theorem cond_mul_transferCurrent_comm (e f : V × V) :
    N.cond e.1 e.2 * N.transferCurrent e f = N.cond f.1 f.2 * N.transferCurrent f e := by
  rw [transferCurrent_apply, transferCurrent_eq_cond_mul_voltage_sub N f e]
  ring

/-- The transfer current as a Laplacian pairing of voltages:
`Y(e, f) = c(f) (v_e ⬝ᵥ L v_f)`. No connectivity is assumed: on a disconnected network every
voltage is `0`. -/
theorem transferCurrent_eq_cond_mul_dotProduct (e f : V × V) :
    N.transferCurrent e f =
      N.cond f.1 f.2 * (N.voltage e.1 e.2 ⬝ᵥ (N.laplacian *ᵥ N.voltage f.1 f.2)) := by
  by_cases hN : N.graph.Connected
  · rw [N.laplacian_mulVec_voltage hN.preconnected, transferCurrent_apply]
    simp only [dotProduct_sub, dotProduct_single, mul_one]
  · simp [transferCurrent_eq_zero_of_not_connected N hN, N.voltage_eq_zero_of_not_connected hN]

/-- The sum of the projection identity as a Laplacian pairing:
`½ ∑_{x, y} Y(e, (x, y)) Y((x, y), f) = c(f) (v_e ⬝ᵥ L v_f)`. No connectivity is assumed. -/
theorem sum_transferCurrent_mul_transferCurrent_eq_dotProduct (e f : V × V) :
    (1 / 2 : ℝ) * ∑ x, ∑ y, N.transferCurrent e (x, y) * N.transferCurrent (x, y) f =
      N.cond f.1 f.2 * (N.voltage e.1 e.2 ⬝ᵥ (N.laplacian *ᵥ N.voltage f.1 f.2)) := by
  have h (x y : V) : N.transferCurrent e (x, y) * N.transferCurrent (x, y) f =
      N.cond f.1 f.2 * (N.cond x y * (N.voltage e.1 e.2 x - N.voltage e.1 e.2 y) *
        (N.voltage f.1 f.2 x - N.voltage f.1 f.2 y)) := by
    simp only [transferCurrent_apply N e (x, y), transferCurrent_eq_cond_mul_voltage_sub N (x, y) f]
    ring
  simp only [h, ← mul_sum, dotProduct_laplacian_mulVec]
  ring

/-- **The projection identity**: on every network, for ordered pairs `e` and `f`,
`½ ∑_{x, y} Y(e, (x, y)) Y((x, y), f) = Y(e, f)`, where the sum runs over all ordered pairs, so
that every edge is counted twice. No connectivity is assumed: on a disconnected network every
transfer current is `0`. -/
theorem sum_transferCurrent_mul_transferCurrent (e f : V × V) :
    (1 / 2 : ℝ) * ∑ x, ∑ y, transferCurrent N e (x, y) * transferCurrent N (x, y) f =
      transferCurrent N e f := by
  rw [sum_transferCurrent_mul_transferCurrent_eq_dotProduct,
    transferCurrent_eq_cond_mul_dotProduct]

section Symmetrized

/-- The symmetrized transfer current `K(e, f) = √c(e) √c(f) (v_e(f.1) - v_e(f.2))`, where `v_e` is
the voltage of the unit current from `e.1` to `e.2`. For pairs of positive conductance it is
`√(c(e) / c(f)) Y(e, f)`. -/
noncomputable def symmTransferCurrent (e f : V × V) : ℝ :=
  √(N.cond e.1 e.2) * √(N.cond f.1 f.2) * (N.voltage e.1 e.2 f.1 - N.voltage e.1 e.2 f.2)

/-- The symmetrized transfer current through the voltage of `e`:
`K(e, f) = √c(e) √c(f) (v_e(f.1) - v_e(f.2))`. -/
theorem symmTransferCurrent_def (e f : V × V) :
    N.symmTransferCurrent e f =
      √(N.cond e.1 e.2) * √(N.cond f.1 f.2) * (N.voltage e.1 e.2 f.1 - N.voltage e.1 e.2 f.2) :=
  (rfl)

/-- The symmetrized transfer current is symmetric: `K(e, f) = K(f, e)`. -/
theorem symmTransferCurrent_comm (e f : V × V) :
    N.symmTransferCurrent e f = N.symmTransferCurrent f e := by
  rw [symmTransferCurrent_def, symmTransferCurrent_def, N.voltage_sub_voltage_comm]
  ring

/-- The transfer current and its symmetrization are related by the diagonal similarity of the
square roots of the conductances: `√c(e) Y(e, f) = K(e, f) √c(f)`. -/
theorem sqrt_cond_mul_transferCurrent (e f : V × V) :
    √(N.cond e.1 e.2) * N.transferCurrent e f =
      N.symmTransferCurrent e f * √(N.cond f.1 f.2) := by
  rw [transferCurrent_apply, symmTransferCurrent_def]
  linear_combination (-(√(N.cond e.1 e.2) * (N.voltage e.1 e.2 f.1 - N.voltage e.1 e.2 f.2))) *
    Real.mul_self_sqrt (N.nonneg f.1 f.2)

/-- A loop `e` has symmetrized transfer current `0`. -/
@[simp]
theorem symmTransferCurrent_self_left (a : V) (f : V × V) :
    N.symmTransferCurrent (a, a) f = 0 := by
  simp [symmTransferCurrent_def, voltage_self]

/-- The symmetrized transfer current across a loop `f` is `0`. -/
@[simp]
theorem symmTransferCurrent_self_right (e : V × V) (x : V) :
    N.symmTransferCurrent e (x, x) = 0 := by
  simp [symmTransferCurrent_def]

/-- The symmetrized transfer current from a pair `e` of zero conductance is `0`. -/
theorem symmTransferCurrent_eq_zero_of_cond_eq_zero_left {e : V × V} (he : N.cond e.1 e.2 = 0)
    (f : V × V) : N.symmTransferCurrent e f = 0 := by
  simp [symmTransferCurrent_def, he]

/-- The symmetrized transfer current across a pair `f` of zero conductance is `0`. -/
theorem symmTransferCurrent_eq_zero_of_cond_eq_zero_right {f : V × V} (hf : N.cond f.1 f.2 = 0)
    (e : V × V) : N.symmTransferCurrent e f = 0 := by
  simp [symmTransferCurrent_def, hf]

/-- On a disconnected network every symmetrized transfer current is `0`. -/
theorem symmTransferCurrent_eq_zero_of_not_connected (hN : ¬N.graph.Connected) (e f : V × V) :
    N.symmTransferCurrent e f = 0 := by
  simp [symmTransferCurrent_def, N.voltage_eq_zero_of_not_connected hN]

/-- Reversing `f` changes the sign of the symmetrized transfer current. -/
theorem symmTransferCurrent_swap_right (e f : V × V) :
    N.symmTransferCurrent e f.swap = -N.symmTransferCurrent e f := by
  rw [symmTransferCurrent_def, symmTransferCurrent_def, Prod.fst_swap, Prod.snd_swap,
    N.symm f.2 f.1]
  ring

/-- Reversing `e` changes the sign of the symmetrized transfer current. -/
theorem symmTransferCurrent_swap_left (e f : V × V) :
    N.symmTransferCurrent e.swap f = -N.symmTransferCurrent e f := by
  rw [symmTransferCurrent_comm, symmTransferCurrent_swap_right, symmTransferCurrent_comm]

/-- The symmetrized transfer current of a pair with itself: `K(e, e) = c(e) R(e.1 ↔ e.2)`. -/
theorem symmTransferCurrent_self (e : V × V) :
    N.symmTransferCurrent e e = N.cond e.1 e.2 * N.effResistance e.1 e.2 := by
  rw [symmTransferCurrent_def, voltage_apply_right, sub_zero, effResistance_def,
    Real.mul_self_sqrt (N.nonneg e.1 e.2)]

/-- The symmetrized transfer current as a rescaled transfer current:
`K(e, f) = √(c(e) / c(f)) Y(e, f)`. No positivity is assumed: if `c(f) = 0`, both sides are
`0`. -/
theorem symmTransferCurrent_eq_sqrt_div_mul_transferCurrent (e f : V × V) :
    N.symmTransferCurrent e f =
      √(N.cond e.1 e.2 / N.cond f.1 f.2) * N.transferCurrent e f := by
  by_cases hf : N.cond f.1 f.2 = 0
  · simp [N.symmTransferCurrent_eq_zero_of_cond_eq_zero_right hf,
      N.transferCurrent_eq_zero_of_cond_eq_zero hf]
  have hs : √(N.cond f.1 f.2) ≠ 0 := (Real.sqrt_ne_zero (N.nonneg _ _)).2 hf
  rw [Real.sqrt_div' _ (N.nonneg _ _), div_mul_eq_mul_div, sqrt_cond_mul_transferCurrent,
    mul_div_cancel_right₀ _ hs]

/-- **The projection identity for the symmetrized transfer current**: on every network, for
ordered pairs `e` and `f`, `½ ∑_{x, y} K(e, (x, y)) K((x, y), f) = K(e, f)`, where the sum runs
over all ordered pairs. It is the projection identity for `Y` conjugated by the diagonal
similarity `sqrt_cond_mul_transferCurrent`. -/
theorem sum_symmTransferCurrent_mul_symmTransferCurrent (e f : V × V) :
    (1 / 2 : ℝ) * ∑ x, ∑ y, N.symmTransferCurrent e (x, y) * N.symmTransferCurrent (x, y) f =
      N.symmTransferCurrent e f := by
  by_cases hf : N.cond f.1 f.2 = 0
  · simp [N.symmTransferCurrent_eq_zero_of_cond_eq_zero_right hf]
  refine mul_right_cancel₀ ((Real.sqrt_ne_zero (N.nonneg _ _)).2 hf) ?_
  have h (x y : V) : N.symmTransferCurrent e (x, y) * N.symmTransferCurrent (x, y) f *
      √(N.cond f.1 f.2) =
        √(N.cond e.1 e.2) * (N.transferCurrent e (x, y) * N.transferCurrent (x, y) f) := by
    linear_combination
      (-N.symmTransferCurrent e (x, y)) * N.sqrt_cond_mul_transferCurrent (x, y) f -
        N.transferCurrent (x, y) f * N.sqrt_cond_mul_transferCurrent e (x, y)
  simp only [mul_assoc (1 / 2 : ℝ), sum_mul, h, ← mul_sum]
  rw [mul_left_comm, sum_transferCurrent_mul_transferCurrent, sqrt_cond_mul_transferCurrent]

/-- **The symmetrized transfer current is positive semidefinite**, as a matrix indexed by the
ordered pairs of vertices: by its projection identity it is half its own Gram matrix. -/
theorem posSemidef_symmTransferCurrent : (Matrix.of N.symmTransferCurrent).PosSemidef := by
  have h : Matrix.of N.symmTransferCurrent =
      (1 / 2 : ℝ) • (Matrix.of N.symmTransferCurrent * (Matrix.of N.symmTransferCurrent)ᴴ) := by
    ext e f
    rw [of_apply, ← sum_symmTransferCurrent_mul_symmTransferCurrent]
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fintype.sum_prod_type]
    simp [N.symmTransferCurrent_comm _ f]
  rw [h]
  exact (posSemidef_self_mul_conjTranspose _).smul (by norm_num)

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- The minor of the transfer-current matrix on a family `e` of ordered pairs is the minor of the
symmetrized transfer current on `e`. For pairs of positive conductance the two matrices are
similar; if some `e i` has conductance `0`, the column `i` of the first and the row `i` of the
second vanish, and both minors are `0`. -/
theorem det_transferCurrent_eq_det_symmTransferCurrent (e : ι → V × V) :
    (Matrix.of fun i j => N.transferCurrent (e i) (e j)).det =
      (Matrix.of fun i j => N.symmTransferCurrent (e i) (e j)).det := by
  by_cases hc : ∀ i, N.cond (e i).1 (e i).2 ≠ 0
  · have hd : (∏ i, √(N.cond (e i).1 (e i).2)) ≠ 0 :=
      prod_ne_zero_iff.2 fun i _ => (Real.sqrt_ne_zero (N.nonneg _ _)).2 (hc i)
    have h : diagonal (fun i => √(N.cond (e i).1 (e i).2)) *
        Matrix.of (fun i j => N.transferCurrent (e i) (e j)) =
        Matrix.of (fun i j => N.symmTransferCurrent (e i) (e j)) *
          diagonal (fun i => √(N.cond (e i).1 (e i).2)) := by
      ext i j
      simp [sqrt_cond_mul_transferCurrent]
    have := congrArg det h
    rw [det_mul, det_mul, det_diagonal, mul_comm (det _)] at this
    exact mul_left_cancel₀ hd this
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  rw [det_eq_zero_of_column_eq_zero i fun j => N.transferCurrent_eq_zero_of_cond_eq_zero hi _,
    det_eq_zero_of_row_eq_zero i fun j => N.symmTransferCurrent_eq_zero_of_cond_eq_zero_left hi _]

/-- The minors of the transfer-current matrix are nonnegative: on every network, for every family
`e` of ordered pairs, `0 ≤ det (Y(e i, e j))_{i, j}`. -/
theorem det_transferCurrent_nonneg (e : ι → V × V) :
    0 ≤ (Matrix.of fun i j => N.transferCurrent (e i) (e j)).det := by
  rw [det_transferCurrent_eq_det_symmTransferCurrent]
  exact (N.posSemidef_symmTransferCurrent.submatrix e).det_nonneg

/-- **The Hadamard--Fischer inequality for transfer currents**: on every network, for families
`e₁` and `e₂` of ordered pairs, the minor of the transfer-current matrix on the concatenated
family is at most the product of the minors on `e₁` and on `e₂`. -/
theorem det_transferCurrent_sumElim_le (e₁ : ι → V × V) (e₂ : ι' → V × V) :
    (Matrix.of fun i j => N.transferCurrent (Sum.elim e₁ e₂ i) (Sum.elim e₁ e₂ j)).det ≤
      (Matrix.of fun i j => N.transferCurrent (e₁ i) (e₁ j)).det *
        (Matrix.of fun i j => N.transferCurrent (e₂ i) (e₂ j)).det := by
  simp only [det_transferCurrent_eq_det_symmTransferCurrent]
  exact (N.posSemidef_symmTransferCurrent.submatrix (Sum.elim e₁ e₂)).det_le_det_toBlocks

/-- **The Hadamard--Fischer inequality for transfer currents over disjoint sets**: on every
network, for a map `o` into ordered pairs and disjoint finite sets `S₁` and `S₂`, the minor of the
transfer-current matrix on the pairs `o i` with `i ∈ S₁ ∪ S₂` is at most the product of the minors
over `S₁` and over `S₂`. -/
theorem det_transferCurrent_union_le {α : Type*} [DecidableEq α] (o : α → V × V)
    {S₁ S₂ : Finset α} (h : Disjoint S₁ S₂) :
    (Matrix.of fun i j : ↥(S₁ ∪ S₂) => N.transferCurrent (o i) (o j)).det ≤
      (Matrix.of fun i j : S₁ => N.transferCurrent (o i) (o j)).det *
        (Matrix.of fun i j : S₂ => N.transferCurrent (o i) (o j)).det := by
  have ho (i : S₁ ⊕ S₂) : o (Equiv.Finset.union S₁ S₂ h i) =
      Sum.elim (fun i : S₁ => o i) (fun i : S₂ => o i) i := by
    cases i <;> simp
  rw [← det_submatrix_equiv_self (Equiv.Finset.union S₁ S₂ h)]
  simpa only [submatrix, of_apply, ho] using
    N.det_transferCurrent_sumElim_le (fun i : S₁ => o i) (fun i : S₂ => o i)

end Symmetrized

end TauCeti.ElectricalNetwork
