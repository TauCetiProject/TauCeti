/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ElectricalNetwork.Flow
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Combinatorics.ElectricalNetwork.ResistanceMetric
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# The transfer-current matrix

The transfer current `Y(e, f)` between two ordered pairs `e` and `f` of vertices is the unit
current from `e.1` to `e.2`, evaluated across `f` from `f.1` to `f.2`. It is
`c(f) (v_e(f.1) - v_e(f.2))`, where `v_e` is the voltage of the unit current from `e.1` to `e.2`.

By the four-point reciprocity of voltages, also `Y(e, f) = c(f) (v_f(e.1) - v_f(e.2))`. Green's
identity and the Poisson equation `L v_f = δ_{f.1} - δ_{f.2}` then give the projection identity
`½ ∑_{x, y} Y(e, (x, y)) Y((x, y), f) = Y(e, f)`, where the sum runs over all ordered pairs. In
the basis of the edges, `Y` is the matrix of the orthogonal projection onto the star space.

The same pairing `Y(e, f) = c(f) (v_e ⬝ᵥ L v_f)` with the positive semidefinite Laplacian `L`
shows that for every family `e` of ordered pairs the rescaled matrix
`K(i, j) = √(c(e i) / c(e j)) Y(e i, e j)` is a Gram matrix, hence positive semidefinite, and
for a finite family it has the same determinant as `Y_e = (Y(e i, e j))`. So `det Y_e ≥ 0`, and
by the Hadamard–Fischer inequality the determinant of `Y_e` over a disjoint union of two families
is at most the product of the two determinants. These are the principal minors that give the
joint inclusion probabilities of the uniform spanning tree, and the inequality is the negative
correlation of disjoint sets of edges.

## Main definitions

* `TauCeti.ElectricalNetwork.transferCurrent`: the transfer current `Y(e, f)`.

## Main statements

* `TauCeti.ElectricalNetwork.transferCurrent_self`: `Y(e, e) = c(e) R(e.1 ↔ e.2)`.
* `TauCeti.ElectricalNetwork.cond_mul_transferCurrent_comm`: the reciprocity law
  `c(e) Y(e, f) = c(f) Y(f, e)`.
* `TauCeti.ElectricalNetwork.sum_transferCurrent_mul_transferCurrent`: the projection identity.
* `TauCeti.ElectricalNetwork.posSemidef_sqrt_div_mul_transferCurrent`: the rescaled
  transfer-current matrix `K` of a family of ordered pairs is positive semidefinite.
* `TauCeti.ElectricalNetwork.det_transferCurrent_le_mul`: the Hadamard–Fischer inequality for
  transfer-current determinants, `det Y_e ≤ det Y_{e ∘ inl} · det Y_{e ∘ inr}` for a family `e`
  indexed by a sum type; `det_transferCurrent_union_le` is its form for disjoint finite sets.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016;
  corrected and updated paperback edition, author's version of 19 August 2026,
  `rdlyons.pages.iu.edu/prbtree/book.pdf`: §2.4, (2.11)-(2.12), pp. 34-35; the negative
  correlation of edges, §4.2, p. 108.
* R. Lyons, *Determinantal probability measures*, Publ. Math. IHÉS 98 (2003), 167-212;
  arXiv:math/0204325v4: the remark after Theorem 6.5, p. 21.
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

section Determinant

variable {ι ι₁ ι₂ : Type*} [Fintype ι] [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

/-- The rescaled transfer current `√(c(e) / c(f)) Y(e, f)` is the symmetric expression
`√c(e) √c(f) (v_e ⬝ᵥ L v_f)`. -/
private theorem sqrt_div_mul_transferCurrent (e f : V × V) :
    √(N.cond e.1 e.2 / N.cond f.1 f.2) * N.transferCurrent e f =
      √(N.cond e.1 e.2) * √(N.cond f.1 f.2) *
        (N.voltage e.1 e.2 ⬝ᵥ (N.laplacian *ᵥ N.voltage f.1 f.2)) := by
  have hf := N.nonneg f.1 f.2
  rw [transferCurrent_eq_cond_mul_dotProduct, Real.sqrt_div' _ hf, ← mul_assoc]
  congr 1
  rcases hf.eq_or_lt with h | -
  · simp [← h]
  · rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]

omit [Fintype ι] in
/-- **The rescaled transfer-current matrix is positive semidefinite.** For every family `e`
of ordered pairs, the matrix `K(i, j) = √(c(e i) / c(e j)) Y(e i, e j)` is positive
semidefinite: it is the Gram matrix `√c(e i) √c(e j) (v_{e i} ⬝ᵥ L v_{e j})` of the voltages for
the positive semidefinite Laplacian `L`. No connectivity is assumed. -/
theorem posSemidef_sqrt_div_mul_transferCurrent (e : ι → V × V) :
    (of fun i j => √(N.cond (e i).1 (e i).2 / N.cond (e j).1 (e j).2) *
      N.transferCurrent (e i) (e j)).PosSemidef := by
  let W : Matrix V ι ℝ := of fun x i => √(N.cond (e i).1 (e i).2) * N.voltage (e i).1 (e i).2 x
  have hK : (of fun i j => √(N.cond (e i).1 (e i).2 / N.cond (e j).1 (e j).2) *
      N.transferCurrent (e i) (e j)) = Wᴴ * N.laplacian * W := by
    have hcol (i : ι) : W.col i = √(N.cond (e i).1 (e i).2) • N.voltage (e i).1 (e i).2 := rfl
    ext i j
    rw [of_apply, sqrt_div_mul_transferCurrent, conjTranspose_mul_mul_apply, hcol, hcol]
    simp only [star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [hK]
  exact N.posSemidef_laplacian.conjTranspose_mul_mul_same W

/-- The rescaling by `√c` does not change the determinant: for every finite family `e` of ordered
pairs, the matrix `K(i, j) = √(c(e i) / c(e j)) Y(e i, e j)` has the same determinant as
`Y_e = (Y(e i, e j))`, including when some `e i` has conductance `0`. -/
theorem det_sqrt_div_mul_transferCurrent [DecidableEq ι] (e : ι → V × V) :
    (of fun i j => √(N.cond (e i).1 (e i).2 / N.cond (e j).1 (e j).2) *
      N.transferCurrent (e i) (e j)).det = (of fun i j => N.transferCurrent (e i) (e j)).det := by
  by_cases h : ∃ j, N.cond (e j).1 (e j).2 = 0
  · obtain ⟨j, hj⟩ := h
    rw [det_eq_zero_of_column_eq_zero j fun i => by
        simp [N.transferCurrent_eq_zero_of_cond_eq_zero hj],
      det_eq_zero_of_column_eq_zero j fun i => by
        simp [N.transferCurrent_eq_zero_of_cond_eq_zero hj]]
  simp only [not_exists] at h
  have hK : (of fun i j => √(N.cond (e i).1 (e i).2 / N.cond (e j).1 (e j).2) *
      N.transferCurrent (e i) (e j)) = diagonal (fun i => √(N.cond (e i).1 (e i).2)) *
        (of fun i j => N.transferCurrent (e i) (e j)) *
          diagonal (fun j => (√(N.cond (e j).1 (e j).2))⁻¹) := by
    ext i j
    simp only [of_apply, mul_diagonal, diagonal_mul]
    rw [Real.sqrt_div' _ (N.nonneg _ _), div_eq_mul_inv]
    ring
  have hd (i : ι) : √(N.cond (e i).1 (e i).2) ≠ 0 :=
    Real.sqrt_ne_zero'.2 ((N.nonneg _ _).lt_of_ne' (h i))
  rw [hK, det_conj_of_mul_eq_one] <;> simp [diagonal_mul_diagonal, hd]

/-- **Transfer-current determinants are nonnegative.** For every finite family `e` of ordered
pairs, `det (Y(e i, e j)) ≥ 0`. No connectivity is assumed. -/
theorem det_transferCurrent_nonneg [DecidableEq ι] (e : ι → V × V) :
    0 ≤ (of fun i j => N.transferCurrent (e i) (e j)).det := by
  rw [← det_sqrt_div_mul_transferCurrent]
  exact (N.posSemidef_sqrt_div_mul_transferCurrent e).det_nonneg

/-- **The Hadamard–Fischer inequality for transfer currents.** For a finite family `e` of ordered
pairs indexed by a sum `ι₁ ⊕ ι₂`, the determinant of `Y_e = (Y(e i, e j))` is at most the product
of the determinants of its two diagonal blocks. No connectivity is assumed, and the pairs need not
be distinct. -/
theorem det_transferCurrent_le_mul (e : ι₁ ⊕ ι₂ → V × V) :
    (of fun i j => N.transferCurrent (e i) (e j)).det ≤
      (of fun i j => N.transferCurrent (e (.inl i)) (e (.inl j))).det *
        (of fun i j => N.transferCurrent (e (.inr i)) (e (.inr j))).det := by
  rw [← det_sqrt_div_mul_transferCurrent, ← det_sqrt_div_mul_transferCurrent,
    ← det_sqrt_div_mul_transferCurrent]
  simpa only [toBlocks₁₁, toBlocks₂₂, of_apply] using
    (N.posSemidef_sqrt_div_mul_transferCurrent e).det_le_det_toBlocks

/-- **The Hadamard–Fischer inequality for transfer currents over disjoint sets.** For an
orientation map `o` into ordered pairs and disjoint finite sets `S₁`, `S₂`, the determinant of
the transfer currents `Y(o i, o j)` over `S₁ ∪ S₂` is at most the product of those over `S₁` and
over `S₂`. No connectivity is assumed. -/
theorem det_transferCurrent_union_le {α : Type*} [DecidableEq α] (o : α → V × V)
    {S₁ S₂ : Finset α} (h : Disjoint S₁ S₂) :
    (of fun i j : ↥(S₁ ∪ S₂) => N.transferCurrent (o i) (o j)).det ≤
      (of fun i j : S₁ => N.transferCurrent (o i) (o j)).det *
        (of fun i j : S₂ => N.transferCurrent (o i) (o j)).det := by
  rw [← det_submatrix_equiv_self (Equiv.Finset.union S₁ S₂ h)]
  simpa only [submatrix, of_apply, Equiv.Finset.union_inl, Equiv.Finset.union_inr] using
    N.det_transferCurrent_le_mul fun i => o (Equiv.Finset.union S₁ S₂ h i)

end Determinant

end TauCeti.ElectricalNetwork
