/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Algebra.BigOperators.Finset.Pairs

/-!
# Lagrange residue sums and derivative signs of nodal polynomials

For a finite family of distinct nodes `x : ι → K`, the nodal polynomial
`Lagrange.nodal Finset.univ x = ∏ j, (X - C (x j))` is the monic polynomial with simple roots
`x j`. Its derivative at a node `x i` evaluates to `∏ j ∈ univ.erase i, (x i - x j)`.

This file records the classical residue-sum identities over a field for the rational functions
`F / p` and `F / ((X - C c) * p)` with `deg F < deg p`. In a linearly ordered commutative ring it
records the signs of `p` above and below all the nodes, bounds for `p` and `p'` from the distances
to the nodes, and the alternating signs of `p'(x i)` when the nodes are strictly monotone or
antitone. For the nodes
`Q ^ i`, `0 ≤ i < n`, in a commutative ring it computes `p(0)` and `p'(1)`, the values that give the
order of `GL_n` over a field with `Q` elements.

## Main results

* `Lagrange.sum_eval_div_sub_mul_eval_derivative_nodal`: for `x` injective on `s`, `deg F < #s`,
  and `c ∉ x '' s`,
  `∑ i ∈ s, F.eval (x i) / ((x i - c) * (derivative (nodal s x)).eval (x i)) =
  -(F.eval c / (nodal s x).eval c)`.
* `Lagrange.sum_eval_div_eval_derivative_nodal`: for `x` injective on `s` and `deg F < #s`,
  `∑ i ∈ s, F.eval (x i) / (derivative (nodal s x)).eval (x i) = F.coeff (#s - 1)`.
* `Lagrange.eval_nodal_pos_of_forall_lt` and
  `Lagrange.neg_one_pow_card_mul_eval_nodal_pos_of_forall_gt`: the sign of the nodal polynomial
  above and below all the nodes.
* `Lagrange.one_le_abs_eval_nodal`, `Lagrange.abs_eval_nodal_le` and
  `Lagrange.one_le_abs_eval_derivative_nodal`: bounds for `p` and `p'` from the distances to the
  nodes.
* `Lagrange.neg_one_pow_mul_eval_derivative_nodal_pos_of_strictAnti` and
  `Lagrange.neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono`: positivity of
  `(-1) ^ i * (derivative (nodal univ x)).eval (x i)` and
  `(-1) ^ (M - 1 - i) * (derivative (nodal univ x)).eval (x i)` for strictly decreasing or
  increasing nodes `x : Fin M → K`.
* `Lagrange.eval_nodal_range_pow_at_zero` and `Lagrange.eval_derivative_nodal_range_pow_at_one`:
  for `p = ∏_{0 ≤ i < n} (X - Q ^ i)`, `p(0) = (-1) ^ n Q ^ binom(n, 2)`, and for `n = m + 1`,
  `p'(1) = (-1) ^ m ∏_{0 ≤ i < m} (Q ^ (i + 1) - 1)`.

## References

* J.-L. Lagrange, *Leçons élémentaires sur les mathématiques* (1795), Lecture V (Lagrange
  interpolation and residue identities).
* L. Alpöge, `New.DiscreteSeries.sum_eval_div_sub_mul_eval_derivative_nodal` in
  `src/Lib/General/Algebra/ResidueSums.lean`,
  <https://github.com/leanprover-community/riemann-hypothesis/tree/dba5aded4bf7>.
-/

public section

noncomputable section

open Finset Polynomial

namespace Lagrange

section Residues

variable {ι K : Type*} [Field K] {s : Finset ι} {x : ι → K} {F : K[X]}

/-- For nodes `x : ι → K` injective on `s : Finset ι`, `F` with `F.degree < #s`, and `c` not a
node in `s`, the sum of residues `F(x i) / ((x i - c) * p'(x i))` over `i ∈ s` equals
`-F(c) / p(c)`. -/
theorem sum_eval_div_sub_mul_eval_derivative_nodal (hx : Set.InjOn x s) {c : K}
    (hc : ∀ i ∈ s, c ≠ x i) (hdeg : F.degree < #s) :
    ∑ i ∈ s, F.eval (x i) / ((x i - c) * (derivative (nodal s x)).eval (x i)) =
      -(F.eval c / (nodal s x).eval c) := by
  classical
  have hval : F.eval c = (nodal s x).eval c *
      ∑ i ∈ s, nodalWeight s x i * (c - x i)⁻¹ * F.eval (x i) := by
    rw [← eval_interpolate_not_at_node _ hc, ← eq_interpolate hx hdeg]
  rw [hval, mul_div_cancel_left₀ _ (eval_nodal_not_at_node hc), ← sum_neg_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [nodalWeight_eq_eval_derivative_nodal hi, div_eq_mul_inv, ← neg_sub c (x i),
    neg_mul, inv_neg, mul_inv]
  ring

/-- For nodes `x : ι → K` injective on `s : Finset ι` and `F` with `F.degree < #s`, the sum of
`F(x i) / p'(x i)` over `i ∈ s`, where `p = nodal s x`, is the coefficient of `X ^ (#s - 1)` in
`F`: the sum of the residues of `F / p`. In particular it vanishes when `F.degree < #s - 1`. -/
theorem sum_eval_div_eval_derivative_nodal (hx : Set.InjOn x s) (hdeg : F.degree < #s) :
    ∑ i ∈ s, F.eval (x i) / (derivative (nodal s x)).eval (x i) = F.coeff (#s - 1) := by
  classical
  rw [coeff_eq_sum hx hdeg]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [eval_nodal_derivative_eval_node_eq hi, eval_nodal]

end Residues

section Signs

variable {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {M : ℕ} {x : Fin M → K}

/-- For strictly decreasing nodes `x 0 > x 1 > ...`,
`(-1) ^ i * (derivative (nodal univ x)).eval (x i)` is positive. -/
theorem neg_one_pow_mul_eval_derivative_nodal_pos_of_strictAnti (hx : StrictAnti x) (i : Fin M) :
    0 < (-1 : K) ^ (i : ℕ) * (derivative (nodal univ x)).eval (x i) := by
  have hsplit : (-1 : K) ^ (i : ℕ) * ∏ j ∈ univ.erase i, (x i - x j) =
      (∏ j ∈ Ioi i, (x i - x j)) * ∏ j ∈ Iio i, (x j - x i) := by
    rw [Finset.prod_erase_univ_eq_prod_Ioi_mul_prod_Iio i (fun j ↦ x i - x j), ← Fin.card_Iio,
      mul_left_comm, ← prod_neg]
    simp_rw [neg_sub]
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal, hsplit]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Ioi.1 hj)))
    (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Iio.1 hj)))

/-- For strictly increasing nodes `x 0 < ... < x (M - 1)`,
`(-1) ^ (M - 1 - i) * (derivative (nodal univ x)).eval (x i)` is positive. -/
theorem neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono (hx : StrictMono x) (i : Fin M) :
    0 < (-1 : K) ^ (M - 1 - (i : ℕ)) * (derivative (nodal univ x)).eval (x i) := by
  have hsplit : (-1 : K) ^ (M - 1 - (i : ℕ)) * ∏ j ∈ univ.erase i, (x i - x j) =
      (∏ j ∈ Ioi i, (x j - x i)) * ∏ j ∈ Iio i, (x i - x j) := by
    rw [Finset.prod_erase_univ_eq_prod_Ioi_mul_prod_Iio i (fun j ↦ x i - x j), ← Fin.card_Ioi,
      ← mul_assoc, ← prod_neg]
    simp_rw [neg_sub]
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal, hsplit]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Ioi.1 hj)))
    (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Iio.1 hj)))

variable {ι : Type*} {s : Finset ι} {v : ι → K} {c : K}

/-- At a point `c` above all the nodes, the nodal polynomial `∏ i ∈ s, (X - v i)` is positive. -/
theorem eval_nodal_pos_of_forall_lt (hc : ∀ i ∈ s, v i < c) : 0 < (nodal s v).eval c := by
  rw [eval_nodal]
  exact prod_pos fun i hi ↦ sub_pos.2 (hc i hi)

/-- At a point `c` below all the nodes, the nodal polynomial `∏ i ∈ s, (X - v i)` has the sign
`(-1) ^ #s`. -/
theorem neg_one_pow_card_mul_eval_nodal_pos_of_forall_gt (hc : ∀ i ∈ s, c < v i) :
    0 < (-1 : K) ^ #s * (nodal s v).eval c := by
  rw [eval_nodal, ← prod_const, ← prod_mul_distrib]
  exact prod_pos fun i hi ↦ by linarith [hc i hi]

/-- If every node is at distance at least `1` from `c`, the nodal polynomial has modulus at
least `1` at `c`. -/
theorem one_le_abs_eval_nodal (hc : ∀ i ∈ s, 1 ≤ |c - v i|) : 1 ≤ |(nodal s v).eval c| := by
  rw [eval_nodal, abs_prod]
  exact one_le_prod₀ hc

/-- If every node is at distance at most `D` from `c`, the nodal polynomial has modulus at most
`D ^ #s` at `c`. -/
theorem abs_eval_nodal_le {D : K} (hc : ∀ i ∈ s, |c - v i| ≤ D) :
    |(nodal s v).eval c| ≤ D ^ #s := by
  rw [eval_nodal, abs_prod, ← prod_const]
  exact prod_le_prod₀ (fun i _ ↦ abs_nonneg _) hc

/-- If the other nodes are at distance at least `1` from the node `v i`, the derivative of the
nodal polynomial has modulus at least `1` at `v i`. -/
theorem one_le_abs_eval_derivative_nodal {i : ι} (hi : i ∈ s)
    (hv : ∀ j ∈ s, j ≠ i → 1 ≤ |v i - v j|) :
    1 ≤ |(derivative (nodal s v)).eval (v i)| := by
  classical
  rw [eval_nodal_derivative_eval_node_eq hi]
  exact one_le_abs_eval_nodal fun j hj ↦ hv j (mem_of_mem_erase hj) (ne_of_mem_erase hj)

end Signs

section PowNodes

variable {R : Type*} [CommRing R]

/-- The nodal polynomial `∏_{0 ≤ i < n} (X - Q ^ i)` at the powers of `Q` takes the value
`(-1) ^ n Q ^ binom(n, 2)` at `0`. -/
theorem eval_nodal_range_pow_at_zero (Q : R) (n : ℕ) :
    (nodal (range n) fun i ↦ Q ^ i).eval 0 = (-1) ^ n * Q ^ n.choose 2 := by
  rw [eval_nodal]
  calc ∏ i ∈ range n, (0 - Q ^ i) = ∏ i ∈ range n, ((-1) * Q ^ i) :=
        prod_congr rfl fun _ _ ↦ by ring
    _ = _ := by
      rw [prod_mul_distrib, prod_const, card_range, prod_pow_eq_pow_sum, sum_range_id,
        Nat.choose_two_right]

/-- The derivative of the nodal polynomial `∏_{0 ≤ i ≤ n} (X - Q ^ i)` at the powers of `Q` takes
the value `(-1) ^ n ∏_{0 ≤ i < n} (Q ^ (i + 1) - 1)` at the node `1 = Q ^ 0`. -/
theorem eval_derivative_nodal_range_pow_at_one (Q : R) (n : ℕ) :
    (derivative (nodal (range (n + 1)) fun i ↦ Q ^ i)).eval 1 =
      (-1) ^ n * ∏ i ∈ range n, (Q ^ (i + 1) - 1) := by
  have h := eval_nodal_derivative_eval_node_eq (s := range (n + 1)) (v := fun i ↦ Q ^ i)
    (mem_range.2 n.succ_pos)
  rw [pow_zero] at h
  rw [h, eval_nodal, range_add_one', erase_insert (by simp), prod_map]
  calc ∏ i ∈ range n, (1 - Q ^ (i + 1)) = ∏ i ∈ range n, ((-1) * (Q ^ (i + 1) - 1)) :=
        prod_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [prod_mul_distrib, prod_const, card_range]

end PowNodes

end Lagrange
