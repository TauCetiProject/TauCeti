/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Algebra.Polynomial.Degree.Operations
import TauCeti.Algebra.Order.Ring.Abs
import TauCeti.Algebra.Ring.Parity
import TauCeti.Order.Fin.Interlacing

/-!
# Lagrange residue sums and derivative signs of nodal polynomials

For a finite family of distinct nodes `x : ι → K`, the nodal polynomial
`Lagrange.nodal Finset.univ x = ∏ j, (X - C (x j))` is the monic polynomial with simple roots
`x j`. Its derivative at a node `x i` evaluates to `∏ j ∈ univ.erase i, (x i - x j)`.

Mathlib's `Lagrange.coeff_eq_sum` is the residue-sum identity for `F / p` with `deg F < deg p`.
This file records the shifted identity over a field for `F / ((X - C c) * p)`, its
partial-fraction form for a further nodal polynomial `q` with nodes disjoint from those of `p`, and
the coefficient identity with the residues of `q F / (p q)`.
Over a domain `p'` and `p_i = nodal (s.erase i) x` do not vanish at a node `x i` distinct from the
others, and over any commutative ring `p(c) = (c - x i) p_i(c)`. Over any commutative ring it
writes `(-1) ^ #s p(c)` and the signed values `±p'(x i)` at nodes `x : Fin M → K` as products of
differences whose factors are nonnegative for ordered nodes. In a strictly ordered
commutative ring it records the signs of `p` above and below all the nodes and the alternating
signs of `p'(x i)` when the nodes are strictly monotone or antitone. In any linearly ordered
commutative ring it states these signs, for non-strict inequalities and monotone or antitone
nodes, as formulas for `|p(c)|`, `|p'(x i)|` and `|p'(x i) q(x i)|`, and bounds `p` and `p'` from
the distances to the nodes. In an ordered field, the Lagrange weights of `nodal univ y` at nodes
`x` strictly interlaced by the `y i` are positive.
For the nodes `Q ^ i`, `0 ≤ i < n`, in a commutative ring it computes `p(0)` and `p'(1)`, the
values that give the order of `GL_n` over a field with `Q` elements.
For nodes `v 0, …, v n` symmetric about `0` the nodal polynomial is even or odd according to the
parity of the number `n + 1` of nodes.
Over a field a Lagrange basis polynomial vanishes exactly when another label names the same
node, and adding its own label to the nodes does not change it. Mapping coefficients along a
ring homomorphism maps the nodes of nodal and Lagrange basis polynomials, so interpolation at
real nodes can be computed over `ℂ`. Over a field the
interpolant `q` of the Cauchy kernel `x ↦ (x - z)⁻¹` at nodes other than `z` satisfies
`(X - z) q = 1 - p / p(z)`, which gives its interpolation error exactly. A linear functional `L`
on `F[X]` that annihilates `p` times the polynomials of degree less than `k` is computed exactly, in
degree less than `#s + k`, by the interpolatory rule with the weights `L ℓ_i` of the Lagrange basis
polynomials; for `k = #s` this is a Gauss rule, whose weights are positive when `L` is positive on
squares.

## Main results

* `Lagrange.basisDivisor_mul_mul` and `Lagrange.basis_smul`: scaling the nodes composes the
  divisor or basis polynomial with inverse scaling.
* `Lagrange.sum_eval_div_sub_mul_eval_derivative_nodal`: for `x` injective on `s`, `deg F < #s`,
  and `c ∉ x '' s`,
  `∑ i ∈ s, F.eval (x i) / ((x i - c) * (derivative (nodal s x)).eval (x i)) =
  -(F.eval c / (nodal s x).eval c)`.
* `Lagrange.sum_eval_nodal_erase_mul_div_eval_derivative_mul_eval_nodal`: for a second family of
  nodes `y` on `t`, none equal to a node `x i`, `j ∈ t` and `deg F < #s`,
  `∑ i ∈ s, q_j(x i) F(x i) / (p'(x i) q(x i)) = -(F(y j) / p(y j))`, where `q = nodal t y` and
  `q_j = nodal (t.erase j) y`.
* `Lagrange.sum_eval_nodal_mul_div_eval_derivative_mul_eval_nodal`: for such a second family of
  nodes and `deg F < #s`, `∑ i ∈ s, q(x i) F(x i) / (p'(x i) q(x i)) = F.coeff (#s - 1)`.
* `Lagrange.eval_derivative_nodal_ne_zero` and `Lagrange.eval_nodal_eq_mul_eval_nodal_erase`:
  `p'(x i) ≠ 0` when `x i` differs from the other nodes, and `p(c) = (c - x i) p_i(c)`.
* `Lagrange.eval_derivative_nodal_univ_eq_prod_succAbove`: for nodes `x : Fin (n + 1) → R`,
  `p'(x i) = ∏ j, (x i - x (i.succAbove j))`.
* `Lagrange.eval_derivative_nodal_mul`: `(p q)'(x i) = p_i(x i) q(x i)` for a polynomial `q`.
* `Lagrange.natDegree_nodal_erase`, `Lagrange.degree_nodal_erase_lt` and
  `Lagrange.eval_nodal_erase_ne_zero`: `p_i` has degree `#s - 1 < #s`, and `p_i(x i) ≠ 0` when
  `x i` differs from the other nodes.
* `Lagrange.degree_prod_sub_C_prod_coeff_mul_nodal_lt`: a product of `#s` polynomials of degree
  at most one, minus `nodal s v` times the product of their coefficients of `X`, has degree less
  than `#s`.
* `Lagrange.eval_derivative_derivative_nodal`: at a node distinct from the others,
  `p''(x i) = 2 p'(x i) ∑ j ∈ s.erase i, (x i - x j)⁻¹`.
* `Lagrange.neg_one_pow_card_mul_eval_nodal_eq_prod`,
  `Lagrange.neg_one_pow_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio` and
  `Lagrange.neg_one_pow_sub_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio`: the sign
  factorisations `(-1) ^ #s p(c) = ∏ i ∈ s, (v i - c)` and
  `(-1) ^ i p'(x i) = ∏_{j > i} (x i - x j) ∏_{j < i} (x j - x i)`, with its mirror image.
* `Lagrange.eval_nodal_pos_of_forall_lt` and
  `Lagrange.neg_one_pow_card_mul_eval_nodal_pos_of_forall_gt`: the sign of the nodal polynomial
  above and below all the nodes; `Lagrange.abs_eval_nodal_of_forall_ge` is the second as a formula
  for `|p(c)|`, for `c` at or below all the nodes.
* `Lagrange.eval_nodal_nonneg_of_forall_le`: in an ordered commutative ring, the nodal polynomial
  is nonnegative at and above all the nodes.
* `Lagrange.pow_card_le_abs_eval_nodal`, `Lagrange.abs_eval_nodal_le` and
  `Lagrange.pow_card_sub_one_le_abs_eval_derivative_nodal`: bounds for `p` and `p'` from the
  distances to the nodes. `Lagrange.abs_prod_prod_erase_sub_le` bounds the product of all the
  differences `v i - v j`, `i ≠ j`, from the distances between the nodes.
* `Lagrange.neg_one_pow_mul_eval_derivative_nodal_pos_of_strictAnti` and
  `Lagrange.neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono`: positivity of
  `(-1) ^ i * (derivative (nodal univ x)).eval (x i)` and
  `(-1) ^ (M - 1 - i) * (derivative (nodal univ x)).eval (x i)` for strictly decreasing or
  increasing nodes `x : Fin M → K`; `Lagrange.abs_eval_derivative_nodal_of_antitone` and
  `Lagrange.abs_eval_derivative_nodal_of_monotone` state them as formulas for `|p'(x i)|` for
  decreasing or increasing nodes, and
  `Lagrange.abs_eval_derivative_nodal_mul_eval_nodal_of_antitone` combines the first with the
  sign of a second nodal polynomial `q` whose nodes lie at or above `x i`, as a formula for
  `|p'(x i) q(x i)|`.
* `Lagrange.eval_derivative_nodal_castSucc_mul_eval_derivative_nodal_succ_neg`: for strictly
  increasing nodes, `p'` has opposite signs at two consecutive nodes.
* `Lagrange.basis_eq_zero_iff`: over a field, `basis s v i = 0` exactly when some `j ∈ s`,
  `j ≠ i`, has `v j = v i`.
* `Lagrange.basis_insert_self`: adding the label `i` to `s` leaves `basis s v i` unchanged.
* `Lagrange.eval_basis`: the value of `basis s v i` at any point `z` is
  `∏ j ∈ s.erase i, (z - v j) / (v i - v j)`.
* `Lagrange.map_nodal` and `Lagrange.map_basis`: mapping coefficients along a ring homomorphism
  maps the nodes.
* `Lagrange.eval_map_nodal` and `Lagrange.eval_map_basis`: with the nodes mapped, the value at
  the image of a point is the image of the value.
* `Polynomial.exists_map_eq_of_forall_eval_mem_range`: a polynomial over a commutative ring taking
  values in the image of a field `F` at the images of more elements of `F` than its degree is the
  image of a polynomial over `F`.
* `Lagrange.eval_basis_id_self` and `Lagrange.eval_basis_id_of_ne`: `Lagrange.eval_basis_self`
  and `Lagrange.eval_basis_of_ne` for nodes `s : Finset F` taken as themselves, stated at `μ`
  rather than `id μ` so that they rewrite.
* `Lagrange.X_sub_C_mul_interpolate_inv_sub`: for `v` injective on `s` and `z` not a node,
  `(X - C z) * interpolate s v (fun i ↦ (v i - z)⁻¹) = 1 - C (p(z))⁻¹ * p`.
* `Lagrange.interpolate_pow_card`: for `v` injective on `s`,
  `interpolate s v (fun i ↦ v i ^ #s) = X ^ #s - p`, so interpolating `x ↦ x ^ #s` at the nodes
  errs by exactly the nodal polynomial.
* `Lagrange.modByMonic_nodal_eq_interpolate`: for `v` injective on `s`, the remainder
  `f %ₘ nodal s v` is the interpolant of `f` at the nodes.
* `Lagrange.apply_eq_sum_apply_basis_mul_eval` and `Lagrange.apply_basis_pos`: if a linear
  functional `L` on `F[X]` annihilates `nodal s v` times every polynomial of degree less than `k`,
  the rule `∑ i ∈ s, L (basis s v i) * q(v i)` computes `L q` for `deg q < #s + k`; if moreover
  `#s ≤ k + 1` and `L` is positive on the squares of the nonzero polynomials of degree less than
  `#s`, its weights are positive.
* `Lagrange.exists_map_eq_prod_prod_erase_sub_mul_eval_interpolate`: the product of all the
  differences `v i - v j`, `i ≠ j`, clears the denominators of the values of the interpolant of
  data coming from a commutative ring; for integer data,
  `Lagrange.one_le_abs_prod_prod_erase_sub_mul_sub_eval_interpolate` deduces that a nonzero
  interpolation error at an integer, times this product, is at least `1` in absolute value.
* `Lagrange.eval_nodal_range_pow_at_zero` and `Lagrange.eval_derivative_nodal_range_pow_at_one`:
  for `p = ∏_{0 ≤ i < n} (X - Q ^ i)`, `p(0) = (-1) ^ n Q ^ binom(n, 2)`, and for `n = m + 1`,
  `p'(1) = (-1) ^ m ∏_{0 ≤ i < m} (Q ^ (i + 1) - 1)`.
* `Lagrange.eval_nodal_range_at_neg_of_symm`: for nodes `v 0, …, v n` symmetric about `0`
  (`v (n - j) = -v j`), `p(-c) = (-1) ^ (n + 1) p(c)`.
* `Lagrange.sum_aeval_basis_mul_algebraMap_eval` and `Lagrange.sum_aeval_basis_mul_algebraMap_pow`:
  evaluating the Lagrange interpolation identity at an element `t` of a `K`-algebra `A`, and its
  monomial specialization `∑ i ∈ s, aeval t (basis s x i) * algebraMap K A (x i) ^ j = t ^ j`
  for `j < #s`, and its coefficients `Lagrange.sum_coeff_basis_mul_pow`: the coefficients of the
  Lagrange basis invert the Vandermonde matrix of the nodes, on both sides
  (`Lagrange.sum_range_coeff_basis_mul_pow`).
* `Lagrange.sum_prod_erase_prod_one_sub_div`: Good’s identity for a nonempty family of
  nonzero nodes.
* `Lagrange.sum_prod_mul_sub_div_sub_eq_geom_sum`: for distinct nodes, the coefficients
  `∏_{k ≠ i} (t xᵢ - x_k) / (xᵢ - x_k)` of Macdonald's first difference operator sum to
  `∑_{n < #s} tⁿ`.
* `Lagrange.prod_sub_mul_div_one_sub_mul`: for distinct `y j` and `w yⱼ ≠ 1`, the partial
  fraction expansion
  `∏ⱼ (t - w yⱼ) / (1 - w yⱼ) = t ^ #u + (t - 1) ∑ⱼ A_j(y; t) w yⱼ / (1 - w yⱼ)` with
  `A_j(y; t) = ∏_{k ≠ j} (t yⱼ - y_k) / (yⱼ - y_k)`.
* `Lagrange.coeff_basis_card_sub_one` and `Lagrange.coeff_interpolate_card_sub_one`: the
  coefficient of `X ^ (#s - 1)` of a Lagrange basis polynomial is its nodal weight, and that of
  the interpolant is `∑ i ∈ s, r i * nodalWeight s v i`; no injectivity of the nodes is needed.
* `Lagrange.nodalWeight_univ_succ` and `Lagrange.nodalWeight_univ_castSucc`: the nodal weights of
  nodes `x : Fin (n + 2) → F` in terms of those of `Fin.tail x` and of `Fin.init x`.
* `Lagrange.nodalWeight_mul_eval_nodal_pos`: for nodes `y` strictly interlacing `x`,
  `x (i + 1) < y i < x i`, the Lagrange weights `nodalWeight univ x j * (nodal univ y).eval (x j)`
  of `nodal univ y` are positive.

## References

* I. J. Good, *Short proof of a conjecture by Dyson*, J. Math. Phys. 11 (1970), 1884, and
  G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Theorem 8.8.1.
  `Lagrange.sum_prod_erase_prod_one_sub_div` restates Good's identity without inverses,
  adapted from B. Braams, [lean-DLMF](https://github.com/bjbraams/lean-DLMF),
  `DLMF/Gamma/Multidimensional/Dyson.lean`, `sum_recip_dysonRow_one`.

* S. Bossoney and M. Troyanov, *A direct approach to Hermite interpolation*, arXiv:2607.17998,
  eqs. (4.3)–(4.4): the interpolation error of a Cauchy kernel.
* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, Theorems 1.45–1.46, pp. 21–23: exactness and positivity of interpolatory and Gauss rules.
* J.-L. Lagrange, *Leçons élémentaires sur les mathématiques* (1795), Lecture V (Lagrange
  interpolation and residue identities).
* L. Alpöge, `New.DiscreteSeries.sum_eval_div_sub_mul_eval_derivative_nodal` in
  `src/Lib/General/Algebra/ResidueSums.lean`,
  <https://github.com/leanprover-community/riemann-hypothesis/tree/dba5aded4bf7>.
* The shorter formal proof of the Riemann hypothesis for Dirichlet `L`-functions,
  <https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh>
  (Apache 2.0), `src/New/Appendix/DiscreteSeries/StationaryPosition.lean`: the signs and bounds of
  nodal polynomials generalise `New.DiscreteSeries.AreOppositeNodes.neg_one_pow_mul_eval_nodal_pos`,
  `New.DiscreteSeries.AreOppositeNodes.eval_nodal_pos`, `New.DiscreteSeries.abs_eval_nodal_le`
  and `New.DiscreteSeries.one_le_abs_derivative_nodal`, the factorisation
  `New.DiscreteSeries.eval_nodal_eq_mul_erase`, and the residue sum with a second family of nodes
  the computation of `New.DiscreteSeries.AreOppositeNodes.alternatingSignForm_polyVec_nodal_erase`.
* The same repository (`commit 72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `src/Lib/General/Combinatorics.lean`: `Lagrange.sum_aeval_basis_mul_algebraMap_eval` and
  `Lagrange.sum_aeval_basis_mul_algebraMap_pow` are adapted from
  `New.Variety.sum_aeval_lagrange_basis_mul_C_pow`.
-/

public section

noncomputable section

open Finset Polynomial

namespace Lagrange

/-- Scaling both nodes of a Lagrange divisor composes it with the inverse scaling. -/
theorem basisDivisor_mul_mul {K : Type*} [Field K] {s x y : K} (hs : s ≠ 0) :
    basisDivisor (s * x) (s * y) =
      (basisDivisor x y).comp (Polynomial.C s⁻¹ * Polynomial.X) := by
  rw [basisDivisor, basisDivisor, Polynomial.mul_comp,
    Polynomial.sub_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [show s * x - s * y = s * (x - y) by ring, mul_inv,
    Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_comp]
  calc
    _ = Polynomial.C (x - y)⁻¹ *
        (Polynomial.C s⁻¹ * Polynomial.X - (Polynomial.C s⁻¹ * Polynomial.C s) *
          Polynomial.C y) := by ring
    _ = _ := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hs, map_one, one_mul]

/-- Scaling Lagrange nodes composes the basis polynomial with the inverse scaling. -/
theorem basis_smul {K ι : Type*} [Field K] [DecidableEq ι]
    {s : Finset ι} {c : K} (hc : c ≠ 0) (lam : ι → K) (k : ι) :
    Lagrange.basis s (c • lam) k =
      (Lagrange.basis s lam k).comp (Polynomial.C c⁻¹ * Polynomial.X) := by
  simp only [Lagrange.basis, Pi.smul_apply, smul_eq_mul]
  rw [Polynomial.prod_comp]
  exact Finset.prod_congr rfl fun j _ => basisDivisor_mul_mul hc

section Ring

variable {ι R : Type*} [CommRing R] {s : Finset ι} {v : ι → R}

/-- Splitting off the node `v i`: `p(c) = (c - v i) p_i(c)` for `p = nodal s v` and
`p_i = nodal (s.erase i) v`. -/
theorem eval_nodal_eq_mul_eval_nodal_erase [DecidableEq ι] {i : ι} (hi : i ∈ s) (c : R) :
    (nodal s v).eval c = (c - v i) * (nodal (s.erase i) v).eval c := by
  rw [nodal_eq_mul_nodal_erase hi, eval_mul, eval_sub, eval_X, eval_C]

/-- At a node `v i` of `p = nodal s v`, the derivative of a multiple `p q` is
`p_i(v i) q(v i)`, for `p_i = nodal (s.erase i) v`. -/
theorem eval_derivative_nodal_mul [DecidableEq ι] {i : ι} (hi : i ∈ s) (q : R[X]) :
    (derivative (nodal s v * q)).eval (v i) =
      (nodal (s.erase i) v).eval (v i) * q.eval (v i) := by
  rw [derivative_mul, eval_add, eval_mul, eval_mul, eval_nodal_at_node hi, zero_mul, add_zero,
    eval_nodal_derivative_eval_node_eq hi]

/-- The nodal polynomial of the other nodes does not vanish at a node `v i` that differs from the
other nodes. -/
theorem eval_nodal_erase_ne_zero [Nontrivial R] [NoZeroDivisors R] [DecidableEq ι] {i : ι}
    (hv : ∀ j ∈ s, j ≠ i → v i ≠ v j) : (nodal (s.erase i) v).eval (v i) ≠ 0 :=
  eval_nodal_not_at_node fun j hj ↦ hv j (mem_of_mem_erase hj) (ne_of_mem_erase hj)

/-- The derivative of the nodal polynomial does not vanish at a node `v i` that differs from the
other nodes. -/
theorem eval_derivative_nodal_ne_zero [Nontrivial R] [NoZeroDivisors R] {i : ι} (hi : i ∈ s)
    (hv : ∀ j ∈ s, j ≠ i → v i ≠ v j) : (derivative (nodal s v)).eval (v i) ≠ 0 := by
  classical
  rw [eval_nodal_derivative_eval_node_eq hi]
  exact eval_nodal_erase_ne_zero hv

/-- At a node `v i` of a tuple, the derivative of the nodal polynomial is the product of the
differences from `v i` to the other nodes, indexed by `Fin.succAbove i`. -/
theorem eval_derivative_nodal_univ_eq_prod_succAbove {n : ℕ} (v : Fin (n + 1) → R)
    (i : Fin (n + 1)) :
    (derivative (nodal univ v)).eval (v i) = ∏ j, (v i - v (i.succAbove j)) := by
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal,
    ← Fin.prod_univ_succAbove_eq_erase]

/-- Removing one node lowers the degree of the nodal polynomial by one. -/
theorem natDegree_nodal_erase [Nontrivial R] [DecidableEq ι] {i : ι} (hi : i ∈ s) :
    (nodal (s.erase i) v).natDegree = #s - 1 := by
  rw [natDegree_nodal, card_erase_of_mem hi]

/-- Removing one node gives a nodal polynomial of degree less than the number of nodes. -/
theorem degree_nodal_erase_lt [DecidableEq ι] {i : ι} (hi : i ∈ s) :
    (nodal (s.erase i) v).degree < #s := by
  nontriviality R
  rw [degree_nodal, card_erase_of_mem hi]
  exact_mod_cast Nat.sub_lt (card_pos.2 ⟨i, hi⟩) one_pos

/-- A product of `#s` polynomials of degree at most one, minus the multiple of `nodal s v` by the
product of their coefficients of `X`, has degree less than `#s`. This is the degree hypothesis of
`Lagrange.sum_eval_div_sub_mul_eval_derivative_nodal` for that difference. -/
theorem degree_prod_sub_C_prod_coeff_mul_nodal_lt {κ : Type*} {u : Finset κ} {f : κ → R[X]}
    (hf : ∀ j ∈ u, (f j).natDegree ≤ 1) (hcard : #u = #s) :
    (∏ j ∈ u, f j - C (∏ j ∈ u, (f j).coeff 1) * nodal s v).degree < #s := by
  nontriviality R
  have hle : (∏ j ∈ u, f j).natDegree ≤ (nodal s v).natDegree := by
    rw [natDegree_nodal, ← hcard]
    exact (natDegree_prod_le _ _).trans ((sum_le_sum hf).trans (by simp))
  have hc : (∏ j ∈ u, f j).coeff #s = ∏ j ∈ u, (f j).coeff 1 := by
    rw [← hcard, ← coeff_prod_of_natDegree_le u f 1 hf, mul_one]
  have h := nodal_monic.degree_sub_C_coeff_mul_lt hle
  rwa [natDegree_nodal, hc] at h

end Ring

section Residues

variable {ι K : Type*} [Field K] {s : Finset ι} {x : ι → K} {F : K[X]}

/-- At a node distinct from the others, the second derivative of the nodal polynomial is
twice its first derivative times the sum of the reciprocal differences from that node.
This is the identity used in Stieltjes' electrostatic argument (Szegő,
*Orthogonal Polynomials*, §6.7). -/
theorem eval_derivative_derivative_nodal [DecidableEq ι] {i : ι} (hi : i ∈ s)
    (hx : ∀ j ∈ s, j ≠ i → x i ≠ x j) :
    (derivative (derivative (nodal s x))).eval (x i) =
      2 * (derivative (nodal s x)).eval (x i) * ∑ j ∈ s.erase i, (x i - x j)⁻¹ := by
  calc
    _ = 2 * (derivative (nodal (s.erase i) x)).eval (x i) := by
      rw [nodal_eq_mul_nodal_erase hi]
      simp only [derivative_mul, map_add, map_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, two_mul]
    _ = _ := by
      rw [eval_nodal_derivative_eval_node_eq hi, mul_assoc]
      congr 1
      rw [derivative_nodal, eval_finsetSum, mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hne := sub_ne_zero.mpr (hx j (mem_of_mem_erase hj) (ne_of_mem_erase hj))
      rw [eval_nodal_eq_mul_eval_nodal_erase hj, mul_right_comm, mul_inv_cancel₀ hne, one_mul]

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

/-- For nodes `x : ι → K` injective on `s`, a second family of nodes `y : κ → K` on `t : Finset κ`
none of which is a node `x i`, `j ∈ t` and `F` with `F.degree < #s`, the sum over `i ∈ s` of
`q_j(x i) F(x i) / (p'(x i) q(x i))` is `-(F(y j) / p(y j))`, where `p = nodal s x`,
`q = nodal t y` and `q_j = nodal (t.erase j) y`: as `q = (X - y j) q_j`, these are the residues of
`F / ((X - y j) p)` at the nodes `x i`. -/
theorem sum_eval_nodal_erase_mul_div_eval_derivative_mul_eval_nodal {κ : Type*} [DecidableEq κ]
    {t : Finset κ} {y : κ → K} {j : κ} (hx : Set.InjOn x s) (hxy : ∀ i ∈ s, ∀ k ∈ t, x i ≠ y k)
    (hj : j ∈ t) (hdeg : F.degree < #s) :
    ∑ i ∈ s, (nodal (t.erase j) y).eval (x i) * F.eval (x i) /
        ((derivative (nodal s x)).eval (x i) * (nodal t y).eval (x i)) =
      -(F.eval (y j) / (nodal s x).eval (y j)) := by
  rw [← sum_eval_div_sub_mul_eval_derivative_nodal hx (fun i hi ↦ (hxy i hi j hj).symm) hdeg]
  refine sum_congr rfl fun i hi ↦ ?_
  have hq : (nodal (t.erase j) y).eval (x i) ≠ 0 :=
    eval_nodal_not_at_node fun k hk ↦ hxy i hi k (mem_of_mem_erase hk)
  have hsub : x i - y j ≠ 0 := sub_ne_zero.2 (hxy i hi j hj)
  rw [eval_nodal_eq_mul_eval_nodal_erase hj]
  field_simp

/-- For nodes `x : ι → K` injective on `s`, a second family of nodes `y : κ → K` on `t : Finset κ`
none of which is a node `x i`, and `F` with `F.degree < #s`, the sum over `i ∈ s` of
`q(x i) F(x i) / (p'(x i) q(x i))` is the coefficient of `X ^ (#s - 1)` in `F`, where
`p = nodal s x` and `q = nodal t y`: the factor `q(x i)` cancels, leaving the residue sum of
`Lagrange.coeff_eq_sum`. -/
theorem sum_eval_nodal_mul_div_eval_derivative_mul_eval_nodal {κ : Type*} {t : Finset κ}
    {y : κ → K} (hx : Set.InjOn x s) (hxy : ∀ i ∈ s, ∀ k ∈ t, x i ≠ y k)
    (hdeg : F.degree < #s) :
    ∑ i ∈ s, (nodal t y).eval (x i) * F.eval (x i) /
        ((derivative (nodal s x)).eval (x i) * (nodal t y).eval (x i)) =
      F.coeff (#s - 1) := by
  classical
  rw [coeff_eq_sum hx hdeg]
  refine sum_congr rfl fun i hi ↦ ?_
  have hq : (nodal t y).eval (x i) ≠ 0 := eval_nodal_not_at_node fun k hk ↦ hxy i hi k hk
  rw [eval_nodal_derivative_eval_node_eq hi, eval_nodal (s := s.erase i)]
  field_simp

end Residues

section Signs

variable {K : Type*} [CommRing K] {M : ℕ} {x : Fin M → K}

/-- The sign split of `p'(x i)` adapted to decreasing nodes `x : Fin M → K`:
`(-1) ^ i p'(x i) = ∏_{j > i} (x i - x j) * ∏_{j < i} (x j - x i)`, where every factor is
nonnegative when `x` is antitone. -/
theorem neg_one_pow_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio (i : Fin M) :
    (-1 : K) ^ (i : ℕ) * (derivative (nodal univ x)).eval (x i) =
      (∏ j ∈ Ioi i, (x i - x j)) * ∏ j ∈ Iio i, (x j - x i) := by
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal,
    Finset.prod_erase_univ_eq_prod_Ioi_mul_prod_Iio i (fun j ↦ x i - x j), ← Fin.card_Iio,
    mul_left_comm, ← prod_neg]
  simp_rw [neg_sub]

/-- The sign split of `p'(x i)` adapted to increasing nodes `x : Fin M → K`:
`(-1) ^ (M - 1 - i) p'(x i) = ∏_{j > i} (x j - x i) * ∏_{j < i} (x i - x j)`, where every factor
is nonnegative when `x` is monotone. -/
theorem neg_one_pow_sub_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio (i : Fin M) :
    (-1 : K) ^ (M - 1 - (i : ℕ)) * (derivative (nodal univ x)).eval (x i) =
      (∏ j ∈ Ioi i, (x j - x i)) * ∏ j ∈ Iio i, (x i - x j) := by
  rw [eval_nodal_derivative_eval_node_eq (mem_univ i), eval_nodal,
    Finset.prod_erase_univ_eq_prod_Ioi_mul_prod_Iio i (fun j ↦ x i - x j), ← Fin.card_Ioi,
    ← mul_assoc, ← prod_neg]
  simp_rw [neg_sub]

variable {ι : Type*} {s : Finset ι} {v : ι → K} {c : K}

/-- The sign of the nodal polynomial at `c`: `(-1) ^ #s p(c) = ∏ i ∈ s, (v i - c)`. -/
theorem neg_one_pow_card_mul_eval_nodal_eq_prod (s : Finset ι) (v : ι → K) (c : K) :
    (-1 : K) ^ #s * (nodal s v).eval c = ∏ i ∈ s, (v i - c) := by
  rw [eval_nodal, ← prod_const, ← prod_mul_distrib]
  simp_rw [neg_one_mul, neg_sub]

section IsStrictOrderedRing

variable [PartialOrder K] [IsStrictOrderedRing K]

/-- For strictly decreasing nodes `x 0 > x 1 > ...`,
`(-1) ^ i * (derivative (nodal univ x)).eval (x i)` is positive. -/
theorem neg_one_pow_mul_eval_derivative_nodal_pos_of_strictAnti (hx : StrictAnti x) (i : Fin M) :
    0 < (-1 : K) ^ (i : ℕ) * (derivative (nodal univ x)).eval (x i) := by
  rw [neg_one_pow_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Ioi.1 hj)))
    (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Iio.1 hj)))

/-- For strictly increasing nodes `x 0 < ... < x (M - 1)`,
`(-1) ^ (M - 1 - i) * (derivative (nodal univ x)).eval (x i)` is positive. -/
theorem neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono (hx : StrictMono x) (i : Fin M) :
    0 < (-1 : K) ^ (M - 1 - (i : ℕ)) * (derivative (nodal univ x)).eval (x i) := by
  rw [neg_one_pow_sub_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio]
  exact mul_pos (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Ioi.1 hj)))
    (prod_pos fun j hj ↦ sub_pos.2 (hx (mem_Iio.1 hj)))

/-- For strictly increasing nodes, the derivative of the nodal polynomial has opposite signs at two
consecutive nodes. -/
theorem eval_derivative_nodal_castSucc_mul_eval_derivative_nodal_succ_neg {n : ℕ}
    {x : Fin (n + 1) → K} (hx : StrictMono x) (i : Fin n) :
    (derivative (nodal univ x)).eval (x i.castSucc) *
      (derivative (nodal univ x)).eval (x i.succ) < 0 := by
  have h := mul_pos (neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono hx i.castSucc)
    (neg_one_pow_mul_eval_derivative_nodal_pos_of_strictMono hx i.succ)
  -- The two signs are `(-1) ^ (m + 1)` and `(-1) ^ m` for `m = n - (i + 1)`.
  have hi : n + 1 - 1 - (i.castSucc : ℕ) = n + 1 - 1 - (i.succ : ℕ) + 1 := by
    simp only [Fin.val_castSucc, Fin.val_succ]
    omega
  rw [hi, mul_mul_mul_comm, TauCeti.neg_one_pow_add_mul_neg_one_pow] at h
  simpa using h

/-- At a point `c` above all the nodes, the nodal polynomial `∏ i ∈ s, (X - v i)` is positive. -/
theorem eval_nodal_pos_of_forall_lt (hc : ∀ i ∈ s, v i < c) : 0 < (nodal s v).eval c := by
  rw [eval_nodal]
  exact prod_pos fun i hi ↦ sub_pos.2 (hc i hi)

/-- At a point `c` below all the nodes, the nodal polynomial `∏ i ∈ s, (X - v i)` has the sign
`(-1) ^ #s`. -/
theorem neg_one_pow_card_mul_eval_nodal_pos_of_forall_gt (hc : ∀ i ∈ s, c < v i) :
    0 < (-1 : K) ^ #s * (nodal s v).eval c := by
  rw [neg_one_pow_card_mul_eval_nodal_eq_prod]
  exact prod_pos fun i hi ↦ sub_pos.2 (hc i hi)

end IsStrictOrderedRing

section PartialOrder

variable [PartialOrder K] [IsOrderedRing K]

/-- At a point `c` at or above all the nodes, the nodal polynomial `∏ i ∈ s, (X - v i)` is
nonnegative. -/
theorem eval_nodal_nonneg_of_forall_le (hc : ∀ i ∈ s, v i ≤ c) : 0 ≤ (nodal s v).eval c := by
  rw [eval_nodal]
  exact prod_nonneg fun i hi ↦ sub_nonneg.2 (hc i hi)

end PartialOrder

section IsOrderedRing

variable [LinearOrder K] [IsOrderedRing K]

/-- For decreasing nodes, `|(derivative (nodal univ x)).eval (x i)|` is
`(-1) ^ i * (derivative (nodal univ x)).eval (x i)`. -/
theorem abs_eval_derivative_nodal_of_antitone (hx : Antitone x) (i : Fin M) :
    |(derivative (nodal univ x)).eval (x i)| =
      (-1) ^ (i : ℕ) * (derivative (nodal univ x)).eval (x i) := by
  refine TauCeti.abs_eq_mul_of_abs_eq_one (abs_neg_one_pow _) ?_
  rw [neg_one_pow_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio]
  exact mul_nonneg (prod_nonneg fun j hj ↦ sub_nonneg.2 (hx (mem_Ioi.1 hj).le))
    (prod_nonneg fun j hj ↦ sub_nonneg.2 (hx (mem_Iio.1 hj).le))

/-- For increasing nodes, `|(derivative (nodal univ x)).eval (x i)|` is
`(-1) ^ (M - 1 - i) * (derivative (nodal univ x)).eval (x i)`. -/
theorem abs_eval_derivative_nodal_of_monotone (hx : Monotone x) (i : Fin M) :
    |(derivative (nodal univ x)).eval (x i)| =
      (-1) ^ (M - 1 - (i : ℕ)) * (derivative (nodal univ x)).eval (x i) := by
  refine TauCeti.abs_eq_mul_of_abs_eq_one (abs_neg_one_pow _) ?_
  rw [neg_one_pow_sub_mul_eval_derivative_nodal_eq_prod_Ioi_mul_prod_Iio]
  exact mul_nonneg (prod_nonneg fun j hj ↦ sub_nonneg.2 (hx (mem_Ioi.1 hj).le))
    (prod_nonneg fun j hj ↦ sub_nonneg.2 (hx (mem_Iio.1 hj).le))

/-- At a point `c` at or below all the nodes,
`|(nodal s v).eval c| = (-1) ^ #s * (nodal s v).eval c`. -/
theorem abs_eval_nodal_of_forall_ge (hc : ∀ i ∈ s, c ≤ v i) :
    |(nodal s v).eval c| = (-1) ^ #s * (nodal s v).eval c := by
  refine TauCeti.abs_eq_mul_of_abs_eq_one (abs_neg_one_pow _) ?_
  rw [neg_one_pow_card_mul_eval_nodal_eq_prod]
  exact prod_nonneg fun i hi ↦ sub_nonneg.2 (hc i hi)

/-- For decreasing nodes `x` and nodes `v` on `s` at or above `x i`,
`|p'(x i) q(x i)| = (-1) ^ i p'(x i) ((-1) ^ #s q(x i))`, where `p = nodal univ x` and
`q = nodal s v`. -/
theorem abs_eval_derivative_nodal_mul_eval_nodal_of_antitone (hx : Antitone x) {i : Fin M}
    (hc : ∀ j ∈ s, x i ≤ v j) :
    |(derivative (nodal univ x)).eval (x i) * (nodal s v).eval (x i)| =
      (-1) ^ (i : ℕ) * (derivative (nodal univ x)).eval (x i) *
        ((-1) ^ #s * (nodal s v).eval (x i)) := by
  rw [abs_mul, abs_eval_derivative_nodal_of_antitone hx i, abs_eval_nodal_of_forall_ge hc]

/-- If every node is at distance at least `D ≥ 0` from `c`, the nodal polynomial has modulus at
least `D ^ #s` at `c`. -/
theorem pow_card_le_abs_eval_nodal {D : K} (hD : 0 ≤ D) (hc : ∀ i ∈ s, D ≤ |c - v i|) :
    D ^ #s ≤ |(nodal s v).eval c| := by
  rw [eval_nodal, ← prod_const]
  exact (prod_le_prod₀ (fun _ _ ↦ hD) hc).trans_eq (map_prod (absHom (α := K)) _ _).symm

/-- If every node is at distance at most `D` from `c`, the nodal polynomial has modulus at most
`D ^ #s` at `c`. -/
theorem abs_eval_nodal_le {D : K} (hc : ∀ i ∈ s, |c - v i| ≤ D) :
    |(nodal s v).eval c| ≤ D ^ #s := by
  rw [eval_nodal, ← prod_const]
  exact (map_prod (absHom (α := K)) _ _).trans_le (prod_le_prod₀ (fun i _ ↦ abs_nonneg _) hc)

/-- If any two nodes are at distance at most `D`, the product of all the differences `v i - v j`
over ordered pairs of distinct indices has modulus at most `D ^ (#s * (#s - 1))`. -/
theorem abs_prod_prod_erase_sub_le [DecidableEq ι] {D : K}
    (hv : ∀ i ∈ s, ∀ j ∈ s, |v i - v j| ≤ D) :
    |∏ i ∈ s, ∏ j ∈ s.erase i, (v i - v j)| ≤ D ^ (#s * (#s - 1)) := by
  rw [pow_mul', ← prod_const (b := D ^ (#s - 1))]
  refine (map_prod (absHom (α := K)) _ _).trans_le
    (prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i hi ↦ ?_)
  rw [← eval_nodal, ← card_erase_of_mem hi]
  exact abs_eval_nodal_le fun j hj ↦ hv i hi j (mem_of_mem_erase hj)

/-- If the other nodes are at distance at least `D ≥ 0` from the node `v i`, the derivative of the
nodal polynomial has modulus at least `D ^ (#s - 1)` at `v i`. -/
theorem pow_card_sub_one_le_abs_eval_derivative_nodal {D : K} (hD : 0 ≤ D) {i : ι} (hi : i ∈ s)
    (hv : ∀ j ∈ s, j ≠ i → D ≤ |v i - v j|) :
    D ^ (#s - 1) ≤ |(derivative (nodal s v)).eval (v i)| := by
  classical
  rw [eval_nodal_derivative_eval_node_eq hi, ← card_erase_of_mem hi]
  exact pow_card_le_abs_eval_nodal hD fun j hj ↦ hv j (mem_of_mem_erase hj) (ne_of_mem_erase hj)

end IsOrderedRing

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

section Symmetric

variable {R : Type*} [CommRing R]

/-- For nodes `v 0, …, v n` symmetric about `0`, that is `v (n - j) = -v j`, the nodal polynomial
`p = ∏_{0 ≤ j ≤ n} (X - v j)` satisfies `p(-c) = (-1) ^ (n + 1) p(c)`: it is even when the number
`n + 1` of nodes is even and odd when it is odd. -/
theorem eval_nodal_range_at_neg_of_symm {n : ℕ} {v : ℕ → R} (hv : ∀ j ≤ n, v (n - j) = -v j)
    (c : R) :
    (nodal (range (n + 1)) v).eval (-c) = (-1) ^ (n + 1) * (nodal (range (n + 1)) v).eval c := by
  have hreflect : ∏ j ∈ range (n + 1), (c - v (n - j)) = ∏ j ∈ range (n + 1), (c - v j) := by
    simpa using prod_range_reflect (fun j ↦ c - v j) (n + 1)
  have hneg := prod_neg (s := range (n + 1)) fun j ↦ c - v (n - j)
  rw [card_range] at hneg
  rw [eval_nodal, eval_nodal, ← hreflect, ← hneg]
  exact prod_congr rfl fun j hj ↦ by rw [hv j (Nat.lt_succ_iff.mp (mem_range.mp hj))]; ring

end Symmetric

section Map

/-- Mapping a nodal polynomial along a ring homomorphism maps its nodes. -/
@[simp]
theorem map_nodal {ι R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : Finset ι)
    (v : ι → R) : (nodal s v).map f = nodal s fun i ↦ f (v i) := by
  simp [nodal_eq, Polynomial.map_prod]

/-- Evaluating a nodal polynomial with nodes mapped along a ring homomorphism at the image of a
point gives the image of its value there. -/
theorem eval_map_nodal {ι R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (s : Finset ι)
    (v : ι → R) (x : R) : (nodal s fun i ↦ f (v i)).eval (f x) = f ((nodal s v).eval x) := by
  rw [← map_nodal, eval_map_apply]

variable {F K : Type*} [Field F] [Field K] (f : F →+* K)

/-- Mapping a Lagrange basis divisor along a ring homomorphism of fields maps its two points. -/
@[simp]
theorem map_basisDivisor (x y : F) : (basisDivisor x y).map f = basisDivisor (f x) (f y) := by
  simp [basisDivisor]

/-- Mapping a Lagrange basis polynomial along a ring homomorphism of fields maps its nodes. -/
@[simp]
theorem map_basis {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → F) (i : ι) :
    (Lagrange.basis s v i).map f = Lagrange.basis s (fun i ↦ f (v i)) i := by
  simp [Lagrange.basis, Polynomial.map_prod, map_basisDivisor]

/-- Evaluating a Lagrange basis polynomial with nodes mapped along a ring homomorphism of fields at
the image of a point gives the image of its value there. -/
theorem eval_map_basis {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → F) (i : ι) (x : F) :
    (Lagrange.basis s (fun i ↦ f (v i)) i).eval (f x) = f ((Lagrange.basis s v i).eval x) := by
  rw [← map_basis, eval_map_apply]

/-- A polynomial over a commutative ring that takes values in the image of a field `F` at the images
of more elements of `F` than its degree is the image of a polynomial over `F`. -/
theorem _root_.Polynomial.exists_map_eq_of_forall_eval_mem_range {F R : Type*} [Field F]
    [CommRing R] (φ : F →+* R) {P : R[X]} {s : Finset F} (hP : P.degree < #s)
    (h : ∀ x ∈ s, P.eval (φ x) ∈ φ.range) : ∃ q : F[X], q.map φ = P := by
  classical
  nontriviality R
  choose! y hy using h
  let q := interpolate s id y
  -- The nodal polynomial of the points divides the difference, which has a smaller degree.
  have hdvd : (nodal s id).map φ ∣ P - q.map φ := by
    rw [map_nodal, nodal_eq]
    refine Finset.prod_dvd_of_coprime (fun x _ z _ hxz ↦ ?_) fun x hx ↦ ?_
    · refine isCoprime_X_sub_C_of_isUnit_sub ?_
      rw [id, id, ← map_sub]
      exact (sub_ne_zero.2 hxz).isUnit.map φ
    · rw [dvd_iff_isRoot, IsRoot, eval_sub, id, eval_map_apply, ← hy x hx, sub_eq_zero,
        ← eval_interpolate_at_node y Function.injective_id.injOn hx, id]
  refine ⟨q, (sub_eq_zero.1 (by_contra fun hne ↦ (nodal_monic.map φ).not_dvd_of_degree_lt hne ?_
    hdvd)).symm⟩
  rw [nodal_monic.degree_map, degree_nodal]
  exact (degree_sub_le _ _).trans_lt (max_lt hP
    (degree_map_le.trans_lt (degree_interpolate_lt y Function.injective_id.injOn)))

end Map

section Basis

variable {ι F : Type*} [Field F] [DecidableEq ι] {s : Finset ι} {v : ι → F} {i : ι}

/-- A Lagrange basis polynomial `Lagrange.basis s v i` vanishes exactly when another label of `s`
names the same point as `i`. -/
theorem basis_eq_zero_iff : Lagrange.basis s v i = 0 ↔ ∃ j ∈ s, j ≠ i ∧ v j = v i := by
  simp only [Lagrange.basis, Finset.prod_eq_zero_iff, mem_erase, basisDivisor_eq_zero_iff]
  exact ⟨fun ⟨j, ⟨hji, hj⟩, h⟩ ↦ ⟨j, hj, hji, h.symm⟩, fun ⟨j, hj, hji, h⟩ ↦ ⟨j, ⟨hji, hj⟩, h.symm⟩⟩

/-- Adding the label `i` to `s` does not change the Lagrange basis polynomial at `i`. -/
@[simp]
theorem basis_insert_self (s : Finset ι) (v : ι → F) (i : ι) :
    Lagrange.basis (insert i s) v i = Lagrange.basis s v i := by
  rw [Lagrange.basis, Lagrange.basis, erase_insert_eq_erase]

/-- The value of the Lagrange basis polynomial of the node `v i` at any point `z`. -/
theorem eval_basis (s : Finset ι) (v : ι → F) (i : ι) (z : F) :
    (Lagrange.basis s v i).eval z = ∏ j ∈ s.erase i, (z - v j) / (v i - v j) := by
  simp [Lagrange.basis, basisDivisor, eval_prod, div_eq_inv_mul]

end Basis

section IdNodes

variable {F : Type*} [Field F] [DecidableEq F] {s : Finset F} {μ ν : F}

/-- The Lagrange basis polynomial of a node takes the value `1` there: `Lagrange.eval_basis_self`
for the identity node map, stated at `μ` rather than `id μ` so that it rewrites. -/
@[simp]
theorem eval_basis_id_self (hμ : μ ∈ s) : (Lagrange.basis s id μ).eval μ = 1 :=
  eval_basis_self (Set.injOn_id _) hμ

/-- The Lagrange basis polynomial of a node vanishes at the other nodes: `Lagrange.eval_basis_of_ne`
for the identity node map, stated at `ν` rather than `id ν` so that it rewrites. -/
@[simp]
theorem eval_basis_id_of_ne (h : μ ≠ ν) (hν : ν ∈ s) : (Lagrange.basis s id μ).eval ν = 0 :=
  eval_basis_of_ne (v := id) h hν

/-- The value of the Lagrange basis polynomial of `μ` at a node `ν`: `1` if `ν = μ` and `0`
otherwise. -/
theorem eval_basis_id_of_mem (hν : ν ∈ s) :
    (Lagrange.basis s id μ).eval ν = if ν = μ then 1 else 0 := by
  split_ifs with h
  · subst h
    exact eval_basis_id_self hν
  · exact eval_basis_id_of_ne (Ne.symm h) hν

end IdNodes

section Interpolate

variable {ι F : Type*} [Field F] [DecidableEq ι] {s : Finset ι} {v : ι → F}

/-- Interpolation of the Cauchy kernel: for nodes `v i` distinct on `s` and a point `z` that is not
a node, the interpolant `p` of `x ↦ (x - z)⁻¹` satisfies `(X - z) p = 1 - ω / ω(z)`, where
`ω = nodal s v` is the node polynomial. Evaluated at `x ≠ z`, this is the exact interpolation error
`(x - z)⁻¹ - p(x) = ω(x) / (ω(z) (x - z))`. -/
theorem X_sub_C_mul_interpolate_inv_sub (hv : Set.InjOn v s) {z : F} (hz : ∀ i ∈ s, v i ≠ z) :
    (X - C z) * interpolate s v (fun i ↦ (v i - z)⁻¹) =
      1 - C ((nodal s v).eval z)⁻¹ * nodal s v := by
  set R := 1 - C ((nodal s v).eval z)⁻¹ * nodal s v
  have hω : (nodal s v).eval z ≠ 0 := eval_nodal_not_at_node fun i hi ↦ (hz i hi).symm
  have hR : R.IsRoot z := by simp [R, hω]
  rw [← mul_divByMonic_eq_iff_isRoot.mpr hR]
  congr 1
  refine (eq_interpolate_of_eval_eq _ hv ?_ fun i hi ↦ ?_).symm
  · rcases eq_or_ne R 0 with hR0 | hR0
    · simp [hR0]
    refine (degree_divByMonic_lt _ _ hR0 (by simp)).trans_le ?_
    refine (degree_sub_le _ _).trans (max_le (degree_one_le.trans (by simp)) ?_)
    rw [degree_C_mul (inv_ne_zero hω), degree_nodal]
  · have h := congrArg (eval (v i)) (mul_divByMonic_eq_iff_isRoot.mpr hR)
    simp only [eval_mul, eval_sub, eval_X, eval_C, R, eval_one, eval_nodal_at_node hi, mul_zero,
      sub_zero] at h
    exact eq_inv_of_mul_eq_one_right h

/-- The interpolant of `x ↦ x ^ #s` at `#s` distinct nodes is `X ^ #s - nodal s v`: interpolating
the monomial of degree `#s` errs by exactly the node polynomial. -/
theorem interpolate_pow_card (hv : Set.InjOn v s) :
    interpolate s v (fun i ↦ v i ^ #s) = X ^ #s - nodal s v := by
  refine (eq_interpolate_of_eval_eq _ hv ?_ fun i hi ↦ ?_).symm
  · refine (degree_sub_lt_left (by simp) (pow_ne_zero _ X_ne_zero) ?_).trans_eq (degree_X_pow _)
    rw [leadingCoeff_X_pow, nodal_monic.leadingCoeff]
  · simp [eval_nodal_at_node hi]

/-- The remainder of `f` modulo the node polynomial is the interpolant of `f` at the nodes. -/
theorem modByMonic_nodal_eq_interpolate (hv : Set.InjOn v s) (f : F[X]) :
    f %ₘ nodal s v = interpolate s v fun i ↦ f.eval (v i) := by
  refine eq_interpolate_of_eval_eq _ hv ((degree_modByMonic_lt _ nodal_monic).trans_eq
    degree_nodal) fun i hi ↦ ?_
  conv_rhs => rw [← modByMonic_add_div f (nodal s v)]
  rw [eval_add, eval_mul, eval_nodal_at_node hi, zero_mul, add_zero]

/-- **Interpolatory quadrature for a linear functional** (compare Gautschi, Theorem 1.45). Let
`L` be a linear functional on `F[X]` and `v` injective on `s`. If `L` annihilates the products of
the node polynomial `nodal s v` with the polynomials of degree less than `k`, then the rule with
the nodes `v i` and the weights `L (basis s v i)` is exact for every polynomial of degree less
than `#s + k`. For `k = #s` this is the exactness of a Gauss rule. -/
theorem apply_eq_sum_apply_basis_mul_eval (L : F[X] →ₗ[F] F) (hv : Set.InjOn v s) {k : ℕ}
    (hL : ∀ r : F[X], r.natDegree < k → L (nodal s v * r) = 0) {q : F[X]}
    (hq : q.natDegree < #s + k) :
    L q = ∑ i ∈ s, L (Lagrange.basis s v i) * q.eval (v i) := by
  have hdiv : L (nodal s v * (q /ₘ nodal s v)) = 0 := by
    rcases lt_or_ge q.natDegree #s with h | h
    · rw [(divByMonic_eq_zero_iff nodal_monic).2
        (degree_lt_degree (h.trans_eq natDegree_nodal.symm)), mul_zero, map_zero]
    · exact hL _ (by rw [natDegree_divByMonic _ nodal_monic, natDegree_nodal]; omega)
  conv_lhs => rw [← modByMonic_add_div q (nodal s v)]
  rw [map_add, hdiv, add_zero, modByMonic_nodal_eq_interpolate hv, interpolate_apply, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul, mul_comm]

/-- **Positivity of the weights of a Gauss rule for a linear functional** (compare Gautschi,
Theorem 1.46). Let `L` be a linear functional on `F[X]`, positive on the squares of the nonzero
polynomials of degree less than `#s`, and `v` injective on `s`. If `L` annihilates the products of
`nodal s v` with the polynomials of degree less than `k`, where `#s ≤ k + 1`, then every weight
`L (basis s v i)` is positive. -/
theorem apply_basis_pos [LT F] (L : F[X] →ₗ[F] F)
    (hv : Set.InjOn v s) {k : ℕ} (hL : ∀ r : F[X], r.natDegree < k → L (nodal s v * r) = 0)
    (hk : #s ≤ k + 1) (hpos : ∀ r : F[X], r ≠ 0 → r.natDegree < #s → 0 < L (r * r)) {i : ι}
    (hi : i ∈ s) : 0 < L (Lagrange.basis s v i) := by
  have hdeg := natDegree_basis hv hi
  have hs : 0 < #s := card_pos.2 ⟨i, hi⟩
  -- the rule is exact for `basis s v i * basis s v i`, so the weight is `L` of this square
  have h := apply_eq_sum_apply_basis_mul_eval L hv hL
    (q := Lagrange.basis s v i * Lagrange.basis s v i)
    (natDegree_mul_le.trans_lt (by rw [hdeg]; omega))
  rw [sum_eq_single i (fun j hj hji ↦ by rw [eval_mul, eval_basis_of_ne hji.symm hj, zero_mul,
    mul_zero]) (absurd hi), eval_mul, eval_basis_self hv hi, mul_one, mul_one] at h
  exact h ▸ hpos _ (basis_ne_zero hv hi) (by omega)

end Interpolate

section ClearDenominators

variable {ι F : Type*} [Field F] [DecidableEq ι] {s : Finset ι}

/-- **Clearing the denominators of a Lagrange interpolant.** If the nodes, the values and the
evaluation point come from a commutative ring `A` along `f : A →+* F`, then so does the value of the
interpolant multiplied by the product of all the differences of nodes with distinct indices. If two
nodes agree, that product is `0`. -/
theorem exists_map_eq_prod_prod_erase_sub_mul_eval_interpolate {A : Type*} [CommRing A]
    (f : A →+* F) (s : Finset ι) (v r : ι → A) (z : A) :
    ∃ a : A, f a = (∏ i ∈ s, ∏ j ∈ s.erase i, (f (v i) - f (v j))) *
      (interpolate s (fun i ↦ f (v i)) fun i ↦ f (r i)).eval (f z) := by
  by_cases h0 : ∏ i ∈ s, ∏ j ∈ s.erase i, (f (v i) - f (v j)) = 0
  · exact ⟨0, by rw [h0, zero_mul, map_zero]⟩
  refine ⟨∑ i ∈ s, r i * (∏ j ∈ s.erase i, (z - v j)) *
    ∏ k ∈ s.erase i, ∏ j ∈ s.erase k, (v k - v j), ?_⟩
  rw [interpolate_apply, eval_finsetSum, Finset.mul_sum]
  simp only [map_sum, map_mul, map_prod, map_sub]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hne := prod_ne_zero_iff.mp h0 i hi
  rw [eval_mul, eval_C, Lagrange.eval_basis, ← Finset.mul_prod_erase s _ hi,
    Finset.prod_div_distrib]
  field_simp

/-- **Interpolation errors at integers are not small.** Let the nodes be distinct integers, with
integer values, and compare the interpolant at an integer with another integer value. The
difference, multiplied by the product of all the differences of distinct nodes, is an integer; so
it is at least `1` in absolute value unless it vanishes. -/
theorem one_le_abs_prod_prod_erase_sub_mul_sub_eval_interpolate [LinearOrder F]
    [IsStrictOrderedRing F] {v : ι → ℤ} (hv : Set.InjOn v s) {r : ι → F}
    (hr : ∀ i ∈ s, ∃ k : ℤ, r i = k) {y : F} (hy : ∃ k : ℤ, y = k) {z : ℤ}
    (hne : y ≠ (interpolate s (fun i ↦ (v i : F)) r).eval (z : F)) :
    1 ≤ |(∏ i ∈ s, ∏ j ∈ s.erase i, ((v i : F) - v j)) *
      (y - (interpolate s (fun i ↦ (v i : F)) r).eval (z : F))| := by
  choose! k hk using hr
  obtain ⟨m, rfl⟩ := hy
  rw [interpolate_eq_of_values_eq_on r (fun i ↦ (k i : F)) hk] at hne ⊢
  obtain ⟨a, ha⟩ := exists_map_eq_prod_prod_erase_sub_mul_eval_interpolate (Int.castRingHom F)
    s v k z
  simp only [eq_intCast] at ha
  have hprod : (∏ i ∈ s, ∏ j ∈ s.erase i, ((v i : F) - v j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi ↦ prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun h ↦
      ne_of_mem_erase hj (hv (mem_of_mem_erase hj) hi (Int.cast_injective h.symm))
  have hint : (∏ i ∈ s, ∏ j ∈ s.erase i, ((v i : F) - v j)) *
      ((m : F) - (interpolate s (fun i ↦ (v i : F)) fun i ↦ (k i : F)).eval (z : F)) =
        ((∏ i ∈ s, ∏ j ∈ s.erase i, (v i - v j)) * m - a : ℤ) := by
    rw [mul_sub, ← ha]
    push_cast
    ring
  have h0 := mul_ne_zero hprod (sub_ne_zero.mpr hne)
  rw [hint] at h0 ⊢
  exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)

end ClearDenominators

section Aeval

/-- Evaluating the Lagrange interpolation identity at an element `t` of a `K`-algebra `A`:
for `x : ι → K` injective on `s` and `f : K[X]` of degree `< #s`,
`∑ i ∈ s, aeval t (Lagrange.basis s x i) * algebraMap K A (f.eval (x i)) = aeval t f`. -/
theorem sum_aeval_basis_mul_algebraMap_eval {ι K A : Type*} [DecidableEq ι] [Field K]
    [CommSemiring A] [Algebra K A] {s : Finset ι} {x : ι → K} (hx : Set.InjOn x s) {f : K[X]}
    (hf : f.degree < #s) (t : A) :
    ∑ i ∈ s, aeval t (Lagrange.basis s x i) * algebraMap K A (f.eval (x i)) = aeval t f := by
  have h := congrArg (aeval t) (eq_interpolate hx hf).symm
  simpa [Lagrange.interpolate_apply, mul_comm] using h

/-- At distinct nodes, each coefficient of a polynomial of degree less than the number
of nodes is the weighted sum of its values. The weights are the corresponding coefficients
of the Lagrange basis polynomials. -/
theorem sum_coeff_basis_mul_eval {ι K : Type*} [DecidableEq ι] [Field K] {s : Finset ι}
    {x : ι → K} (hx : Set.InjOn x s) {f : K[X]} (hf : f.degree < #s) (k : ℕ) :
    ∑ i ∈ s, (Lagrange.basis s x i).coeff k * f.eval (x i) = f.coeff k := by
  have h := congrArg (fun p : K[X] ↦ p.coeff k) (sum_aeval_basis_mul_algebraMap_eval hx hf X)
  simpa only [aeval_X_left_apply, algebraMap_eq, finsetSum_coeff, coeff_mul_C] using h

/-- Specializing `Lagrange.sum_aeval_basis_mul_algebraMap_eval` to `f = X ^ j` (`j < #s`):
`∑ i ∈ s, aeval t (Lagrange.basis s x i) * algebraMap K A (x i) ^ j = t ^ j`. -/
theorem sum_aeval_basis_mul_algebraMap_pow {ι K A : Type*} [DecidableEq ι] [Field K]
    [CommSemiring A] [Algebra K A] {s : Finset ι} {x : ι → K} (hx : Set.InjOn x s) (t : A)
    {j : ℕ} (hj : j < #s) :
    ∑ i ∈ s, aeval t (Lagrange.basis s x i) * algebraMap K A (x i) ^ j = t ^ j := by
  have h := sum_aeval_basis_mul_algebraMap_eval (A := A) (f := (X : K[X]) ^ j)
    hx (by simpa [degree_X_pow] using hj) t
  simpa [map_pow] using h

/-- **The Lagrange coefficients invert the Vandermonde matrix.** For nodes distinct on `s` and
`m < #s`, `∑ i ∈ s, (basis s x i).coeff n * x i ^ m` is `1` if `n = m` and `0` otherwise: these
are the coefficients of `∑ i ∈ s, basis s x i * C (x i) ^ m = X ^ m`. -/
theorem sum_coeff_basis_mul_pow {ι K : Type*} [DecidableEq ι] [Field K] {s : Finset ι}
    {x : ι → K} (hx : Set.InjOn x s) {m : ℕ} (hm : m < #s) (n : ℕ) :
    ∑ i ∈ s, (Lagrange.basis s x i).coeff n * x i ^ m = if n = m then 1 else 0 := by
  simpa only [eval_pow, eval_X, coeff_X_pow] using
    sum_coeff_basis_mul_eval hx (f := (X : K[X]) ^ m) (by simpa [degree_X_pow] using hm) n

/-- **The Lagrange coefficients are a right inverse of the Vandermonde matrix.** For nodes
distinct on `s` and `i, j ∈ s`, `∑_{n < #s} (basis s x j).coeff n * x i ^ n` is `1` if `i = j`
and `0` otherwise: it is the value of `basis s x j` at `x i`. -/
theorem sum_range_coeff_basis_mul_pow {ι K : Type*} [DecidableEq ι] [Field K] {s : Finset ι}
    {x : ι → K} (hx : Set.InjOn x s) {i j : ι} (hi : i ∈ s) (hj : j ∈ s) :
    ∑ n ∈ range #s, (Lagrange.basis s x j).coeff n * x i ^ n = if i = j then 1 else 0 := by
  have hdeg : (Lagrange.basis s x j).natDegree < #s := by
    rw [natDegree_basis hx hj]
    exact Nat.sub_lt (card_pos.2 ⟨j, hj⟩) one_pos
  rw [← eval_eq_sum_range' hdeg]
  split_ifs with hij
  · rw [hij, eval_basis_self hx hj]
  · exact eval_basis_of_ne (Ne.symm hij) hi

end Aeval

section MacdonaldCoefficients

variable {ι κ K : Type*} [Field K] [DecidableEq ι] [DecidableEq κ]

/-- **Good's identity** for a nonempty family of nonzero nodes `z i`.
The products `R j = ∏_{k ≠ j} (1 - z j / z k)` satisfy
`∑_j ∏_{i ≠ j} R i = ∏_i R i`. If the `z i` are distinct this is `∑_j (R j)⁻¹ = 1`, the Lagrange
interpolation of the constant `1`, evaluated at `0`; if two of them are equal, both sides are
`0`. -/
theorem sum_prod_erase_prod_one_sub_div {s : Finset ι} (hs : s.Nonempty) {z : ι → K}
    (hz : ∀ i ∈ s, z i ≠ 0) :
    ∑ j ∈ s, ∏ i ∈ s.erase j, ∏ k ∈ s.erase i, (1 - z i / z k) =
      ∏ i ∈ s, ∏ k ∈ s.erase i, (1 - z i / z k) := by
  by_cases hinj : Set.InjOn z s
  · have h := congrArg (Polynomial.eval 0) (sum_basis hinj hs)
    rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at h
    refine .trans (sum_congr rfl fun j hj ↦ ?_) ((mul_sum _ _ _).symm.trans (by rw [h, mul_one]))
    rw [← mul_prod_erase _ _ hj, mul_right_comm, eval_basis,
      ← prod_mul_distrib]
    convert (one_mul _).symm using 2
    refine prod_eq_one fun k hk ↦ ?_
    have hjk : z j - z k ≠ 0 :=
      sub_ne_zero.2 (hinj.ne hj (mem_of_mem_erase hk) (ne_of_mem_erase hk).symm)
    have hk0 := hz k (mem_of_mem_erase hk)
    field_simp
    ring
  · unfold Set.InjOn at hinj
    push Not at hinj
    obtain ⟨j, hj, l, hl, hjl, hne⟩ := hinj
    have hR {i k : ι} (hk : k ∈ s) (hik : z i = z k) (h : i ≠ k) :
        ∏ k ∈ s.erase i, (1 - z i / z k) = 0 :=
      prod_eq_zero (mem_erase.2 ⟨h.symm, hk⟩) (by rw [hik, div_self (hz k hk), sub_self])
    rw [prod_eq_zero hj (hR hl hjl hne)]
    refine sum_eq_zero fun i _ ↦ ?_
    rcases eq_or_ne j i with rfl | hji
    · exact prod_eq_zero (mem_erase.2 ⟨hne.symm, hl⟩) (hR hj hjl.symm hne.symm)
    · exact prod_eq_zero (mem_erase.2 ⟨hji, hj⟩) (hR hl hjl hne)

/-- For distinct nodes `x i`, `i ∈ s`, the coefficients `∏_{k ≠ i} (t xᵢ - x_k) / (xᵢ - x_k)` of
Macdonald's first difference operator sum to `1 + t + ⋯ + t^{#s - 1}`. -/
theorem sum_prod_mul_sub_div_sub_eq_geom_sum {s : Finset ι} {x : ι → K} (hx : Set.InjOn x s)
    (t : K) :
    ∑ i ∈ s, ∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k) = ∑ n ∈ range #s, t ^ n := by
  have h (i : ι) (hi : i ∈ s) : ∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k) =
      ∑ n ∈ range #s, t ^ n * ((Lagrange.basis s x i).coeff n * x i ^ n) := by
    rw [← eval_basis, eval_eq_sum_range' (n := #s)]
    · exact sum_congr rfl fun n _ ↦ by ring
    · rw [natDegree_basis hx hi]
      exact Nat.sub_lt (card_pos.2 ⟨i, hi⟩) one_pos
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [← mul_sum, sum_coeff_basis_mul_pow hx (mem_range.1 hn)]
  simp

/-- **Partial fractions for Macdonald's kernel.** For distinct `y j`, `j ∈ u`, and `w` with
`w yⱼ ≠ 1`, the rational function `∏ⱼ (t - w yⱼ) / (1 - w yⱼ)` of `w` is
`t ^ #u + (t - 1) ∑ⱼ A_j(y; t) w yⱼ / (1 - w yⱼ)`, where
`A_j(y; t) = ∏_{k ≠ j} (t yⱼ - y_k) / (yⱼ - y_k)`. -/
theorem prod_sub_mul_div_one_sub_mul {u : Finset κ} {y : κ → K} (hy : Set.InjOn y u) (t : K)
    {w : K} (hw : ∀ j ∈ u, w * y j ≠ 1) :
    ∏ j ∈ u, (t - w * y j) / (1 - w * y j) = t ^ #u + (t - 1) *
      ∑ j ∈ u, (∏ k ∈ u.erase j, (t * y j - y k) / (y j - y k)) * (w * y j / (1 - w * y j)) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hw' (j : κ) (hj : j ∈ u) : 1 - w * y j ≠ 0 := sub_ne_zero.2 (hw j hj).symm
  have hc (j : κ) (hj : j ∈ u) : w⁻¹ ≠ y j := fun h ↦
    hw j hj (by rw [← h, mul_inv_cancel₀ hw0])
  have hc' (j : κ) (hj : j ∈ u) : w⁻¹ - y j ≠ 0 := sub_ne_zero.2 (hc j hj)
  have hp : (nodal u y).eval w⁻¹ ≠ 0 := eval_nodal_not_at_node hc
  have hdeg : (∏ k ∈ u, (C t * X - C (y k)) - C (t ^ #u) * nodal u y).degree < #u := by
    have h := degree_prod_sub_C_prod_coeff_mul_nodal_lt (s := u) (v := y)
      (f := fun k ↦ C t * X - C (y k)) (fun k _ ↦ by compute_degree) rfl
    beta_reduce at h
    rwa [show ∏ k ∈ u, (C t * X - C (y k) : K[X]).coeff 1 = t ^ #u by simp] at h
  have key := sum_eval_div_sub_mul_eval_derivative_nodal hy hc hdeg
  -- The left side is the value of `∏ₖ (t X - y k) / ∏ₖ (X - y k)` at `w⁻¹`.
  have hprod : ∏ j ∈ u, (t - w * y j) / (1 - w * y j) =
      (∏ k ∈ u, (C t * X - C (y k)) - C (t ^ #u) * nodal u y).eval w⁻¹ /
        (nodal u y).eval w⁻¹ + t ^ #u := by
    simp only [eval_sub, eval_mul, eval_C, eval_X, eval_prod, eval_nodal] at hp ⊢
    rw [sub_div, mul_div_cancel_right₀ _ hp, sub_add_cancel, ← prod_div_distrib]
    refine prod_congr rfl fun j hj ↦ ?_
    have := hc' j hj
    have := hw' j hj
    field_simp
  rw [hprod, ← neg_neg (_ / _), ← key, ← sum_neg_distrib, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  -- Each residue is `(t - 1) yⱼ / (yⱼ - w⁻¹)` times `A_j(y; t)`.
  have hd : ∏ k ∈ u.erase j, (y j - y k) ≠ 0 := by
    simpa only [eval_nodal] using eval_nodal_erase_ne_zero fun k hk hkj ↦ hy.ne hj hk hkj.symm
  have := hc' j hj
  have := hw' j hj
  simp only [eval_sub, eval_mul, eval_C, eval_nodal_at_node hj, mul_zero, sub_zero]
  simp only [eval_nodal_derivative_eval_node_eq hj, eval_nodal, eval_prod, eval_sub, eval_mul,
    eval_C, eval_X]
  rw [← mul_prod_erase u _ hj, prod_div_distrib,
    show y j - w⁻¹ = -((1 - w * y j) / w) by field_simp; ring]
  field_simp

end MacdonaldCoefficients

section NodalWeight

variable {ι F : Type*} [Field F] [DecidableEq ι] {s : Finset ι} {v : ι → F}

/-- The coefficient of `X ^ (#s - 1)` of a Lagrange basis polynomial is its nodal weight. For
nodes that are not distinct both sides can vanish, and no injectivity is assumed. -/
theorem coeff_basis_card_sub_one {i : ι} (hi : i ∈ s) :
    (Lagrange.basis s v i).coeff (#s - 1) = nodalWeight s v i := by
  rw [basis_eq_prod_sub_inv_mul_nodal_div hi, ← nodal_erase_eq_nodal_div hi, coeff_C_mul,
    ← card_erase_of_mem hi, ← natDegree_nodal (s := s.erase i) (v := v),
    nodal_monic.coeff_natDegree, mul_one]

/-- The coefficient of `X ^ (#s - 1)` of the Lagrange interpolant is the sum of the values
multiplied by the nodal weights. -/
theorem coeff_interpolate_card_sub_one (r : ι → F) :
    (interpolate s v r).coeff (#s - 1) = ∑ i ∈ s, r i * nodalWeight s v i := by
  rw [interpolate_apply, finsetSum_coeff]
  exact sum_congr rfl fun i hi ↦ by rw [coeff_C_mul, coeff_basis_card_sub_one hi]

/-- The nodal weight of a node other than the first, in terms of the nodal weights of the nodes
without the first. -/
theorem nodalWeight_univ_succ {n : ℕ} (x : Fin (n + 2) → F) (i : Fin (n + 1)) :
    nodalWeight univ x i.succ = (x i.succ - x 0)⁻¹ * nodalWeight univ (Fin.tail x) i := by
  simp only [nodalWeight, ← filter_ne' univ, prod_filter]
  rw [Fin.prod_univ_succ]
  simp [Fin.tail, (Fin.succ_ne_zero i).symm]

/-- The nodal weight of a node other than the last, in terms of the nodal weights of the nodes
without the last. -/
theorem nodalWeight_univ_castSucc {n : ℕ} (x : Fin (n + 2) → F) (i : Fin (n + 1)) :
    nodalWeight univ x i.castSucc =
      (x i.castSucc - x (Fin.last (n + 1)))⁻¹ * nodalWeight univ (Fin.init x) i := by
  simp only [nodalWeight, ← filter_ne' univ, prod_filter]
  rw [Fin.prod_univ_castSucc, mul_comm]
  simp [Fin.init, (Fin.castSucc_lt_last i).ne']

end NodalWeight

section InterlacingNodes

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}
  {x : Fin (n + 1) → K} {y : Fin n → K}

/-- If the nodes `y i` strictly interlace the nodes `x j`, that is, `x (i + 1) < y i < x i`, then
the nodal weight of `x j` times the value of `nodal univ y` at `x j` is positive. These are the
weights `q(x j) / ∏_{k ≠ j} (x j - x k)` of the Lagrange interpolation of `q = nodal univ y`. -/
theorem nodalWeight_mul_eval_nodal_pos (hxy : ∀ i, x i.succ < y i ∧ y i < x i.castSucc)
    (j : Fin (n + 1)) : 0 < nodalWeight univ x j * (nodal univ y).eval (x j) := by
  have hx := TauCeti.strictAnti_right_of_strictInterlacing hxy
  -- Pair the factor `x j - y i` of `q(x j)` with the factor `x j - x (j.succAbove i)`: both are
  -- negative when `i < j` and positive otherwise.
  rw [nodalWeight, ← compl_singleton, ← Fin.image_succAbove_univ,
    prod_image Fin.succAbove_right_injective.injOn, eval_nodal, ← prod_mul_distrib]
  refine prod_pos fun i _ ↦ ?_
  rcases lt_or_ge i.castSucc j with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    have h₁ : x j ≤ x i.succ := hx.antitone (Fin.castSucc_lt_iff_succ_le.1 h)
    exact mul_pos_of_neg_of_neg (inv_lt_zero.2 (by linarith [hxy i])) (by linarith [hxy i])
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    have h₁ : x i.castSucc ≤ x j := hx.antitone h
    exact mul_pos (inv_pos.2 (by linarith [hxy i])) (by linarith [hxy i])

end InterlacingNodes

end Lagrange
