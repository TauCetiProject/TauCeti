/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Data.Pi.Interval
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Algebra.BigOperators.Finset.Pairs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.SuccPred.Int
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Algebra.Ring.Parity
import TauCeti.Data.Fin.Basic
import TauCeti.Dynamics.PeriodicPts.FinRotate
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Matrix.Adjugate.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Vandermonde determinants: concatenation and falling factorials

`Matrix.det_vandermonde_append` splits the determinant of two concatenated node families
into their determinants and the product of their cross differences.

Write `Δ(v)` for the Vandermonde determinant of `v₀, …, vₙ`, and `v^(j)` for the nodes without `vⱼ`.
Collecting the factors that contain `vⱼ` gives `(-1)ʲ Δ(v) = ∏_{i ≠ j} (vᵢ - vⱼ) · Δ(v^(j))`. Over a
field, if `vⱼ` differs from all the other nodes, the product is up to sign the inverse of the nodal
weight `wⱼ = ∏_{i ≠ j} (vⱼ - vᵢ)⁻¹` of Lagrange interpolation, so `wⱼ Δ(v) = (-1)^(n + j) Δ(v^(j))`.
Cofactor expansions of alternants produce the minors `Δ(v^(j))`, and this identity turns them into
interpolation weights.

The falling factorials `descPochhammer R j` are monic of degree `j`, so Mathlib's
`Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde` rewrites `det (vandermonde y)` as the
determinant of the matrix `(descPochhammer R j).eval (yᵢ)`.  Unlike the powers, the falling
factorials have a closed-form discrete antiderivative and a closed-form left shift, and this file
proves the two identities for the Vandermonde determinant that those two facts supply.

## The box-sum identity

Let `x₀ ≤ x₁ ≤ ⋯ ≤ xₙ` be integers and let `y` range over the box of integer vectors with
`xᵢ ≤ yᵢ ≤ xᵢ₊₁ - 1`, one interval for each consecutive pair.  Then

`n ! · ∑ y, det (vandermonde y) = det (vandermonde x)`,

which is `TauCeti.factorial_mul_sum_det_vandermonde`.  Unwinding the determinants, the product
`∏_{i < j} (yⱼ - yᵢ)` of the differences of an `n`-tuple, summed over the box, is `1 / n !` times
the corresponding product for the `(n + 1)`-tuple that bounds it.

The identity drives the branching recursion for the Weyl dimension formula of `GL n`: the
interlacing condition indexing the constituents of an irreducible restricted to `GL (n - 1)` is
exactly such a box, and the two Vandermonde products are the two Weyl dimension numerators.

Three moves prove it; only the last uses the ordering hypothesis.  *The falling-factorial basis*
replaces the powers, because they have the closed-form discrete antiderivative
`TauCeti.sum_Ico_descPochhammer_eval`.  *Multilinearity*: a determinant is multilinear in its rows
and the box constrains the rows independently, so the sum of the determinants over the box is the
determinant of the matrix of row sums (`MultilinearMap.map_sum_finset`); evaluating those row
sums, and clearing the denominators `1, 2, …, n` by a column scaling, produces the matrix of
differences `(descPochhammer ℤ (j+1)).eval (xᵢ₊₁) - (descPochhammer ℤ (j+1)).eval (xᵢ)`, whose
determinant is `n !` times the sum.  *A row reduction*: that matrix of differences is what remains
of the `(n+1) × (n+1)` matrix `(descPochhammer ℤ j).eval (xᵢ)` after subtracting each row from its
successor and deleting the column `j = 0`, which is constant equal to `1`.  The subtraction does
not change the determinant and leaves a single `1` in that column, in the first row, so expanding
along it gives the two determinants equal (`Matrix.det_eq_det_of_col_zero_eq_one`).

## The lowering identity

Over an arbitrary commutative ring, lower a single node `yᵢ` by one and weight the resulting
Vandermonde determinant by `yᵢ`.  Summing over the nodes gives back the original determinant,
scaled by `∑ yᵢ - (0 + 1 + ⋯ + (m - 1))`:

`∑ i, yᵢ · det (vandermonde (update y i (yᵢ - 1))) = (∑ i, yᵢ - ∑ i, i) · det (vandermonde y)`,

which is `TauCeti.sum_mul_det_vandermonde_update_sub_one`, with
`TauCeti.sum_mul_prod_sub_update_sub_one` its unwound form as a product of differences over the
ordered pairs of an initial segment of `ℕ`.  It is the Vandermonde identity behind the Frobenius
determinant formula for the number of standard Young tableaux of a given shape, where the nodes
are the beta-numbers of a Young diagram and lowering one of them is erasing a corner.

Two moves prove it.  *The left shift*: `x · (x - 1)^{underline j} = x^{underline (j+1)}`, so
multiplying the lowered row by `yᵢ` turns the falling-factorial matrix of the lowered node vector
into the same matrix with its `i`-th row shifted up one degree, and
`x^{underline (j+1)} = x^{underline j} · (x - j)` expands that row as `yᵢ` times the original minus
`j` times the original, entry by entry.  *Jacobi's row formula*
`Matrix.sum_det_updateRow_mul_row`: summing over the rows the determinant of a matrix with one row
scaled entry by entry multiplies the determinant by the total of the scaling factors, which turns
the `j`-weighted correction into `(0 + 1 + ⋯ + (m - 1)) · det`.

Weighting by `yᵢ²` instead gives the **second lowering identity**

`∑ i, yᵢ² · det (vandermonde (update y i (yᵢ - 1)))`
`  = (∑ i, yᵢ² - ∑ i, i² - (m - 1) (∑ i, yᵢ - ∑ i, i)) · det (vandermonde y)`,

which is `TauCeti.sum_sq_mul_det_vandermonde_update_sub_one`, with
`TauCeti.sum_sq_mul_prod_sub_update_sub_one` its unwound form.  In the Frobenius determinant formula
it weights each erased corner by its content, which is the beta-number of its row less the number
of rows.  Its proof multiplies the row of the first identity by `yᵢ` once more:
`x · x^{underline j} = x^{underline (j+1)} + j · x^{underline j}`, so beside the `j²`-weighted rows,
which Jacobi's formula sums, there appear rows in which each entry is moved up one degree.
Replacing rows by columns (both sums are `trace (adj A * B)`,
`Matrix.sum_det_updateRow_eq_trace_adjugate_mul` and
`Matrix.sum_det_updateCol_eq_trace_adjugate_mul`), every column but the last of the moved matrix
repeats its successor, so only the column of `x^{underline m}` survives,
and the first identity evaluates it.

Mathlib's `monic_descPochhammer` and `descPochhammer_natDegree` assume the coefficient ring is a
nontrivial ring without zero divisors, which the lowering identity does not; it uses
`TauCeti.monic_descPochhammer`, which holds over any ring, and `TauCeti.descPochhammer_natDegree`,
which holds over any nontrivial ring.  The trivial ring is handled separately, where the identity is
vacuous.

## Integrality of weighted Vandermonde products

Weight the rows of a Vandermonde determinant by `wᵢ`.  If `p j` is monic of degree `j`, the column
of `u^j` may be replaced by the column of the values of `p j` without changing the determinant, so
if `d j` divides every weighted value `wᵢ · (p j).eval (uᵢ)` then `∏ⱼ d j` divides
`∏ᵢ wᵢ · det (vandermonde u)` (`TauCeti.prod_dvd_prod_mul_det_vandermonde`).  With `p j` the falling
factorial and `w = 1` this is the argument of Mathlib's `Matrix.superFactorial_dvd_vandermonde_det`.
Three products arise as numerators of Weyl dimension formulas.  The first two are divisible by
`1! · 3! ⋯ (2n - 1)!`:

* the odd Vandermonde product `∏ᵢ xᵢ · ∏_{i < j} (xᵢ² - xⱼ²)`, the numerator for the symplectic
  groups, with the monic odd polynomials `x (x² - 1²) ⋯ (x² - k²)`, each of which is the falling
  factorial of degree `2k + 1` at `x + k` (`TauCeti.mul_prod_sq_sub_sq_eq_descPochhammer_eval`);
* the product `∏ᵢ (2xᵢ + 1) · ∏_{i < j} (xᵢ - xⱼ)(xᵢ + xⱼ + 1)` of the differences of the values
  `x (x + 1)`, the numerator for the odd orthogonal groups, with the polynomials
  `∏_{c < k} (x - c)(x + c + 1)`, whose weighted values are sums of two falling factorials of
  degree `2k + 1` (`TauCeti.two_mul_add_one_mul_prod_sub_mul_add_add_one_eq`).

The third, the unweighted product `∏_{i < j} (xᵢ² - xⱼ²)`, the numerator for the even orthogonal
groups, is divisible by `2!/2 · 4!/2 ⋯ (2n - 2)!/2`, with the monic even polynomials
`(x² - 0²) ⋯ (x² - k²)`, twice each of which is a sum of two falling factorials of degree `2k + 2`
(`TauCeti.two_mul_prod_sq_sub_sq_eq`).

## The rank of a rectangular Vandermonde matrix

For a family of distinct points `v : α → K` in a field, the rectangular Vandermonde matrix
`Matrix.rectVandermonde v 1 n`, whose row at `a` is `1, v a, …, v a ^ (n - 1)`, is the matrix of
the map sending the coefficients of a polynomial of degree less than `n` to its values at the
points. Its rank is `min n |α|`: the map is injective when there are at least `n` points, since a
nonzero polynomial of degree less than `n` has fewer than `n` roots, and it is surjective onto the
values at finitely many points when there are at most `n` of them, by Lagrange interpolation.
The index type `α` may be infinite, and then the rank is `n`.

## Main results

* `Matrix.neg_one_pow_mul_det_vandermonde`: the Vandermonde determinant over a commutative ring with
  the factors of one node collected.
* `Matrix.nodalWeight_mul_det_vandermonde`: over a field, the nodal weight of a node that differs
  from the others, multiplied by the Vandermonde determinant, is up to sign the Vandermonde
  determinant of the other nodes.
* `TauCeti.det_vandermonde_eq_prod_finStrictUpper`: the Vandermonde determinant as one product
  over the pairs `i < j`.
* `TauCeti.isUnit_det_vandermonde_iff`: the Vandermonde determinant is a unit exactly when the
  differences of distinct nodes are units.
* `RingHom.isUnit_map_sub_of_isUnit_map_det_vandermonde`: a ring homomorphism that sends the
  Vandermonde determinant to a unit sends the differences of distinct nodes to units.
* `TauCeti.abs_det_vandermonde_pow_eq_prod`: the power of the absolute determinant
  as a product over strictly increasing pairs of indices.
* `TauCeti.det_vandermonde_comp_perm`: permuting the nodes multiplies the Vandermonde determinant by
  the sign of the permutation, and `TauCeti.det_vandermonde_const_mul`: scaling the `n` nodes by `c`
  multiplies it by `c ^ (n(n - 1)/2)`.
* `RingHom.map_det_vandermonde`: a ring homomorphism maps the Vandermonde determinant of `v` to that
  of the images of the nodes.
* `TauCeti.abs_det_vandermonde_comp_perm`: permuting the nodes keeps the absolute value of the
  determinant, over any lattice-ordered commutative ring.
* `TauCeti.abs_det_vandermonde_mul_abs_det_vandermonde_comp_succ`: the absolute determinants of all
  the nodes and of the nodes other than the first multiply to the product of the absolute gaps from
  each node other than the first to all the others.
* `TauCeti.prod_Ioi_sub_eq_superFactorial`: the product `∏_{i < j} (j - i)` over `i, j < n` is
  the superfactorial `sf (n - 1)`.
* `TauCeti.factorial_mul_sum_det_vandermonde`: **the box-sum identity for Vandermonde
  determinants.**
* `TauCeti.sum_mul_det_vandermonde_update_sub_one` and `TauCeti.sum_mul_prod_sub_update_sub_one`:
  **the lowering identity for Vandermonde determinants.**
* `TauCeti.sum_sq_mul_det_vandermonde_update_sub_one` and
  `TauCeti.sum_sq_mul_prod_sub_update_sub_one`: **the second lowering identity**, with weight `yᵢ²`.
* `TauCeti.prod_dvd_prod_mul_det_vandermonde` and `TauCeti.prod_dvd_prod_mul_prod_sub`:
  **integrality for weighted Vandermonde products.**
* `TauCeti.prod_factorial_dvd_prod_mul_det_vandermonde_sq` and
  `TauCeti.prod_factorial_dvd_prod_mul_prod_sq_sub_sq`: **integrality for the odd Vandermonde
  product** `∏ᵢ xᵢ · ∏_{i < j} (xⱼ² - xᵢ²)`, which is divisible by `1! · 3! ⋯ (2n - 1)!`, a
  positive integer (`TauCeti.prod_factorial_two_mul_add_one_pos`).
* `TauCeti.prod_factorial_dvd_prod_two_mul_add_one_mul_prod_sub_mul_add_add_one`: **integrality
  for the Vandermonde product of the values `x (x + 1)`** weighted by `2x + 1`, which is divisible
  by `1! · 3! ⋯ (2n - 1)!` too.
* `TauCeti.prod_add_one_mul_factorial_dvd_prod_prod_sq_sub_sq`: **integrality for the even
  Vandermonde product** `∏_{i < j} (xᵢ² - xⱼ²)`, which is divisible by
  `2!/2 · 4!/2 ⋯ (2n - 2)!/2`, a positive integer
  (`TauCeti.prod_add_one_mul_factorial_two_mul_add_one_pos`), the value of the product at the
  nodes `n - 1, …, 1, 0` (`TauCeti.prod_prod_sq_sub_sq_eq_prod_add_one_mul_factorial`).
* `TauCeti.exists_lt_card_sum_mul_pow_ne_zero`: **nonvanishing power sums.** For pairwise
  distinct nodes `θᵢ` and weights `wᵢ`, not all zero, in a domain, one of the power sums
  `∑ᵢ wᵢ θᵢ ^ k` with `k` less than the number of nodes is nonzero.
* `TauCeti.eq_zero_of_forall_ge_sum_mul_pow_eq_zero` and
  `TauCeti.sum_mul_pow_eq_zero_of_forall_ge`: **power sums that vanish from some degree on.** If
  the power sums `∑ᵢ wᵢ θᵢ ^ m` for pairwise distinct nodes of a domain vanish for all `m ≥ m₀`,
  then the weights at the nonzero nodes vanish. For arbitrary nodes, the power sums then vanish
  in all positive degrees.
* `TauCeti.sum_filter_eq_zero_of_forall_sum_pow_smul_eq_zero`: **vanishing power sums with vector
  weights.** If `N` exceeds the number of distinct nonzero nodes `bᵢ` in a field and the power sums
  `∑ᵢ bᵢ ^ j • vᵢ` vanish for `1 ≤ j < N`, then the `vᵢ` sum to zero over each nonzero node.
* `TauCeti.mul_pow_eq_sum_inv_vandermonde_mul_sum_mul_pow_add`: **moment recovery.** For
  pairwise distinct nodes `βᵢ` of a field and arbitrary weights `cᵢ`, each weighted power
  `c_k β_k ^ n` is a fixed linear combination, with coefficients the column `k` of the inverse
  Vandermonde matrix, of the `d` consecutive moments `∑ᵢ cᵢ βᵢ ^ (n + j)`, `j < d`.
* `Finset.apply_eq_of_forall_sum_pow_succ_mul_eq`: **power sums determine weights.** Weightings
  of a finite set of scalars of a domain with the same power sums in all positive degrees agree
  at the nonzero scalars; in characteristic zero, this is how traces of powers of an operator
  determine the dimensions of its generalized eigenspaces of nonzero eigenvalue.
* `Matrix.rectVandermonde_one_mulVec` and `Matrix.rectVandermonde_one_mulVec_degreeLTEquiv`: the
  product of a rectangular Vandermonde matrix with a vector is the vector of values of a polynomial
  at the points.
* `Matrix.rectVandermonde_one_mulVec_eq_zero_iff`: over a domain, with at least `n` distinct
  points the rectangular Vandermonde matrix with `n` columns has trivial kernel.
* `Matrix.rank_rectVandermonde_one`: **the rank of a rectangular Vandermonde matrix**
  `rectVandermonde v 1 n` of distinct points is `min n |α|`.
* `Matrix.isUnit_vandermonde_iterate`: over a field, the Vandermonde matrix of the nodes
  `x, f x, …, f^[n - 1] x` is invertible when `n` is at most the minimal period of `x`.
* `Matrix.vandermonde_iterate_finRotate`: if `f` preserves multiplication and `1`, and
  `f^[n] x = x`, then `f` maps each row of that matrix to the next one, cyclically.
* `Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde_mul_prod_coeff`: over any commutative
  ring, the determinant of the evaluation matrix of polynomials `p j` with `(p j).natDegree ≤ j`
  is `det (vandermonde v) * ∏ i, (p i).coeff i`.
* `Matrix.det_eval_mul_eq_prod_coeff_mul_prod_mul_det_vandermonde`: the weighted form
  `det [pᵢ(vⱼ) g(vⱼ)] = ∏ᵢ (pᵢ).coeff i * ∏ⱼ g(vⱼ) * det (vandermonde v)`, the evaluation
  determinant of an orthogonal polynomial ensemble.
* `TauCeti.det_eval_eq_zero_of_card_lt_of_forall_support_subset`: over any commutative ring, an
  evaluation matrix `(Q j).eval (α i)` has zero determinant when a finset `s` of cardinality
  strictly greater than `t.card` indexes polynomials `Q j` each with `support ⊆ t`.
* `TauCeti.det_of_zpow_add`: the factor `(∏ r) ^ c` of a generalized Vandermonde determinant
  `det (r i ^ (c + k j))` with integer exponents.
* `Nat.Prime.not_natCast_dvd_det_vandermonde_of_injective`: for a prime `p`, if `γ : Fin n → ℤ`
  is injective modulo `p`, then `p` does not divide the Vandermonde determinant of `γ`.
-/

public section

namespace TauCeti

open Finset Matrix Polynomial

/-- The Vandermonde determinant is the product of the gaps `dⱼ - dᵢ` over the pairs `i < j`, indexed
by the strictly increasing pairs. This is `Matrix.det_vandermonde` with a single product. -/
theorem det_vandermonde_eq_prod_finStrictUpper {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → R) :
    (vandermonde d).det = ∏ ij : FinStrictUpper n, (d ij.val.2 - d ij.val.1) := by
  rw [det_vandermonde]
  exact (prod_increasingPairs_eq_prod_prod_Ioi (fun i j ↦ d j - d i)).symm

/-- The Vandermonde determinant of `v` is a unit exactly when the differences `v i - v j` of
distinct nodes are units. -/
theorem isUnit_det_vandermonde_iff {R : Type*} [CommRing R] {n : ℕ} {v : Fin n → R} :
    IsUnit (vandermonde v).det ↔ Pairwise fun i j ↦ IsUnit (v i - v j) := by
  simp only [det_vandermonde, IsUnit.prod_iff, Finset.mem_Ioi, Finset.mem_univ, true_imp_iff]
  refine ⟨fun h i j hij ↦ ?_, fun h i j hij ↦ h hij.ne'⟩
  rcases hij.lt_or_gt with hij | hij
  · simpa using (h i j hij).neg
  · exact h j i hij

/-- The absolute Vandermonde determinant to any natural power is the corresponding product
of powered absolute gaps. -/
theorem abs_det_vandermonde_pow_eq_prod {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} (d : Fin n → R) (k : ℕ) :
    |(vandermonde d).det| ^ k = ∏ ij : FinStrictUpper n, |d ij.val.2 - d ij.val.1| ^ k := by
  rw [det_vandermonde_eq_prod_finStrictUpper, Finset.abs_prod, Finset.prod_pow]

/-- Permuting the nodes multiplies the Vandermonde determinant by the sign of the permutation. -/
theorem det_vandermonde_comp_perm {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R)
    (σ : Equiv.Perm (Fin n)) :
    (vandermonde (v ∘ σ)).det = Equiv.Perm.sign σ * (vandermonde v).det := by
  have hV : vandermonde (v ∘ σ) = (vandermonde v).submatrix σ id := by
    ext i j
    simp [vandermonde_apply]
  rw [hV, det_permute]

/-- Scaling the `n` nodes by `c` multiplies the Vandermonde determinant by `c ^ (n(n - 1)/2)`. -/
theorem det_vandermonde_const_mul {R : Type*} [CommRing R] {n : ℕ} (c : R) (v : Fin n → R) :
    (vandermonde fun i ↦ c * v i).det = c ^ n.choose 2 * (vandermonde v).det := by
  have hV : vandermonde (fun i ↦ c * v i) =
      of fun i j : Fin n ↦ c ^ (j : ℕ) * vandermonde v i j := by
    ext i j
    simp [vandermonde_apply, mul_pow]
  rw [hV, det_mul_row, prod_pow_eq_pow_sum, Fin.sum_val_eq_choose_two]

/-- A ring homomorphism maps the Vandermonde determinant of the nodes `v i` to the Vandermonde
determinant of their images. -/
theorem _root_.RingHom.map_det_vandermonde {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (v : Fin n → R) :
    f (vandermonde v).det = (vandermonde fun i ↦ f (v i)).det := by
  simp only [det_vandermonde, map_prod, map_sub]

/-- A ring homomorphism that sends the Vandermonde determinant of `v` to a unit, for instance the
map to a localization away from it, sends the differences of distinct nodes to units. -/
theorem _root_.RingHom.isUnit_map_sub_of_isUnit_map_det_vandermonde {R S : Type*} [CommRing R]
    [CommRing S] (f : R →+* S) {n : ℕ} {v : Fin n → R} (h : IsUnit (f (vandermonde v).det))
    {i j : Fin n} (hij : i ≠ j) : IsUnit (f (v i - v j)) := by
  rw [RingHom.map_det_vandermonde, isUnit_det_vandermonde_iff] at h
  simpa using h hij

/-- Permuting the nodes does not change the absolute value of the Vandermonde determinant, which
it multiplies by the sign of the permutation (`TauCeti.det_vandermonde_comp_perm`). Only a lattice
order is needed, whereas `Matrix.abs_det_submatrix_equiv_equiv` asks for a linearly ordered ring. -/
theorem abs_det_vandermonde_comp_perm {R : Type*} [CommRing R] [Lattice R] {n : ℕ}
    (v : Fin n → R) (σ : Equiv.Perm (Fin n)) :
    |(vandermonde (v ∘ σ)).det| = |(vandermonde v).det| := by
  rw [det_vandermonde_comp_perm]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The Vandermonde determinant of `v₀, …, vₙ`, with the factors containing the node `vⱼ` collected:
`(-1)ʲ Δ(v) = ∏_{i ≠ j} (vᵢ - vⱼ) · Δ(v^(j))`, where `v^(j)` lists the other nodes in order. -/
theorem _root_.Matrix.neg_one_pow_mul_det_vandermonde {R : Type*} [CommRing R] {n : ℕ}
    (v : Fin (n + 1) → R) (j : Fin (n + 1)) :
    (-1) ^ (j : ℕ) * (vandermonde v).det =
      (∏ i, (v (j.succAbove i) - v j)) * (vandermonde (v ∘ j.succAbove)).det := by
  -- Move the node `vⱼ` to the front; for the first node the identity is a regrouping of factors.
  have h := det_vandermonde_comp_perm v j.cycleRange.symm
  have hs : ((Equiv.Perm.sign j.cycleRange.symm : ℤ) : R) = (-1) ^ (j : ℕ) := by
    simp [Equiv.Perm.sign_symm, Fin.sign_cycleRange]
  have h₀ (w : Fin (n + 1) → R) : (vandermonde w).det =
      (∏ i : Fin n, (w i.succ - w 0)) * (vandermonde (w ∘ Fin.succ)).det := by
    simp only [det_vandermonde, Fin.prod_univ_succ (n := n), Fin.prod_Ioi_zero, Fin.prod_Ioi_succ,
      Function.comp_apply]
  rw [hs] at h
  rw [← h, h₀]
  simp [Function.comp_def]

/-- The absolute Vandermonde determinants of `n + 1` nodes and of the nodes other than the first
multiply to the product of the absolute gaps from each node other than the first to all the others:
a gap between two such nodes occurs twice, and a gap to the first node once. -/
theorem abs_det_vandermonde_mul_abs_det_vandermonde_comp_succ {R : Type*} [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ} (v : Fin (n + 1) → R) :
    |(vandermonde v).det| * |(vandermonde (v ∘ Fin.succ)).det| =
      ∏ i : Fin n, ∏ j, |v i.succ - v (i.succ.succAbove j)| := by
  -- Split off the gaps to the first node, on both sides.
  have hrow (i : Fin n) : ∏ j, |v i.succ - v (i.succ.succAbove j)| =
      |v i.succ - v 0| * ∏ j ∈ {i}ᶜ, |v i.succ - v j.succ| := by
    rw [Fin.prod_univ_succAbove_eq_erase fun j ↦ |v i.succ - v j|, ← filter_ne', prod_filter,
      Fin.prod_univ_succ, ite_eq_left (Fin.succ_ne_zero i).symm, compl_singleton, ← filter_ne',
      prod_filter]
    simp only [ne_eq, Fin.succ_inj]
  have hdet : |(vandermonde v).det| =
      (∏ i : Fin n, |v i.succ - v 0|) * |(vandermonde (v ∘ Fin.succ)).det| := by
    simpa [abs_mul, abs_prod, Function.comp_def] using
      congrArg abs (Matrix.neg_one_pow_mul_det_vandermonde v 0)
  rw [prod_congr rfl fun i _ ↦ hrow i, prod_mul_distrib, hdet, mul_assoc,
    ← prod_prod_Ioi_mul_eq_prod_prod_off_diag fun j i : Fin n ↦ |v i.succ - v j.succ|]
  simp only [det_vandermonde, abs_prod, Function.comp_apply, prod_mul_distrib,
    abs_sub_comm (v (Fin.succ _)) (v (Fin.succ _))]

/-- The product `∏_{i < j} (j - i)` of the differences of the nodes `0, 1, ..., n - 1` is the
superfactorial `sf (n - 1) = 0! * 1! * ... * (n-1)!`: it is the Vandermonde determinant of these
nodes (`Matrix.det_vandermonde_id_eq_superFactorial`).  Stated over any commutative ring. -/
theorem prod_Ioi_sub_eq_superFactorial (R : Type*) [CommRing R] (n : ℕ) :
    (∏ i : Fin n, ∏ j ∈ Ioi i, ((j : R) - i)) = ((n - 1).superFactorial : R) := by
  cases n with
  | zero => simp
  | succ m =>
    have h := Matrix.det_vandermonde_id_eq_superFactorial (R := R) m
    rw [Matrix.det_vandermonde] at h
    simpa using h

/-! ### The box-sum identity -/

/-- The Vandermonde determinant of a node vector, computed in the falling-factorial basis: the
falling factorials are monic of degree `j`, so they give the same determinant as the powers. -/
private theorem det_vandermonde_eq_det_descPochhammer {R : Type*} [CommRing R] [Nontrivial R]
    (m : ℕ) (y : Fin m → R) :
    (Matrix.vandermonde y).det
      = (Matrix.of fun i j : Fin m => (descPochhammer R (j : ℕ)).eval (y i)).det :=
  Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde y
    (fun j => descPochhammer R (j : ℕ)) (fun j => descPochhammer_natDegree (j : ℕ))
    (fun j => monic_descPochhammer (j : ℕ))

/-- **The row reduction.**  The `n × n` matrix of differences of falling factorials at the
consecutive nodes `xᵢ`, `xᵢ₊₁` has the same determinant as the `(n+1) × (n+1)` Vandermonde matrix
of the nodes themselves: it is obtained from the falling-factorial form of the latter by
subtracting each row from its successor and deleting the constant column `j = 0`. -/
private theorem det_descPochhammer_sub_eq_det_vandermonde {n : ℕ} (x : Fin (n + 1) → ℤ) :
    (Matrix.of fun i j : Fin n =>
        (descPochhammer ℤ ((j : ℕ) + 1)).eval (x i.succ)
          - (descPochhammer ℤ ((j : ℕ) + 1)).eval (x i.castSucc)).det
      = (Matrix.vandermonde x).det := by
  rw [det_vandermonde_eq_det_descPochhammer (n + 1) x,
    Matrix.det_eq_det_of_col_zero_eq_one _ fun _ => by simp]
  simp

/-- **Summing Vandermonde determinants over a box of nested intervals.**  For integers
`x₀ ≤ x₁ ≤ ⋯ ≤ xₙ`, the Vandermonde determinant of `y`, summed over all integer vectors with
`xᵢ ≤ yᵢ ≤ xᵢ₊₁ - 1`, is the Vandermonde determinant of `x` divided by `n !`; the statement clears
that denominator, so it is an identity over `ℤ`.

The hypothesis is exactly what makes each interval a range of summation; the nodes are otherwise
arbitrary integers, of either sign. -/
theorem factorial_mul_sum_det_vandermonde {n : ℕ} (x : Fin (n + 1) → ℤ)
    (hx : ∀ i : Fin n, x i.castSucc ≤ x i.succ) :
    (Nat.factorial n : ℤ) *
        ∑ y ∈ Finset.Icc (fun i : Fin n => x i.castSucc) (fun i : Fin n => x i.succ - 1),
          (Matrix.vandermonde y).det
      = (Matrix.vandermonde x).det := by
  classical
  -- Multilinearity of the determinant in the rows, used in every row at once: a term of the
  -- expansion is a choice of one summand in each row, so the terms are indexed by the box.
  have hbox := Matrix.det_of_sum_rows (fun i : Fin n => Finset.Icc (x i.castSucc) (x i.succ - 1))
    fun (_ : Fin n) (t : ℤ) (j : Fin n) => (descPochhammer ℤ (j : ℕ)).eval t
  have hsum : (∑ y ∈ Finset.Icc (fun i : Fin n => x i.castSucc) (fun i : Fin n => x i.succ - 1),
      (Matrix.vandermonde y).det)
      = (Matrix.of fun i j : Fin n =>
          ∑ t ∈ Finset.Icc (x i.castSucc) (x i.succ - 1),
            (descPochhammer ℤ (j : ℕ)).eval t).det := by
    rw [hbox]
    exact Finset.sum_congr rfl fun y _ => det_vandermonde_eq_det_descPochhammer n y
  have hscale : (Matrix.of fun i j : Fin n =>
        (descPochhammer ℤ ((j : ℕ) + 1)).eval (x i.succ)
          - (descPochhammer ℤ ((j : ℕ) + 1)).eval (x i.castSucc))
      = (Matrix.of fun i j : Fin n =>
          ∑ t ∈ Finset.Icc (x i.castSucc) (x i.succ - 1),
            (descPochhammer ℤ (j : ℕ)).eval t)
        * Matrix.diagonal fun j : Fin n => ((j : ℕ) : ℤ) + 1 := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.of_apply, Matrix.of_apply, mul_comm]
    rw [Finset.Icc_sub_one_right_eq_Ico]
    exact (sum_Ico_descPochhammer_eval (j : ℕ) (hx i)).symm
  have hdet := det_descPochhammer_sub_eq_det_vandermonde x
  rw [hscale, Matrix.det_mul, Matrix.det_diagonal] at hdet
  simp only [← Nat.cast_add_one, ← Nat.cast_prod] at hdet
  rw [Fin.prod_univ_eq_prod_range (fun k : ℕ => k + 1) n,
    Finset.prod_range_add_one_eq_factorial] at hdet
  rw [hsum, mul_comm, hdet]

/-! ### The lowering identity -/

/-- Lowering one node of a Vandermonde matrix by one, read in the falling-factorial basis: only
the corresponding row of the matrix changes. -/
private theorem det_vandermonde_update_sub_one {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ}
    (y : Fin m → R) (i : Fin m) :
    (Matrix.vandermonde (Function.update y i (y i - 1))).det
      = ((Matrix.of fun k j : Fin m => (descPochhammer R (j : ℕ)).eval (y k)).updateRow i
          fun j : Fin m => (descPochhammer R (j : ℕ)).eval (y i - 1)).det := by
  classical
  rw [det_vandermonde_eq_det_descPochhammer]
  congr 1
  ext k j
  rcases eq_or_ne k i with rfl | h
  · simp
  · simp [Matrix.updateRow_ne h, Function.update_of_ne h]

/-- **The left shift of a lowered node.**  Weighting by `yᵢ` the Vandermonde determinant with the
node `yᵢ` lowered by one gives `yᵢ` times the falling-factorial determinant of `y`, less the same
determinant with its `i`-th row scaled entry by entry by the degrees `j`. -/
private theorem mul_det_vandermonde_update_sub_one {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ}
    (y : Fin m → R) (i : Fin m) {N : Matrix (Fin m) (Fin m) R}
    (hNdef : N = Matrix.of fun k j : Fin m => (descPochhammer R (j : ℕ)).eval (y k)) :
    y i * (Matrix.vandermonde (Function.update y i (y i - 1))).det
      = y i * N.det - (N.updateRow i fun j : Fin m => ((j : ℕ) : R) * N i j).det := by
  have hrow : (y i • fun j : Fin m => (descPochhammer R (j : ℕ)).eval (y i - 1))
      = (y i • N i) - fun j : Fin m => ((j : ℕ) : R) * N i j := by
    funext j
    -- the left shift `x · (x - 1)^{underline j} = x^{underline (j+1)}` …
    have hleft : (descPochhammer R ((j : ℕ) + 1)).eval (y i)
        = y i * (descPochhammer R (j : ℕ)).eval (y i - 1) := by
      simpa using descPochhammer_succ_eval_add_one (j : ℕ) (y i - 1)
    -- … against the trailing factor `x^{underline (j+1)} = x^{underline j} · (x - j)`
    have hright := descPochhammer_succ_eval (S := R) (j : ℕ) (y i)
    simp only [hNdef, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [← hleft, hright]
    ring
  -- the determinant is alternating in the rows, so the difference of rows splits it in two
  have hsplit : (N.updateRow i ((y i • N i) - fun j : Fin m => ((j : ℕ) : R) * N i j)).det
      = (N.updateRow i (y i • N i)).det
        - (N.updateRow i fun j : Fin m => ((j : ℕ) : R) * N i j).det :=
    Matrix.detRowAlternating.map_update_sub N i _ _
  rw [det_vandermonde_update_sub_one, ← Matrix.det_updateRow_smul, ← hNdef, hrow, hsplit,
    Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

/-- **The lowering identity for Vandermonde determinants.**  Lowering a single node by one and
weighting by that node, then summing over the nodes, multiplies the Vandermonde determinant by the
total of the nodes less `0 + 1 + ⋯ + (m - 1)`. -/
theorem sum_mul_det_vandermonde_update_sub_one {R : Type*} [CommRing R] {m : ℕ} (y : Fin m → R) :
    (∑ i, y i * (Matrix.vandermonde (Function.update y i (y i - 1))).det)
      = ((∑ i, y i) - ∑ i : Fin m, ((i : ℕ) : R)) * (Matrix.vandermonde y).det := by
  classical
  -- over the trivial ring there is nothing to prove, and the falling factorials have no degree
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  rw [Finset.sum_congr rfl fun i _ => mul_det_vandermonde_update_sub_one y i rfl,
    Finset.sum_sub_distrib, ← Finset.sum_mul, Matrix.sum_det_updateRow_mul_row,
    det_vandermonde_eq_det_descPochhammer]
  ring

/-- Replacing each column `j` of the falling-factorial matrix by the column of the next falling
factorial, with weight `w j`, and summing the determinants: every column but the last now repeats
its successor, so only the last one survives. -/
private theorem sum_det_updateRow_mul_descPochhammer_succ {R : Type*} [CommRing R] {k : ℕ}
    (y : Fin (k + 1) → R) (w : Fin (k + 1) → R) :
    ∑ i, ((Matrix.of fun a j : Fin (k + 1) => (descPochhammer R (j : ℕ)).eval (y a)).updateRow i
        fun j => w j * (descPochhammer R ((j : ℕ) + 1)).eval (y i)).det
      = w (Fin.last k) *
          ((Matrix.of fun a j : Fin (k + 1) => (descPochhammer R (j : ℕ)).eval (y a)).updateCol
            (Fin.last k) fun a => (descPochhammer R (k + 1)).eval (y a)).det := by
  set N : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun a j : Fin (k + 1) => (descPochhammer R (j : ℕ)).eval (y a) with hNdef
  -- pass from rows to columns, and pull the weight out of each column
  have hcol : ∀ j : Fin (k + 1),
      (N.updateCol j fun a => w j * (descPochhammer R ((j : ℕ) + 1)).eval (y a)).det
        = w j * (N.updateCol j fun a => (descPochhammer R ((j : ℕ) + 1)).eval (y a)).det := by
    intro j
    rw [← Matrix.det_updateCol_smul]
    simp only [Pi.smul_def, smul_eq_mul]
  -- the replaced column `j` of an earlier index now equals the untouched column `j + 1`
  have hzero : ∀ j : Fin k,
      (N.updateCol j.castSucc fun a => (descPochhammer R ((j.castSucc : ℕ) + 1)).eval (y a)).det
        = 0 :=
    fun j => Matrix.det_zero_of_column_eq (i := j.castSucc) (j := j.succ)
      j.castSucc_lt_succ.ne fun a => by
        rw [Matrix.updateCol_self, Matrix.updateCol_ne j.castSucc_lt_succ.ne', hNdef,
          Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
  have hrow := (Matrix.sum_det_updateRow_eq_trace_adjugate_mul N
    fun i j => w j * (descPochhammer R ((j : ℕ) + 1)).eval (y i)).trans
      (Matrix.sum_det_updateCol_eq_trace_adjugate_mul N _).symm
  beta_reduce at hrow
  rw [hrow, Finset.sum_congr rfl fun j _ => hcol j, Fin.sum_univ_castSucc,
    Finset.sum_eq_zero fun j _ => by rw [hzero j, mul_zero], zero_add, Fin.val_last]

/-- **The second lowering identity for Vandermonde determinants.**  Lowering a single node by one
and weighting by the square of that node, then summing over the nodes, multiplies the Vandermonde
determinant by `∑ yᵢ² - ∑ i² - (m - 1) (∑ yᵢ - ∑ i)`, the sums of `i` running over
`0, 1, …, m - 1`.  Together with `TauCeti.sum_mul_det_vandermonde_update_sub_one` it computes the
lowering sum for the weights `yᵢ`, `yᵢ²` and their linear combinations. -/
theorem sum_sq_mul_det_vandermonde_update_sub_one {R : Type*} [CommRing R] {m : ℕ}
    (y : Fin m → R) :
    (∑ i, y i ^ 2 * (Matrix.vandermonde (Function.update y i (y i - 1))).det)
      = ((∑ i, y i ^ 2) - ∑ i : Fin m, ((i : ℕ) : R) ^ 2
          - ((m : R) - 1) * ((∑ i, y i) - ∑ i : Fin m, ((i : ℕ) : R)))
        * (Matrix.vandermonde y).det := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  -- with no nodes both sides vanish
  obtain _ | k := m
  · simp
  set N : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
    Matrix.of fun a j : Fin (k + 1) => (descPochhammer R (j : ℕ)).eval (y a) with hNdef
  -- multiplying the row `j ↦ j · yᵢ^{underline j}` by `yᵢ` splits it in two
  have hsplit : ∀ i, y i • (fun j : Fin (k + 1) => ((j : ℕ) : R) * N i j)
      = (fun j : Fin (k + 1) => ((j : ℕ) : R) ^ 2 * N i j)
        + fun j : Fin (k + 1) => ((j : ℕ) : R) * (descPochhammer R ((j : ℕ) + 1)).eval (y i) := by
    intro i
    funext j
    simp only [hNdef, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    linear_combination ((j : ℕ) : R) * mul_descPochhammer_eval (j : ℕ) (y i)
  have hterm : ∀ i, y i ^ 2 * (Matrix.vandermonde (Function.update y i (y i - 1))).det
      = y i ^ 2 * N.det - (N.updateRow i fun j => ((j : ℕ) : R) ^ 2 * N i j).det
        - (N.updateRow i fun j => ((j : ℕ) : R) *
            (descPochhammer R ((j : ℕ) + 1)).eval (y i)).det := by
    intro i
    rw [pow_two, mul_assoc, mul_det_vandermonde_update_sub_one y i hNdef, mul_sub,
      ← Matrix.det_updateRow_smul, hsplit, Matrix.det_updateRow_add]
    ring
  -- the same splitting with weight one identifies the surviving column determinant
  have hlast : ((N.updateCol (Fin.last k)) fun a => (descPochhammer R (k + 1)).eval (y a)).det
      = ((∑ i, y i) - ∑ i : Fin (k + 1), ((i : ℕ) : R)) * N.det := by
    have hone := sum_det_updateRow_mul_descPochhammer_succ y fun _ => 1
    have hrow : ∀ i, (N.updateRow i (y i • N i)).det
        = (N.updateRow i fun j => ((j : ℕ) : R) * N i j).det
          + (N.updateRow i fun j => 1 * (descPochhammer R ((j : ℕ) + 1)).eval (y i)).det := by
      intro i
      rw [← Matrix.det_updateRow_add]
      congr 2
      funext j
      simp only [hNdef, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, one_mul]
      linear_combination mul_descPochhammer_eval (j : ℕ) (y i)
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hrow i
    simp only [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self] at hsum
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Matrix.sum_det_updateRow_mul_row, hone,
      one_mul] at hsum
    linear_combination -hsum
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Matrix.sum_det_updateRow_mul_row, sum_det_updateRow_mul_descPochhammer_succ,
    hlast, det_vandermonde_eq_det_descPochhammer, Fin.val_last]
  push_cast
  ring

/-- The Vandermonde determinant of the first `m` values of a sequence, as a product of the
differences over the ordered pairs of `Finset.range m`.  The sign is left as an unevaluated power
of `-1`: the lowering identity multiplies it into both of its sides, where it cancels. -/
private theorem det_vandermonde_eq_prod_range {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) :
    (Matrix.vandermonde fun i : Fin m => b i).det
      = (-1) ^ (∑ i : Fin m, (Finset.Ioi i).card)
        * ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m, (b k - b l) := by
  classical
  have hIoi : ∀ i : Fin m, ∏ j ∈ Finset.Ioi i, (b j - b i)
      = (-1) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (b i - b j) := by
    intro i
    rw [← Finset.prod_neg]
    exact Finset.prod_congr rfl fun j _ => by simp
  rw [Matrix.det_vandermonde, Finset.prod_congr rfl fun i _ => hIoi i, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, Fin.prod_prod_Ioi_eq_prod_range_prod_Ico m fun k l => b k - b l]

/-- Unwinding a weighted lowering identity: if weighting by `g yᵢ` the Vandermonde determinants
with one node `yᵢ` lowered by one, and summing over the nodes, gives `c` times the Vandermonde
determinant, then the same holds for the products of the differences over the ordered pairs of an
initial segment of `ℕ`. -/
private theorem sum_mul_prod_sub_update_sub_one_of_det {R : Type*} [CommRing R] (m : ℕ)
    (b : ℕ → R) (g : R → R) (c : R)
    (h : (∑ i : Fin m, g (b i) *
        (Matrix.vandermonde (Function.update (fun k : Fin m => b k) i (b i - 1))).det)
      = c * (Matrix.vandermonde fun i : Fin m => b i).det) :
    (∑ i ∈ Finset.range m, g (b i) *
        ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m,
          (Function.update b i (b i - 1) k - Function.update b i (b i - 1) l))
      = c * ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m, (b k - b l) := by
  classical
  have hupd : ∀ i : Fin m, Function.update (fun k : Fin m => b k) i (b (i : ℕ) - 1)
      = fun k : Fin m => Function.update b (i : ℕ) (b (i : ℕ) - 1) (k : ℕ) := by
    intro i
    funext k
    rcases eq_or_ne k i with rfl | h
    · simp
    · rw [Function.update_of_ne h, Function.update_of_ne fun hc => h (Fin.val_injective hc)]
  have hterm : ∀ i : Fin m,
      (Matrix.vandermonde (Function.update (fun k : Fin m => b k) i (b (i : ℕ) - 1))).det
        = (-1) ^ (∑ i : Fin m, (Finset.Ioi i).card)
          * ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m,
              (Function.update b (i : ℕ) (b (i : ℕ) - 1) k
                - Function.update b (i : ℕ) (b (i : ℕ) - 1) l) := by
    intro i
    rw [hupd i, det_vandermonde_eq_prod_range m (Function.update b (i : ℕ) (b (i : ℕ) - 1))]
  rw [Finset.sum_congr rfl fun i _ => by rw [hterm i], det_vandermonde_eq_prod_range m b] at h
  rw [← Fin.sum_univ_eq_sum_range (fun i : ℕ => g (b i) * ∏ k ∈ Finset.range m,
      ∏ l ∈ Finset.Ico (k + 1) m,
        (Function.update b i (b i - 1) k - Function.update b i (b i - 1) l)) m]
  -- A power of `-1` is a unit even when the coefficient ring has zero divisors.
  apply ((isUnit_neg_one (α := R)).pow (∑ i : Fin m, (Finset.Ioi i).card)).mul_right_inj.mp
  simpa only [Finset.mul_sum, mul_left_comm] using h

/-- **The lowering identity, unwound.**  For a sequence in a commutative ring, the product of the
differences over the ordered pairs below a bound, with one term of the sequence lowered by one and
the result weighted by that term, summed over the terms below the bound, is the total of the terms
below the bound less `0 + 1 + ⋯ + (m - 1)`, times the product of the differences of the original
sequence. -/
theorem sum_mul_prod_sub_update_sub_one {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) :
    (∑ i ∈ Finset.range m, b i *
        ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m,
          (Function.update b i (b i - 1) k - Function.update b i (b i - 1) l))
      = ((∑ i ∈ Finset.range m, b i) - ∑ i ∈ Finset.range m, (i : R))
        * ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m, (b k - b l) := by
  rw [← Fin.sum_univ_eq_sum_range b m, ← Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : R)) m]
  exact sum_mul_prod_sub_update_sub_one_of_det m b id _
    (sum_mul_det_vandermonde_update_sub_one fun i : Fin m => b i)

/-- **The second lowering identity, unwound.**  For a sequence in a commutative ring, the product
of the differences over the ordered pairs below a bound `m`, with one term of the sequence lowered
by one and the result weighted by the square of that term, summed over the terms below the bound,
is `∑ bᵢ² - ∑ i² - (m - 1) (∑ bᵢ - ∑ i)` times the product of the differences of the original
sequence, all sums running over `i < m`. -/
theorem sum_sq_mul_prod_sub_update_sub_one {R : Type*} [CommRing R] (m : ℕ) (b : ℕ → R) :
    (∑ i ∈ Finset.range m, b i ^ 2 *
        ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m,
          (Function.update b i (b i - 1) k - Function.update b i (b i - 1) l))
      = ((∑ i ∈ Finset.range m, b i ^ 2) - ∑ i ∈ Finset.range m, (i : R) ^ 2
          - ((m : R) - 1) * ((∑ i ∈ Finset.range m, b i) - ∑ i ∈ Finset.range m, (i : R)))
        * ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m, (b k - b l) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => b i ^ 2) m,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : R) ^ 2) m, ← Fin.sum_univ_eq_sum_range b m,
    ← Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : R)) m]
  exact sum_mul_prod_sub_update_sub_one_of_det m b (· ^ 2) _
    (sum_sq_mul_det_vandermonde_update_sub_one fun i : Fin m => b i)

/-- Over a domain, the matrix of falling factorials `(descPochhammer R i).eval (x j)` has nonzero
determinant at pairwise distinct nodes. -/
theorem det_descPochhammer_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {x : Fin n → R} (hx : Function.Injective x) :
    (Matrix.of fun i j : Fin n => (descPochhammer R (i : ℕ)).eval (x j)).det ≠ 0 := by
  have hv := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  rw [det_vandermonde_eq_det_descPochhammer, ← Matrix.det_transpose] at hv
  exact hv

/-! ### Integrality of weighted Vandermonde determinants -/

/-- **Integrality for a weighted Vandermonde determinant.**  Let `p j` be monic of degree `j` and
suppose that `d j` divides the weighted value `w i * (p j).eval (u i)` at every node.  Then
`∏ j, d j` divides `∏ i, w i * det (vandermonde u)`: replacing the column of `u^j` by that of the
values of `p j` does not change the determinant, after which column `j` of the weighted matrix is a
multiple of `d j`.  With `p j` the falling factorial and `w = 1` this is the argument of Mathlib's
`Matrix.superFactorial_dvd_vandermonde_det`. -/
theorem prod_dvd_prod_mul_det_vandermonde {R : Type*} [CommRing R] {n : ℕ} (u w d : Fin n → R)
    (p : Fin n → R[X]) (hdeg : ∀ j, (p j).natDegree = j) (hmonic : ∀ j, (p j).Monic)
    (hdvd : ∀ i j, d j ∣ w i * (p j).eval (u i)) :
    (∏ j, d j) ∣ (∏ i, w i) * (Matrix.vandermonde u).det := by
  choose c hc using hdvd
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ p hdeg hmonic,
    ← Matrix.det_mul_column]
  have hmat : (Matrix.of fun i j : Fin n =>
        w i * Matrix.of (fun i j : Fin n => (p j).eval (u i)) i j)
      = Matrix.of fun i j : Fin n => d j * c i j := by
    ext i j
    simp only [Matrix.of_apply, hc]
  have hrow := Matrix.det_mul_row d (Matrix.of c)
  simp only [Matrix.of_apply] at hrow
  rw [hmat, hrow]
  exact dvd_mul_right _ _

/-- **Integrality for a weighted Vandermonde product.**  For sequences of nodes `uₖ` and weights
`wₖ`, if `p j` is monic of degree `j` for `j < m` and `d j` divides `wᵢ * (p j).eval (uᵢ)` for
`i, j < m`, then
`∏_{k < m} d k` divides `∏_{k < m} wₖ · ∏_{k < l < m} (uₖ - uₗ)`.  This is
`TauCeti.prod_dvd_prod_mul_det_vandermonde` with the determinant expanded; the sign relating the two
orders of the differences does not affect divisibility. -/
theorem prod_dvd_prod_mul_prod_sub {R : Type*} [CommRing R] (m : ℕ) (u w d : ℕ → R)
    (p : ℕ → R[X]) (hdeg : ∀ j < m, (p j).natDegree = j) (hmonic : ∀ j < m, (p j).Monic)
    (hdvd : ∀ i < m, ∀ j < m, d j ∣ w i * (p j).eval (u i)) :
    (∏ k ∈ Finset.range m, d k)
      ∣ ∏ k ∈ Finset.range m, w k * ∏ l ∈ Finset.Ico (k + 1) m, (u k - u l) := by
  have h := prod_dvd_prod_mul_det_vandermonde (fun i : Fin m => u i) (fun i => w i)
    (fun j => d j) (fun j => p j) (fun j => hdeg j j.isLt) (fun j => hmonic j j.isLt)
    fun i j => hdvd i i.isLt j j.isLt
  rw [det_vandermonde_eq_prod_range m u, mul_left_comm] at h
  have hunit := (isUnit_neg_one (α := R)).pow (∑ i : Fin m, (Finset.Ioi i).card)
  simpa only [Fin.prod_univ_eq_prod_range, Finset.prod_mul_distrib] using hunit.dvd_mul_left.mp h

/-! ### Products of squared differences, weighted by the nodes -/

/-- The divisor `1! · 3! ⋯ (2n - 1)!` of the odd Vandermonde product is positive, so it may be
cancelled. -/
theorem prod_factorial_two_mul_add_one_pos (n : ℕ) :
    0 < ∏ k ∈ Finset.range n, ((2 * k + 1).factorial : ℤ) := by
  exact_mod_cast Nat.prod_factorial_pos (Finset.range n) fun k => 2 * k + 1

/-- **Integrality for the odd Vandermonde product.**  For integer nodes `xᵢ`, the product
`∏ᵢ xᵢ · det (vandermonde (xᵢ²)) = ∏ᵢ xᵢ · ∏_{i < j} (xⱼ² - xᵢ²)` is divisible by
`1! · 3! ⋯ (2n - 1)!`.  This is the analogue, for the odd powers `x, x³, …, x^{2n-1}`, of
Mathlib's `Matrix.superFactorial_dvd_vandermonde_det` for the powers `1, x, …, x^{n-1}`. -/
theorem prod_factorial_dvd_prod_mul_det_vandermonde_sq {n : ℕ} (x : Fin n → ℤ) :
    (∏ k ∈ Finset.range n, ((2 * k + 1).factorial : ℤ))
      ∣ (∏ i, x i) * (Matrix.vandermonde fun i => x i ^ 2).det := by
  -- Replace the column of `x^{2k+1}` by the column of the monic odd polynomial
  -- `x (x² - 1²) ⋯ (x² - k²)`, whose values are multiples of `(2k + 1)!`.
  rw [← Fin.prod_univ_eq_prod_range (fun k => ((2 * k + 1).factorial : ℤ)) n]
  exact prod_dvd_prod_mul_det_vandermonde _ x _
    (fun j => ∏ m ∈ Finset.range j, (X - C (((m : ℤ) + 1) ^ 2)))
    (fun j => by rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range])
    (fun j => monic_prod_X_sub_C _ _)
    fun i j => by simpa [eval_prod] using factorial_dvd_mul_prod_sq_sub_sq j (x i)

/-- **Integrality for the odd Vandermonde product, unwound.**  For a sequence of integers, the
product `∏_{k < m} bₖ · ∏_{k < l < m} (bₖ² - bₗ²)` is divisible by `1! · 3! ⋯ (2m - 1)!`.  This is
`TauCeti.prod_factorial_dvd_prod_mul_det_vandermonde_sq` with the determinant expanded. -/
theorem prod_factorial_dvd_prod_mul_prod_sq_sub_sq (m : ℕ) (b : ℕ → ℤ) :
    (∏ k ∈ Finset.range m, ((2 * k + 1).factorial : ℤ))
      ∣ ∏ k ∈ Finset.range m, b k * ∏ l ∈ Finset.Ico (k + 1) m, (b k ^ 2 - b l ^ 2) :=
  prod_dvd_prod_mul_prod_sub m (fun k => b k ^ 2) b _
    (fun j => ∏ m ∈ Finset.range j, (X - C (((m : ℤ) + 1) ^ 2)))
    (fun j _ => by rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range])
    (fun j _ => monic_prod_X_sub_C _ _)
    fun i _ j _ => by simpa [eval_prod] using factorial_dvd_mul_prod_sq_sub_sq j (b i)

/-- The divisor `2!/2 · 4!/2 ⋯ (2m)!/2` of the even Vandermonde product is positive, so it may
be cancelled. -/
theorem prod_add_one_mul_factorial_two_mul_add_one_pos (m : ℕ) :
    0 < ∏ k ∈ Finset.range m, ((k + 1) * (2 * k + 1).factorial : ℤ) :=
  Finset.prod_pos fun k _ => by positivity

/-- The products `∏_{c < j} (j² - c²)` for `j < m`, the rows of the even Vandermonde product at the
nodes `m - 1, …, 1, 0`, multiply to `2!/2 · 4!/2 ⋯ (2m - 2)!/2`: the row `j = k + 1` is
`(k + 1) (2k + 1)!` (`TauCeti.prod_sq_sub_sq_eq_mul_factorial`) and the row `j = 0` is empty. -/
theorem prod_prod_sq_sub_sq_eq_prod_add_one_mul_factorial {R : Type*} [CommRing R] (m : ℕ) :
    ∏ j ∈ Finset.range m, ∏ c ∈ Finset.range j, ((j : R) ^ 2 - (c : R) ^ 2)
      = ∏ k ∈ Finset.range (m - 1), ((k + 1) * (2 * k + 1).factorial : R) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [Finset.prod_range_succ', Finset.prod_range_zero, mul_one, Nat.add_sub_cancel]
    exact Finset.prod_congr rfl fun k _ => by
      exact_mod_cast prod_sq_sub_sq_eq_mul_factorial (R := R) k

/-- **Integrality for the even Vandermonde product.**  For a sequence of integers, the product
`∏_{k < l < m} (bₖ² - bₗ²)` is divisible by `∏_{k < m - 1} (k + 1) (2k + 1)!`, that is, by
`2!/2 · 4!/2 ⋯ (2m - 2)!/2`.  In the Vandermonde determinant of the squares, the column of
`(x²)^j` may be replaced by the column of `∏_{c < j} (x² - c²)`, whose values at the integers are
multiples of its value `∏_{c < j} (j² - c²)` at `x = j`
(`TauCeti.mul_factorial_dvd_prod_sq_sub_sq`). -/
theorem prod_add_one_mul_factorial_dvd_prod_prod_sq_sub_sq (m : ℕ) (b : ℕ → ℤ) :
    (∏ k ∈ Finset.range (m - 1), ((k + 1) * (2 * k + 1).factorial : ℤ))
      ∣ ∏ k ∈ Finset.range m, ∏ l ∈ Finset.Ico (k + 1) m, (b k ^ 2 - b l ^ 2) := by
  have h := prod_dvd_prod_mul_prod_sub m (fun k => b k ^ 2) (fun _ => 1)
    (fun j => ∏ c ∈ Finset.range j, ((j : ℤ) ^ 2 - (c : ℤ) ^ 2))
    (fun j => ∏ c ∈ Finset.range j, (X - C ((c : ℤ) ^ 2)))
    (fun j _ => by rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range])
    (fun j _ => monic_prod_X_sub_C _ _)
    fun i _ j _ => by
      rw [one_mul, eval_prod]
      simp only [eval_sub, eval_X, eval_C]
      cases j with
      | zero => simp
      | succ k =>
        rw [prod_sq_sub_sq_eq_mul_factorial (R := ℤ) k]
        push_cast
        exact mul_factorial_dvd_prod_sq_sub_sq k (b i)
  simpa only [prod_prod_sq_sub_sq_eq_prod_add_one_mul_factorial, one_mul] using h

/-! ### The Vandermonde product of `x (x + 1)`, weighted by `2x + 1` -/

/-- **Integrality for the Vandermonde product of the values `x (x + 1)`.**  For a sequence of
integers, the product `∏_{k < m} (2bₖ + 1) · ∏_{k < l < m} (bₖ - bₗ) (bₖ + bₗ + 1)` is divisible by
`1! · 3! ⋯ (2m - 1)!`.  The factors are the differences `bₖ (bₖ + 1) - bₗ (bₗ + 1)`, so in the
Vandermonde determinant of the nodes `x (x + 1)`, weighted by `2x + 1`, the column of
`(x (x + 1))^j` may be replaced by the column of `∏_{c < j} (x - c) (x + c + 1)`, whose weighted
values are multiples of `(2j + 1)!`
(`TauCeti.factorial_dvd_two_mul_add_one_mul_prod_sub_mul_add_add_one`). -/
theorem prod_factorial_dvd_prod_two_mul_add_one_mul_prod_sub_mul_add_add_one (m : ℕ)
    (b : ℕ → ℤ) :
    (∏ k ∈ Finset.range m, ((2 * k + 1).factorial : ℤ))
      ∣ ∏ k ∈ Finset.range m,
          (2 * b k + 1) * ∏ l ∈ Finset.Ico (k + 1) m, (b k - b l) * (b k + b l + 1) := by
  have h := prod_dvd_prod_mul_prod_sub m (fun k => b k * (b k + 1)) (fun k => 2 * b k + 1) _
    (fun j => ∏ c ∈ Finset.range j, (X - C ((c : ℤ) * (c + 1))))
    (fun j _ => by rw [natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range])
    (fun j _ => monic_prod_X_sub_C _ _)
    fun i _ j _ => by
      have hrow : ∏ c ∈ Finset.range j, (b i * (b i + 1) - c * (c + 1))
          = ∏ c ∈ Finset.range j, (b i - c) * (b i + c + 1) :=
        Finset.prod_congr rfl fun c _ => by ring
      simpa [eval_prod, hrow] using
        factorial_dvd_two_mul_add_one_mul_prod_sub_mul_add_add_one j (b i)
  convert h using 3 with k _
  exact Finset.prod_congr rfl fun l _ => by ring

/-! ### Nonvanishing power sums -/

/-- **Nonvanishing power sums.** Let `θ` be pairwise distinct on a finite set `s` of indices of a
domain, and let `w` be nonzero somewhere on `s`. Then one of the power sums
`∑ i ∈ s, w i * θ i ^ k` with `k < #s` is nonzero, since the Vandermonde matrix of the nodes has
nonzero determinant, so it has trivial kernel. -/
theorem exists_lt_card_sum_mul_pow_ne_zero {ι R : Type*} [CommRing R] [IsDomain R]
    {s : Finset ι} {θ w : ι → R} (hθ : Set.InjOn θ s) (hw : ∃ i ∈ s, w i ≠ 0) :
    ∃ k < #s, ∑ i ∈ s, w i * θ i ^ k ≠ 0 := by
  by_contra! h
  obtain ⟨i₀, hi₀, hw₀⟩ := hw
  let e := s.equivFin
  have hv := eq_zero_of_forall_pow_sum_mul_pow_eq_zero (f := fun j ↦ θ (e.symm j))
    (v := fun j ↦ w (e.symm j))
    (fun j j' hj ↦ e.symm.injective (Subtype.ext (hθ (e.symm j).property
        (e.symm j').property hj))) fun k ↦ by
      rw [← h k k.isLt, ← s.sum_coe_sort]
      exact e.symm.sum_comp fun i : s ↦ w i * θ i ^ (k : ℕ)
  exact hw₀ (by simpa using congrFun hv (e ⟨i₀, hi₀⟩))

/-- **Power sums that vanish from some degree on.** Let `θ` be pairwise distinct on a finite set
`s` of indices of a domain. If the power sums `∑ i ∈ s, w i * θ i ^ m` vanish for all `m ≥ m₀`,
then `w i = 0` for each `i ∈ s` with `θ i ≠ 0`. -/
theorem eq_zero_of_forall_ge_sum_mul_pow_eq_zero {ι R : Type*} [CommRing R] [IsDomain R]
    {s : Finset ι} {θ w : ι → R} (hθ : Set.InjOn θ s) {m₀ : ℕ}
    (h : ∀ m ≥ m₀, ∑ i ∈ s, w i * θ i ^ m = 0) {i : ι} (hi : i ∈ s) (hθi : θ i ≠ 0) :
    w i = 0 := by
  by_contra hw
  obtain ⟨k, -, hk⟩ := exists_lt_card_sum_mul_pow_ne_zero (w := fun j ↦ w j * θ j ^ m₀) hθ
    ⟨i, hi, mul_ne_zero hw (pow_ne_zero _ hθi)⟩
  apply hk
  rw [← h (m₀ + k) (Nat.le_add_right m₀ k)]
  simp only [pow_add, mul_assoc]

/-- **Power sums that vanish from some degree on vanish in every positive degree.** Let `θ` be
any nodes on a finite set `s` of indices of a domain. If the power sums `∑ i ∈ s, w i * θ i ^ m`
vanish for all `m ≥ m₀`, then they vanish for every `m ≠ 0`. Grouping the indices by their node
reduces this to distinct nodes, where `eq_zero_of_forall_ge_sum_mul_pow_eq_zero` applies. -/
theorem sum_mul_pow_eq_zero_of_forall_ge {ι R : Type*} [CommRing R] [IsDomain R]
    {s : Finset ι} {θ w : ι → R} {m₀ : ℕ}
    (h : ∀ m ≥ m₀, ∑ i ∈ s, w i * θ i ^ m = 0) {m : ℕ} (hm : m ≠ 0) :
    ∑ i ∈ s, w i * θ i ^ m = 0 := by
  classical
  have key (n : ℕ) : ∑ i ∈ s, w i * θ i ^ n =
      ∑ x ∈ s.image θ, (∑ i ∈ s with θ i = x, w i) * x ^ n := by
    rw [← Finset.sum_fiberwise_of_maps_to fun i hi ↦ Finset.mem_image_of_mem θ hi]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  rw [key]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [hm]
  · rw [eq_zero_of_forall_ge_sum_mul_pow_eq_zero (θ := id) (Set.injOn_id _)
      (fun n hn ↦ (key n).symm.trans (h n hn)) hx hx0, zero_mul]

/-- **Vanishing power sums with vector weights.** Let `b` be any nodes on a finite set `s` of
indices, with values in a field, and let `v i` be vectors. If the power sums
`∑ i ∈ s, b i ^ j • v i` vanish for `1 ≤ j < N`, where `N` exceeds the number of distinct nonzero
nodes, then the sum of the `v i` over the indices with node `c` is zero, for every `c ≠ 0`. -/
theorem sum_filter_eq_zero_of_forall_sum_pow_smul_eq_zero {ι K E : Type*} [Field K] [DecidableEq K]
    [AddCommGroup E] [Module K E] {s : Finset ι} {b : ι → K} {v : ι → E} {N : ℕ}
    (hN : #((s.image b).erase 0) < N)
    (h : ∀ j, 1 ≤ j → j < N → ∑ i ∈ s, b i ^ j • v i = 0) {c : K} (hc : c ≠ 0) :
    ∑ i ∈ s with b i = c, v i = 0 := by
  by_cases hcb : c ∈ s.image b
  swap
  · rw [filter_eq_empty_iff.2 fun i hi hbi ↦ hcb (mem_image.2 ⟨i, hi, hbi⟩), sum_empty]
  -- The Lagrange polynomial which is `1` at `c` and `0` at `0` and at the other nodes.
  set t := insert 0 (s.image b)
  have hct : c ∈ t := mem_insert_of_mem hcb
  set p := Lagrange.basis t id c
  have hdeg : p.natDegree < N := by
    rwa [Lagrange.natDegree_basis (Set.injOn_id _) hct, ← card_erase_of_mem (mem_insert_self 0 _),
      erase_insert_eq_erase]
  have hp0 : p.eval 0 = 0 := Lagrange.eval_basis_id_of_ne hc (mem_insert_self 0 _)
  have hp (i : ι) (hi : i ∈ s) : p.eval (b i) = if b i = c then 1 else 0 :=
    Lagrange.eval_basis_id_of_mem (mem_insert_of_mem (mem_image_of_mem b hi))
  calc ∑ i ∈ s with b i = c, v i = ∑ i ∈ s, p.eval (b i) • v i := by
        rw [sum_filter]
        exact sum_congr rfl fun i hi ↦ by rw [hp i hi, ite_smul, one_smul, zero_smul]
    _ = ∑ j ∈ range N, p.coeff j • ∑ i ∈ s, b i ^ j • v i := by
        simp_rw [eval_eq_sum_range' hdeg, sum_smul, mul_smul, smul_sum]
        exact sum_comm
    _ = 0 := sum_eq_zero fun j hj ↦ by
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · rw [coeff_zero_eq_eval_zero, hp0, zero_smul]
        · rw [h j hj0 (mem_range.1 hj), smul_zero]

/-! ### Moment recovery -/

/-- **Recovering a weighted power from a window of moments.** Let `β` be pairwise distinct nodes
of a field and `c` arbitrary weights. The `d` consecutive moments `∑ i, c i * β i ^ (n + j)`,
`j < d`, form the row vector `(c i * β i ^ n)ᵢ` multiplied by the Vandermonde matrix of `β`, so
pairing them with the column `k` of its inverse gives back the weighted power `c k * β k ^ n`.
Zero nodes are allowed, and `n = 0` recovers the weight `c k` from the moments of order `< d`. -/
theorem mul_pow_eq_sum_inv_vandermonde_mul_sum_mul_pow_add {K : Type*} [Field K] {d : ℕ}
    {β : Fin d → K} (hβ : Function.Injective β) (c : Fin d → K) (n : ℕ) (k : Fin d) :
    c k * β k ^ n = ∑ j, (vandermonde β)⁻¹ j k * ∑ i, c i * β i ^ (n + j) := by
  have hdet : IsUnit (vandermonde β).det := (det_vandermonde_ne_zero_iff.2 hβ).isUnit
  have h := congrFun (vecMul_vecMul (fun i ↦ c i * β i ^ n) (vandermonde β) (vandermonde β)⁻¹) k
  rw [mul_nonsing_inv _ hdet, vecMul_one] at h
  rw [← h]
  simp only [vecMul, dotProduct, vandermonde_apply, pow_add, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

end TauCeti

namespace Finset

/-- **Power sums over a finite set of scalars determine the weights of the nonzero scalars.** If
two weightings `f` and `g` of a finite set `s` of elements of a domain `M` have the same weighted
power sums `∑ μ ∈ s, μ ^ k * f μ` in every positive degree `k`, then they agree at every nonzero
`μ ∈ s`. Distinct scalars have linearly independent sequences of powers
(`TauCeti.exists_lt_card_sum_mul_pow_ne_zero`). The weight of `0` is invisible in positive
degrees. -/
theorem apply_eq_of_forall_sum_pow_succ_mul_eq {M : Type*} [CommRing M] [IsDomain M]
    (s : Finset M) {f g : M → M}
    (h : ∀ l : ℕ, ∑ μ ∈ s, μ ^ (l + 1) * f μ = ∑ μ ∈ s, μ ^ (l + 1) * g μ) {μ : M}
    (hμ : μ ∈ s) (hμ₀ : μ ≠ 0) : f μ = g μ := by
  by_contra hne
  obtain ⟨l, -, hl⟩ := TauCeti.exists_lt_card_sum_mul_pow_ne_zero
    (θ := id) (w := fun ν ↦ ν * (f ν - g ν)) (fun _ _ _ _ h ↦ h)
    ⟨μ, hμ, mul_ne_zero hμ₀ (sub_ne_zero.mpr hne)⟩
  apply hl
  have hn := sub_eq_zero.mpr (h l)
  rw [← Finset.sum_sub_distrib] at hn
  rw [← hn]
  exact Finset.sum_congr rfl fun ν _ ↦ by dsimp; ring

/-- A finite set `T` in a domain containing a nonzero element has a nonvanishing power sum
`∑_{u ∈ T} u ^ k` with `1 ≤ k ≤ |T|`.

Adapted from B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>),
file `POLY/Composition/BurnsidePrime.lean`. -/
theorem exists_sum_pow_ne_zero {R : Type*} [CommRing R] [IsDomain R] {T : Finset R}
    {u : R} (hu : u ∈ T) (hu0 : u ≠ 0) :
    ∃ k, 1 ≤ k ∧ k ≤ #T ∧ ∑ u ∈ T, u ^ k ≠ 0 := by
  obtain ⟨k, hk, h⟩ := TauCeti.exists_lt_card_sum_mul_pow_ne_zero
    (s := T) (θ := id) (w := id) Function.injective_id.injOn ⟨u, hu, hu0⟩
  exact ⟨k + 1, Nat.succ_pos _, hk, by simpa [pow_succ'] using h⟩

end Finset

namespace Matrix

open Polynomial _root_.Module

/-- The Vandermonde determinant on concatenated nodes factors into the two within-block
Vandermonde determinants and all differences from the first block to the second. -/
theorem det_vandermonde_append {R : Type*} [CommRing R] {n m : ℕ}
    (u : Fin n → R) (v : Fin m → R) :
    (vandermonde (Fin.append u v)).det =
      (vandermonde u).det * (vandermonde v).det * ∏ i, ∏ j, (v j - u i) := by
  simp only [det_vandermonde]
  exact TauCeti.prod_prod_Ioi_append (fun a b ↦ b - a) u v

/-- If the node `vⱼ` differs from all the other nodes, its nodal weight `wⱼ = ∏_{i ≠ j} (vⱼ - vᵢ)⁻¹`
satisfies `wⱼ Δ(v) = (-1)^(n + j) Δ(v^(j))`, where `v^(j)` lists the nodes other than `vⱼ` in order.
If all the nodes are distinct, then `Δ(v) ≠ 0` and `wⱼ` is up to sign the quotient
`Δ(v^(j)) / Δ(v)`. -/
theorem nodalWeight_mul_det_vandermonde {F : Type*} [Field F] {n : ℕ} {v : Fin (n + 1) → F}
    {j : Fin (n + 1)} (hv : ∀ i ≠ j, v i ≠ v j) :
    Lagrange.nodalWeight Finset.univ v j * (vandermonde v).det =
      (-1) ^ (n + j : ℕ) * (vandermonde (v ∘ j.succAbove)).det := by
  have hw : Lagrange.nodalWeight Finset.univ v j * ∏ i, (v (j.succAbove i) - v j) = (-1) ^ n := by
    have h₀ : ∏ i, (v j - v (j.succAbove i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ ↦ sub_ne_zero.2 (hv _ (j.succAbove_ne i)).symm
    have hneg : ∏ i, (v (j.succAbove i) - v j) = (-1) ^ n * ∏ i, (v j - v (j.succAbove i)) := by
      simpa only [neg_sub, Finset.card_univ, Fintype.card_fin] using
        Finset.prod_neg (s := Finset.univ) fun i : Fin n ↦ v j - v (j.succAbove i)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ j),
      Lagrange.eval_derivative_nodal_univ_eq_prod_succAbove, hneg, mul_left_comm,
      inv_mul_cancel₀ h₀, mul_one]
  have hj := TauCeti.neg_one_pow_mul_neg_one_pow (α := F) j
  rw [pow_add, ← hw]
  linear_combination Lagrange.nodalWeight Finset.univ v j * (-1) ^ (j : ℕ) *
    neg_one_pow_mul_det_vandermonde v j -
      Lagrange.nodalWeight Finset.univ v j * (vandermonde v).det * hj

variable {R K α : Type*} [CommRing R] [Field K] {n : ℕ}

/-- A matrix over a domain vanishes if all its mixed power moments vanish for distinct
row nodes and distinct column nodes, up to the respective Vandermonde degrees. -/
theorem eq_zero_of_forall_sum_mul_pow_mul_pow_eq_zero [IsDomain R] {m : ℕ}
    (M : Matrix (Fin m) (Fin n) R) {x : Fin m → R} {y : Fin n → R}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hmom : ∀ (k : Fin m) (l : Fin n),
      ∑ i, (∑ j, M i j * y j ^ (l : ℕ)) * x i ^ (k : ℕ) = 0) :
    M = 0 := by
  ext i j
  have hrow (l : Fin n) : (fun i ↦ ∑ j, M i j * y j ^ (l : ℕ)) = 0 :=
    eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx (hmom · l)
  have := eq_zero_of_forall_pow_sum_mul_pow_eq_zero hy (v := M i) fun l ↦ congr_fun (hrow l) i
  exact congr_fun this j

/-- The product of the rectangular Vandermonde matrix with a vector `ξ` is the vector of values of
the polynomial `∑ j, ξ j X ^ j` at the points. -/
@[simp]
theorem rectVandermonde_one_mulVec (v : α → R) (n : ℕ) (ξ : Fin n → R) (a : α) :
    (rectVandermonde v 1 n *ᵥ ξ) a = ∑ j, ξ j * v a ^ (j : ℕ) := by
  simp [mulVec, dotProduct, rectVandermonde_apply, mul_comm]

/-- The value of a polynomial of degree less than `n` at a point is the product of the row of the
rectangular Vandermonde matrix at that point with its coefficients. -/
theorem rectVandermonde_one_mulVec_degreeLTEquiv (v : α → R) (n : ℕ)
    (p : degreeLT R n) (a : α) :
    (rectVandermonde v 1 n *ᵥ degreeLTEquiv R n p) a = (p : R[X]).eval (v a) := by
  rw [rectVandermonde_one_mulVec, eval_eq_sum_degreeLTEquiv p.property]

/-- If there are at least `n` distinct points, the rectangular Vandermonde matrix with `n` columns
has trivial kernel: a polynomial of degree less than `n` vanishing at `n` points is zero. -/
theorem rectVandermonde_one_mulVec_eq_zero_iff [IsDomain R] {v : α → R}
    (hv : Function.Injective v) (hn : (n : ℕ∞) ≤ ENat.card α) {ξ : Fin n → R} :
    rectVandermonde v 1 n *ᵥ ξ = 0 ↔ ξ = 0 := by
  classical
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  -- choose `n` of the points
  obtain ⟨t, -, ht⟩ := Set.exists_subset_encard_eq (k := (n : ℕ∞))
    (s := (Set.univ : Set α)) (by rwa [Set.encard_univ])
  have htf : t.Finite := Set.finite_of_encard_eq_coe ht
  obtain ⟨p, rfl⟩ := (degreeLTEquiv R n).surjective ξ
  have hp : (p : R[X]) = 0 := by
    refine eq_zero_of_degree_lt_of_eval_finset_eq_zero (htf.toFinset.image v) ?_ ?_
    · have hcard : htf.toFinset.card = n := by
        rw [← Nat.cast_inj (R := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard,
          Set.Finite.coe_toFinset, ht]
      rw [Finset.card_image_of_injective _ hv, hcard]
      exact mem_degreeLT.mp p.property
    · simp only [Finset.mem_image, Set.Finite.mem_toFinset, forall_exists_index, and_imp]
      rintro _ a - rfl
      rw [← rectVandermonde_one_mulVec_degreeLTEquiv, h, Pi.zero_apply]
  rw [show p = 0 from Subtype.ext hp, map_zero]

/-- **The rank of a rectangular Vandermonde matrix.** For distinct points `v : α → K`, the matrix
with rows `1, v a, …, v a ^ (n - 1)` has rank `min n |α|`. -/
theorem rank_rectVandermonde_one {v : α → K} (hv : Function.Injective v) (n : ℕ) :
    ((rectVandermonde v 1 n).rank : ℕ∞) = min (n : ℕ∞) (ENat.card α) := by
  classical
  rw [← finrank_range_mulVecLin]
  rcases le_or_gt (n : ℕ∞) (ENat.card α) with hn | hn
  · -- at least `n` points: the evaluation map is injective
    have hinj : Function.Injective (rectVandermonde v 1 n).mulVecLin := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun ξ hξ => (rectVandermonde_one_mulVec_eq_zero_iff hv hn).mp hξ
    rw [LinearMap.finrank_range_of_inj hinj, finrank_fin_fun, min_eq_left hn]
  · -- fewer than `n` points: the evaluation map is onto, by Lagrange interpolation
    have : Finite α := ENat.card_lt_top.mp (hn.trans (ENat.natCast_lt_top n))
    have := Fintype.ofFinite α
    have hcard : Fintype.card α < n := by
      rwa [ENat.card_eq_coe_fintype_card, Nat.cast_lt] at hn
    have hsurj : (rectVandermonde v 1 n).mulVecLin.range = ⊤ := by
      refine LinearMap.range_eq_top.mpr fun f => ?_
      let q := Lagrange.interpolate Finset.univ v f
      have hq : q ∈ degreeLT K n := mem_degreeLT.mpr <|
        (Lagrange.degree_interpolate_lt _ hv.injOn).trans_le (by exact_mod_cast hcard.le)
      refine ⟨degreeLTEquiv K n ⟨q, hq⟩, funext fun a => ?_⟩
      rw [mulVecLin_apply, rectVandermonde_one_mulVec_degreeLTEquiv,
        Lagrange.eval_interpolate_at_node _ hv.injOn (Finset.mem_univ a)]
    rw [hsurj, finrank_top, finrank_fintype_fun_eq_card, ENat.card_eq_coe_fintype_card,
      min_eq_right (Nat.cast_le.mpr hcard.le)]

/-- A rectangular Vandermonde matrix on distinct points has full row rank when there are at
least as many columns as points. -/
theorem rank_rectVandermonde_one_of_card_le [Fintype α] {v : α → K}
    (hv : Function.Injective v) (hn : Fintype.card α ≤ n) :
    (rectVandermonde v 1 n).rank = Fintype.card α := by
  have h := rank_rectVandermonde_one hv n
  rwa [ENat.card_eq_coe_fintype_card, min_eq_right (Nat.cast_le.mpr hn), Nat.cast_inj] at h

/-- Over a field, the Vandermonde matrix of the first `n` iterates `x, f x, …, f^[n - 1] x` is
invertible when `n` is at most the minimal period of `x` under `f`: these iterates are distinct. -/
theorem isUnit_vandermonde_iterate {f : K → K} {x : K} (hn : n ≤ Function.minimalPeriod f x) :
    IsUnit (vandermonde fun i : Fin n => f^[i] x) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_vandermonde_ne_zero_iff]
  exact fun i j hij => Fin.ext <| Function.iterate_injOn_Iio_minimalPeriod
    (Set.mem_Iio.2 (i.isLt.trans_le hn)) (Set.mem_Iio.2 (j.isLt.trans_le hn)) hij

/-- If `f` is a monoid homomorphism, that is, it preserves multiplication and `1`, and
`f^[n] x = x`, then `f` maps row `m` of the Vandermonde matrix of `x, f x, …, f^[n - 1] x` to row
`m + 1`, where `m` is taken modulo `n`. -/
theorem vandermonde_iterate_finRotate {F : Type*} [FunLike F R R] [MonoidHomClass F R R] (f : F)
    {x : R} (hx : Function.IsPeriodicPt f n x) (m j : Fin n) :
    vandermonde (fun i : Fin n => f^[i] x) (finRotate n m) j =
      f (vandermonde (fun i : Fin n => f^[i] x) m j) := by
  rw [vandermonde_apply, vandermonde_apply, map_pow, hx.iterate_finRotate]

end Matrix

/-- For any family of polynomials `p : Fin n → R[X]` over a commutative ring `R` satisfying
`(p i).natDegree ≤ i`, the determinant of the evaluation matrix `((p j).eval (v i))` equals
`det (vandermonde v)` times the product of the degree-`i` coefficients `(p i).coeff i`. -/
theorem _root_.Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde_mul_prod_coeff {R : Type*}
    [CommRing R] {n : ℕ} (v : Fin n → R) (p : Fin n → Polynomial R)
    (hdeg : ∀ i, (p i).natDegree ≤ i) :
    (Matrix.of fun i j : Fin n ↦ (p j).eval (v i)).det =
      (Matrix.vandermonde v).det * ∏ i : Fin n, (p i).coeff i := by
  rw [Matrix.eval_matrixOfPolynomials_eq_vandermonde_mul_matrixOfPolynomials v p hdeg,
    Matrix.det_mul, Matrix.det_of_isUpperTriangular
      (Matrix.matrixOfPolynomials_isUpperTriangular p hdeg)]
  simp only [Matrix.of_apply]

/-- **The weighted evaluation determinant**: for polynomials `p : Fin n → R[X]` over a commutative
ring with `(p i).natDegree ≤ i` and any weight `g : R → R`, the determinant of
`[(p i).eval (v j) * g (v j)]` is `∏ i, (p i).coeff i * ∏ j, g (v j) * det (vandermonde v)`. -/
theorem _root_.Matrix.det_eval_mul_eq_prod_coeff_mul_prod_mul_det_vandermonde {R : Type*}
    [CommRing R] {n : ℕ} (p : Fin n → Polynomial R) (hp : ∀ i, (p i).natDegree ≤ i) (g : R → R)
    (v : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ (p i).eval (v j) * g (v j)).det =
      (∏ i, (p i).coeff i) * (∏ j, g (v j)) * (Matrix.vandermonde v).det := by
  have h := Matrix.det_mul_row (fun j ↦ g (v j))
    (Matrix.of fun i j : Fin n ↦ (p j).eval (v i)).transpose
  simp only [Matrix.transpose_apply, Matrix.of_apply] at h
  simp_rw [mul_comm _ (g _)]
  rw [h, Matrix.det_transpose,
    Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde_mul_prod_coeff v p hp]
  ring

namespace TauCeti

/-- If a finset `s : Finset ι` of cardinality strictly greater than `t.card` indexes polynomials in
a family `Q : ι → Polynomial R` over a commutative ring `R` each having `support ⊆ t`, then the
evaluation matrix `(Q j).eval (α i)` has zero determinant. -/
theorem det_eval_eq_zero_of_card_lt_of_forall_support_subset {R ι : Type*} [CommRing R]
    [Fintype ι] [DecidableEq ι] (α : ι → R) (Q : ι → Polynomial R) {s : Finset ι}
    {t : Finset ℕ} (hs : t.card < s.card) (hsupp : ∀ j ∈ s, (Q j).support ⊆ t) :
    (Matrix.of fun i j ↦ (Q j).eval (α i)).det = 0 := by
  rw [← Matrix.det_transpose, Matrix.transpose_of, ← Matrix.detRowAlternating_apply]
  let e : t ≃ Fin t.card := t.equivFin
  refine (Matrix.detRowAlternating (R := R) (n := ι)).map_eq_zero_of_mem_span
    (fun d : Fin t.card ↦ fun i ↦ α i ^ (e.symm d : ℕ)) hs fun j hj ↦ ?_
  have hrow : Function.swap (fun i j ↦ (Q j).eval (α i)) j =
      ∑ d : Fin t.card, (Q j).coeff (e.symm d : ℕ) • (fun i ↦ α i ^ (e.symm d : ℕ)) := by
    ext i
    simp only [Function.swap, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Polynomial.eval_eq_sum,
      Polynomial.sum_eq_of_subset (fun e a ↦ a * α i ^ e) (fun _ ↦ zero_mul _) (hsupp j hj),
      ← Finset.sum_coe_sort t, ← Equiv.sum_comp e.symm]
  rw [hrow]
  exact Submodule.sum_mem _ fun d _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)

/-- **The factor `(∏ r) ^ c` of a generalized Vandermonde determinant**, with integer exponents:
`det (r i ^ (c + k j)) = (∏ r) ^ c * det (r i ^ k j)` for nonzero `r i`. -/
theorem det_of_zpow_add {K n : Type*} [Field K] [Fintype n] [DecidableEq n] {r : n → K}
    (hr : ∀ i, r i ≠ 0) (c : ℤ) (k : n → ℤ) :
    (Matrix.of fun i j ↦ r i ^ (c + k j)).det =
      (∏ i, r i) ^ c * (Matrix.of fun i j ↦ r i ^ k j).det := by
  have h : (Matrix.of fun i j ↦ r i ^ (c + k j)) =
      Matrix.of fun i j ↦ r i ^ c * Matrix.of (fun i j ↦ r i ^ k j) i j := by
    ext i j
    simp [zpow_add₀ (hr i)]
  rw [h, Matrix.det_mul_column, Finset.prod_zpow]

/-- If `γ : Fin n → ℤ` is injective modulo a prime `p`, then `p` does not divide the integer
Vandermonde determinant of `γ`. -/
theorem _root_.Nat.Prime.not_natCast_dvd_det_vandermonde_of_injective {p n : ℕ} (hp : p.Prime)
    {γ : Fin n → ℤ} (hγ : Function.Injective fun i ↦ (γ i : ZMod p)) :
    ¬ (p : ℤ) ∣ (Matrix.vandermonde γ).det := by
  have : Fact p.Prime := ⟨hp⟩
  intro hdvd
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.det_vandermonde, Int.cast_prod,
    Int.cast_sub] at hdvd
  rw [← Matrix.det_vandermonde] at hdvd
  exact Matrix.det_vandermonde_ne_zero_iff.2 hγ hdvd

end TauCeti
