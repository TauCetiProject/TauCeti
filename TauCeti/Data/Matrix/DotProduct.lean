/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Algebra.BigOperators.Finset.OffDiagonal
import TauCeti.Algebra.BigOperators.Finset.WeightedVariance
import TauCeti.Algebra.BigOperators.Ring.Finset
import TauCeti.LinearAlgebra.Pi.Swap

/-!
# Dot product lemmas

A nonnegative vector paired with strictly positive weights has dot product zero precisely when
the vector is zero, and strictly positive dot product when the vector is nonzero. So against
strictly positive weights a vector that dominates another coordinatewise and has no larger pairing
equals it.

Over a characteristic-zero ring without zero divisors, permutations of any nonconstant weight
vector separate distinct vectors of equal total. Applied to logarithmic weights, this gives
strict convexity of the Muirhead sum at fixed total exponent.

Over an infinite integral domain, finitely many nonzero vectors are simultaneously paired
nontrivially with a single vector: no finite union of the hyperplanes `v ⬝ᵥ w = 0` covers the whole
space. The vector can be taken of the form `w i = M ^ e i` for a numbering `e` of the coordinates,
because `w ⬝ᵥ v` is then the value at `M` of a nonzero polynomial with coefficients `v`.

A ring homomorphism carries the bilinear form `v ⬝ᵥ A *ᵥ w` of a (possibly rectangular) matrix
to the form of the image matrix at the image vectors. Over a commutative semiring the same form is
the trace of the rank-one matrix `vecMulVec w v` times `A`, so for vectors `vᵢ` in isotropic
position, `∑ᵢ vᵢ vᵢᵀ = I`, the forms `vᵢ ⬝ᵥ X *ᵥ vᵢ` of a square matrix `X` sum to its trace.

The dot product of a vector with the characteristic vector of a finset is its sum over the finset,
and the dot product of the multiplicity vector of a multiset with a vector is its sum over the
multiset.

Relabelling the row and column indices of a rectangular matrix `M` along equivalences `e₁`, `e₂`
preserves the pairing `(u, v) ↦ u ⬝ᵥ M *ᵥ v`, the bilinear pairing of `Pᵀ * N * Q` at `(x, y)`
pulls back to `N` at `(P *ᵥ x, Q *ᵥ y)`; so the pairing of `G * J` is invariant under
`(A, B)` when `J * B = C * J`, `G * C = Pᵀ * G` and `P * A = 1`. Pairing a finite sum
`∑ j ∈ s, A j *ᵥ w j` with `u`
adjoins to `∑ j ∈ s, w j ⬝ᵥ (A j)ᵀ *ᵥ u`. Over a non-unital ring, the bilinear form of a matrix
with its diagonal removed is its sum over ordered off-diagonal pairs.

A skew-symmetric matrix `x` is skew-adjoint for the dot product, `a ⬝ᵥ x b = -(x a ⬝ᵥ b)`, and
over a domain in which `2 ≠ 0` it satisfies `v ⬝ᵥ x v = 0`, so its
eigenvectors for nonzero eigenvalues are isotropic for the dot product.

Over a linearly ordered semiring satisfying `ExistsAddOfLE`, `v ⬝ᵥ v` is nonnegative; when the
semiring is also commutative, the dot product satisfies the Cauchy–Schwarz inequality and the
Frobenius matrix bound `(B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) ≤ (∑ p, B p ⬝ᵥ B p) * (ξ ⬝ᵥ ξ)`, which over a
linearly ordered commutative ring yields the entrywise bound
`(B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) ≤ #m * #n * M ^ 2 * (ξ ⬝ᵥ ξ)`.

Over a linearly ordered commutative ring, let `R` be rectangular with `n` columns. If `0 ≤ γ`
and `|E i j| ≤ γ (|R|ᵀ |R|) i j` for distinct `i, j` in the support of `v`, then
`Matrix.dotProduct_mulVec_le_of_offDiag_gram` gives
`v ⬝ᵥ (E *ᵥ v) ≤ ∑ i, (E i i + (n - 1) γ (Rᵀ R) i i) v i ^ 2`.
The diagonal entries of `E` enter with their original signs.

At weights of total weight `1`, the bilinear form of an affine change `c • A + d` of a matrix is
the same affine change of the bilinear form of `A`.

## Main results

* `Matrix.sum_sum_add_scalar_identity_mul_mul_eq`: over a semiring, adding `a • 1` to a matrix
  adds `a * ∑ i, w i ^ 2` to its quadratic expression.
* `Matrix.dotProduct_eq_mul_of_forall_ne`: if one of `x`, `y` vanishes at every index other than
  `j`, then `x ⬝ᵥ y = x j * y j`.
* `Matrix.dotProduct_mul_dotProduct_eq_of_forall_ne`: if two rows and two columns overlap only at
  `j`, then their four products have determinant zero.
* `RingHom.map_dotProduct_mulVec`: a ring homomorphism commutes with the bilinear form
  `v ⬝ᵥ A *ᵥ w`.
* `Matrix.comp_equiv_symm_dotProduct_reindex_mulVec`: relabelling the row and column indices
  preserves the matrix pairing.
* `Matrix.dotProduct_transpose_mul_mul_mulVec`: the bilinear pairing of `Pᵀ * N * Q` at `(x, y)`
  is that of `N` at `(P *ᵥ x, Q *ᵥ y)`.
* `Matrix.dotProduct_mulVec_mul_mulVec_mulVec_eq_of_mul_eq`: if `J * B = C * J`,
  `G * C = Pᵀ * G` and `P * A = 1`, the pairing of `G * J` is invariant under `(A, B)`.
* `Matrix.sum_mulVec_dotProduct`: `(∑ j ∈ s, A j *ᵥ w j) ⬝ᵥ u = ∑ j ∈ s, w j ⬝ᵥ (A j)ᵀ *ᵥ u`.
* `Matrix.dotProduct_mulVec_sub_diagonal_eq_sum_offDiag`: the zero-diagonal part of a matrix
  bilinear form over a non-unital ring is its sum over ordered off-diagonal pairs.
* `Matrix.lt_apply_self_of_lt_dotProduct_mulVec`: a strict lower bound for the quadratic
  form relative to the self dot product bounds each diagonal entry from below.
* `Matrix.dotProduct_self_nonneg`: over a linearly ordered semiring satisfying `ExistsAddOfLE`,
  `v ⬝ᵥ v` is nonnegative.
* `Matrix.dotProduct_self_eq_sum_sq`: `v ⬝ᵥ v = ∑ i, v i ^ 2`, and
  `Matrix.dotProduct_self_pos_iff`: over a linearly ordered ring, `0 < v ⬝ᵥ v ↔ v ≠ 0`.
* `Matrix.dotProduct_sq_le_dotProduct_self_mul_dotProduct_self`: Cauchy–Schwarz for `⬝ᵥ` over a
  linearly ordered commutative semiring satisfying `ExistsAddOfLE`.
* `Matrix.dotProduct_self_mulVec_le`, `Matrix.dotProduct_self_mulVec_le_of_abs_le`: Frobenius
  (over a linearly ordered commutative semiring satisfying `ExistsAddOfLE`) and entrywise (over a
  linearly ordered commutative ring) bounds on `(B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ)`.
* `Matrix.dotProduct_mulVec_eq_trace_vecMulVec_mul`: the bilinear form `w ⬝ᵥ M *ᵥ v` is the
  trace of `vecMulVec v w * M`.
* `Matrix.sum_dotProduct_mulVec_eq_trace`: for `∑ i, vecMulVec (v i) (v i) = 1`, the forms
  `v i ⬝ᵥ X *ᵥ v i` sum to the trace of `X`.
* `Matrix.add_dotProduct_mulVec_add`: the quadratic form of a square matrix at `w + d`, expanded
  in `d`.
* `Matrix.abs_dotProduct_mulVec_le_of_abs_le`: bounds a bilinear form using entrywise
  domination of its matrix and the entrywise absolute values of its arguments.
* `Matrix.abs_dotProduct_mulVec_le_of_abs_le_mul_map_abs`: over a linearly ordered field, a matrix
  `M` bounded entrywise by `γ |Rᵀ| |R|`, where the columns of `R` satisfy `∑ₚ rₚⱼ² ≤ dⱼ`, has
  quadratic form `|wᵀ M w| ≤ γ n ∑ᵢ dᵢ wᵢ²`, by the Cauchy–Schwarz inequality in each row of `R`.
* `Matrix.indicator_dotProduct`: either factor may be restricted to a set `s` of indices.
* `Matrix.dotProduct_indicator_one`: the dot product with the characteristic vector of a finset
  `s` is the sum over `s`.
* `Matrix.intCast_dotProduct`: the dot product of the casts of integer vectors is the cast of their
  integer dot product.
* `Matrix.intCast_dotProduct_mulVec`: the form of the cast of an integer matrix, at the casts of
  integer vectors, is the cast of the integer value of the form.
* `Matrix.indicator_one_dotProduct_one`, `Matrix.indicator_one_dotProduct_self`: the
  characteristic vector of a finset `s` pairs with the all-ones vector, and with itself, to `#s`.
* `Matrix.indicator_one_dotProduct_indicator_one`: the dot product of two characteristic vectors
  is the cardinality of the intersection of their finsets.
* `Matrix.single_sub_single_dotProduct`: the dot product of `e_a - e_b` and `e_c - e_d` is
  `[a = c] - [a = d] - [b = c] + [b = d]`.
* `Matrix.mul_dotProduct_mul`: the dot product of two product vectors on `m × n` factors as the
  product of the dot products on `m` and `n`.
* `Matrix.vecMul_eq_neg_mulVec_of_transpose_eq_neg`,
  `Matrix.dotProduct_mulVec_of_transpose_eq_neg`: a skew-symmetric matrix `x` satisfies
  `w ᵥ* x = -(x *ᵥ w)`, so it is skew-adjoint for the dot product.
* `Matrix.dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg`: a skew-symmetric matrix `x`
  satisfies `v ⬝ᵥ x v = 0` when `2 ≠ 0` in the domain of coefficients.
* `Matrix.dotProduct_self_eq_zero_of_transpose_eq_neg_of_mulVec_eq_smul`: an eigenvector of a
  skew-symmetric matrix for a nonzero eigenvalue is isotropic.
* `Matrix.dotProduct_snoc`: a dot product with `Fin.snoc v a` splits off the last entry.
* `Matrix.comp_dotProduct_comp_snoc`: the same after applying maps to both vectors.
* `TauCeti.dotProduct_pos`: the dot product of a strictly positive vector with a nonzero
  nonnegative vector is strictly positive.
* `TauCeti.dotProduct_eq_zero_iff_of_pos`: a nonnegative vector is zero if and only if its pairing
  with strictly positive weights vanishes.
* `TauCeti.eq_of_le_of_dotProduct_le`: against strictly positive weights, a vector `x ≥ y` whose
  pairing is at most that of `y` is `y`.
* `TauCeti.exists_dotProduct_comp_perm_ne`: over a characteristic-zero ring without zero divisors,
  some permutation of nonconstant weights gives different dot products with two distinct vectors
  of equal total.
* `TauCeti.dotProduct_const`: the pairing with a constant vector `t` is the sum of the entries
  times `t`.
* `TauCeti.inf'_mul_sum_le_dotProduct`: a nonnegative vector pairs with `v` to at least the least
  entry of `v` times the sum of its entries.
* `TauCeti.sum_mul_sub_eq_dotProduct_sub`, `TauCeti.sum_mul_sub_eq_sub_dotProduct`: for weights `p`
  of total weight `1`, the `p`-average of the differences `v i - c` is `p ⬝ᵥ v - c`, and that of
  the differences `c - v i` is `c - p ⬝ᵥ v`.
* `TauCeti.smul_add_const_mulVec`, `TauCeti.vecMul_smul_add_const`: an affine change `c • A + d` of
  a matrix acts on a vector of total weight `1` as the same affine change of the product with `A`.
* `TauCeti.dotProduct_smul_add_const_mulVec`: for weights `p`, `q` of total weight `1`, the
  pairing `p ⬝ᵥ (c • A + d) *ᵥ q` of an affine change of `A` is `c * (p ⬝ᵥ A *ᵥ q) + d`.
* `TauCeti.sum_mul_dotProduct_sub_eq`, `TauCeti.sum_mul_dotProduct_sub_sum_smul_le`: for weights
  `p` of total weight `1`, the second moment `∑_j p_j ‖y_j - a‖²` of points about `a` is the
  variance about the mean `∑_j p_j y_j` plus the squared distance of the mean from `a`, hence at
  least the variance.
* `TauCeti.dotProduct_ite_eq_zero_of_single_weight`: if a coefficient vector of a single weight
  pairs to zero with `y`, so does its pairing with the part of `y` of every weight.
* `Finset.exists_forall_dotProduct_ne_zero`: over an infinite domain, some vector has nonzero dot
  product with each of finitely many nonzero vectors.
* `Multiset.natCast_count_dotProduct`: the multiplicity vector `a ↦ count a s` of a multiset `s`
  pairs with `v` to the sum of `v` over `s`.
* `Multiset.natCast_count_div_dotProduct`: over a division semiring, the vector `a ↦ count a s / k`
  pairs with `v` to the sum of `v` over `s`, divided by `k`.
-/

public section

open scoped Finset Matrix

namespace RingHom

variable {m n R S : Type*} [Fintype m] [Fintype n] [NonAssocSemiring R] [NonAssocSemiring S]

/-- A ring homomorphism `f` carries the bilinear form `v ⬝ᵥ A *ᵥ w` of a matrix `A` to the form of
`A.map f` at `f ∘ v` and `f ∘ w`. -/
theorem map_dotProduct_mulVec (f : R →+* S) (A : Matrix m n R) (v : m → R) (w : n → R) :
    f (v ⬝ᵥ A *ᵥ w) = (f ∘ v) ⬝ᵥ A.map f *ᵥ (f ∘ w) := by
  simp only [f.map_dotProduct, Function.comp_def, f.map_mulVec]

end RingHom

namespace Matrix

/-- For any unbiased weights, adding the target trend back to the prediction from centred
data recovers the prediction from the original data. -/
theorem dotProduct_eq_of_transpose_mulVec_eq {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommRing R] (F : Matrix ι κ R)
    {w : ι → R} {f₀ : κ → R} (hw : Fᵀ *ᵥ w = f₀) (μ : κ → R) (z : ι → R) :
    w ⬝ᵥ z = f₀ ⬝ᵥ μ + w ⬝ᵥ (z - F *ᵥ μ) := by
  rw [dotProduct_sub, ← dotProduct_transpose_mulVec, hw, dotProduct_comm μ, add_sub_cancel]

/-- Adding a scalar multiple of the identity adds that scalar times the sum of squares
to the matrix's quadratic expression. -/
theorem sum_sum_add_scalar_identity_mul_mul_eq {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] (M : Matrix ι ι R) (w : ι → R) (a : R) :
    (∑ i, ∑ j, (M i j + a * (if i = j then 1 else 0)) * w i * w j) =
      (∑ i, ∑ j, M i j * w i * w j) + a * (∑ i, w i ^ 2) := by
  simp only [add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, mul_assoc, pow_two]


/-- A constant matrix sends a vector to the constant vector with value the matrix entry
times the sum of the vector's entries. -/
theorem of_const_mulVec {m n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R]
    (c : R) (u : n → R) :
    (Matrix.of fun _ _ ↦ c : Matrix m n R) *ᵥ u = fun _ ↦ c * ∑ i, u i := by
  ext
  simp [mulVec, dotProduct, Finset.mul_sum]

variable {m n : Type*} [Fintype m] [Fintype n]

/-- If at every index other than `j` one of the vectors `x` and `y` vanishes, then only the term at
`j` contributes to their dot product. -/
theorem dotProduct_eq_mul_of_forall_ne {R : Type*} [NonUnitalNonAssocSemiring R] {x y : m → R}
    (j : m) (h : ∀ i ≠ j, x i = 0 ∨ y i = 0) : x ⬝ᵥ y = x j * y j :=
  Fintype.sum_eq_single j fun i hi ↦ mul_eq_zero_of_ne_zero_imp_eq_zero fun hx ↦
    (h i hi).resolve_left hx

/-- If at every index other than `j` both rows `r`, `r'` or both columns `w`, `w'` vanish, then the
`2 × 2` matrix of the products of a row and a column has determinant zero. The statement is free of
subtraction. -/
theorem dotProduct_mul_dotProduct_eq_of_forall_ne {R : Type*} [NonUnitalCommSemiring R]
    {r r' w w' : m → R} (j : m) (h : ∀ i ≠ j, r i = 0 ∧ r' i = 0 ∨ w i = 0 ∧ w' i = 0) :
    (r ⬝ᵥ w) * (r' ⬝ᵥ w') = (r ⬝ᵥ w') * (r' ⬝ᵥ w) := by
  rw [dotProduct_eq_mul_of_forall_ne j fun i hi ↦ (h i hi).imp And.left And.left,
    dotProduct_eq_mul_of_forall_ne j fun i hi ↦ (h i hi).imp And.right And.right,
    dotProduct_eq_mul_of_forall_ne j fun i hi ↦ (h i hi).imp And.left And.right,
    dotProduct_eq_mul_of_forall_ne j fun i hi ↦ (h i hi).imp And.right And.left]
  ac_rfl

/-- The dot product of the casts of integer vectors is the cast of their integer dot product. -/
theorem intCast_dotProduct {R : Type*} [NonAssocRing R] (v w : m → ℤ) :
    (fun i ↦ (v i : R)) ⬝ᵥ (fun i ↦ (w i : R)) = ((v ⬝ᵥ w : ℤ) : R) :=
  ((Int.castRingHom R).map_dotProduct v w).symm

/-- The form of the cast of an integer matrix, at the casts of integer vectors, is the cast of the
integer value of the form. -/
theorem intCast_dotProduct_mulVec {R : Type*} [NonAssocRing R] (A : Matrix m n ℤ) (v : m → ℤ)
    (w : n → ℤ) :
    (fun i ↦ (v i : R)) ⬝ᵥ A.map (Int.cast : ℤ → R) *ᵥ (fun i ↦ (w i : R)) =
      ((v ⬝ᵥ A *ᵥ w : ℤ) : R) :=
  ((Int.castRingHom R).map_dotProduct_mulVec A v w).symm

/-- The bilinear form `w ⬝ᵥ M *ᵥ v` of a (possibly rectangular) matrix is the trace of the
rank-one matrix `vecMulVec v w` times `M`. -/
theorem dotProduct_mulVec_eq_trace_vecMulVec_mul {R : Type*} [CommSemiring R] (v : n → R)
    (w : m → R) (M : Matrix m n R) : w ⬝ᵥ M *ᵥ v = (vecMulVec v w * M).trace := by
  rw [vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm]

omit [Fintype m] in
/-- **Isotropic averaging.** If the vectors `v i` are in isotropic position,
`∑ i, vecMulVec (v i) (v i) = 1`, then the bilinear forms `v i ⬝ᵥ X *ᵥ v i` of a square matrix
`X` sum to its trace. -/
theorem sum_dotProduct_mulVec_eq_trace {ι R : Type*} [Fintype ι] [DecidableEq n]
    [CommSemiring R] {v : ι → n → R} (hv : ∑ i, vecMulVec (v i) (v i) = 1) (X : Matrix n n R) :
    ∑ i, v i ⬝ᵥ X *ᵥ v i = X.trace := by
  simp_rw [dotProduct_mulVec_eq_trace_vecMulVec_mul, ← trace_sum, ← Finset.sum_mul, hv,
    Matrix.one_mul]

/-- The quadratic form `v ↦ v ⬝ᵥ K *ᵥ v` at `w + d`, expanded in `d`. -/
theorem add_dotProduct_mulVec_add {R : Type*} [CommSemiring R] (K : Matrix n n R)
    (w d : n → R) :
    (w + d) ⬝ᵥ K *ᵥ (w + d) = w ⬝ᵥ K *ᵥ w + d ⬝ᵥ (K + Kᵀ) *ᵥ w + d ⬝ᵥ K *ᵥ d := by
  have hsym : w ⬝ᵥ K *ᵥ d = d ⬝ᵥ Kᵀ *ᵥ w := (dotProduct_transpose_mulVec K d w).symm
  simp only [mulVec_add, add_mulVec, add_dotProduct, dotProduct_add, hsym]
  ring

/-- Entrywise domination of `|A i j|` by `B i j` bounds the absolute value of the bilinear form
of `A` by the bilinear form of `B` on the entrywise absolute values of its arguments. -/
theorem abs_dotProduct_mulVec_le_of_abs_le {R : Type*}
    [Ring R] [LinearOrder R] [IsOrderedRing R] (A : Matrix m n R) {B : Matrix m n R}
    (h : ∀ i j, |A i j| ≤ B i j) (x : m → R) (y : n → R) :
    |x ⬝ᵥ (A *ᵥ y)| ≤ (fun i ↦ |x i|) ⬝ᵥ (B *ᵥ fun j ↦ |y j|) := by
  simp only [dot_mulVec_eq_sum_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  simp only [abs_mul]
  gcongr
  exact h i j

/-- A matrix `M` bounded entrywise by `γ |Rᵀ| |R|`, where the columns of `R` satisfy
`∑ₚ rₚⱼ² ≤ dⱼ`, has quadratic form `|wᵀ M w| ≤ γ n ∑ᵢ dᵢ wᵢ²`, with `n` the number of columns. -/
theorem abs_dotProduct_mulVec_le_of_abs_le_mul_map_abs {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : Matrix n n K} {R : Matrix m n K} {γ : K} {d : n → K}
    (hγ : 0 ≤ γ) (hM : ∀ i j, |M i j| ≤ γ * (Rᵀ.map abs * R.map abs) i j)
    (hcol : ∀ j, ∑ p, R p j ^ 2 ≤ d j) (w : n → K) :
    |w ⬝ᵥ (M *ᵥ w)| ≤ γ * Fintype.card n * ∑ i, d i * w i ^ 2 := by
  have hd (i : n) : 0 ≤ d i := (Finset.sum_nonneg fun p _ ↦ sq_nonneg (R p i)).trans (hcol i)
  set S := ∑ i, d i * w i ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)
  -- `|wᵀ M w| ≤ γ |w|ᵀ |Rᵀ| |R| |w| = γ ∑ₚ (∑ᵢ |rₚᵢ| |wᵢ|)²`
  have h₁ : |w ⬝ᵥ (M *ᵥ w)| ≤ γ * ∑ p, (∑ i, |R p i| * |w i|) ^ 2 := by
    refine (M.abs_dotProduct_mulVec_le_of_abs_le (B := γ • (Rᵀ.map abs * R.map abs))
      (fun i j ↦ by simpa using hM i j) w w).trans_eq ?_
    rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, transpose_map,
      dotProduct_transpose_mulVec, smul_eq_mul]
    simp only [dotProduct, mulVec, map_apply, sq]
  -- Cauchy–Schwarz in each row: `(∑ᵢ |rₚᵢ| |wᵢ|)² ≤ (∑ᵢ rₚᵢ² / dᵢ) S`; a column with `dᵢ = 0`
  -- vanishes
  have h₂ (p : m) : (∑ i, |R p i| * |w i|) ^ 2 ≤ (∑ i, R p i ^ 2 / d i) * S := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
      (fun i _ ↦ div_nonneg (sq_nonneg _) (hd i))
      (fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)) fun i _ ↦ ?_
    rw [mul_pow, sq_abs, sq_abs]
    rcases (hd i).eq_or_lt with h0 | hpos
    · have hR : R p i ^ 2 ≤ 0 := h0 ▸
        (Finset.single_le_sum (fun q _ ↦ sq_nonneg (R q i)) (Finset.mem_univ p)).trans (hcol i)
      rw [← h0]
      nlinarith [sq_nonneg (R p i), sq_nonneg (w i)]
    · exact le_of_eq (by field_simp [hpos.ne'])
  -- the column bounds: `∑ₚ ∑ᵢ rₚᵢ² / dᵢ ≤ n`
  have h₃ : ∑ p, ∑ i, R p i ^ 2 / d i ≤ Fintype.card n := by
    rw [Finset.sum_comm]
    calc ∑ i, ∑ p, R p i ^ 2 / d i ≤ ∑ _i : n, (1 : K) := Finset.sum_le_sum fun i _ ↦ by
          rw [← Finset.sum_div]
          exact div_le_one_of_le₀ (hcol i) (hd i)
      _ = Fintype.card n := by simp
  calc |w ⬝ᵥ (M *ᵥ w)| ≤ γ * ∑ p, (∑ i, |R p i| * |w i|) ^ 2 := h₁
    _ ≤ γ * ((∑ p, ∑ i, R p i ^ 2 / d i) * S) := by
        rw [Finset.sum_mul]
        gcongr with p
        exact h₂ p
    _ ≤ γ * (Fintype.card n * S) := by gcongr
    _ = γ * Fintype.card n * S := by ring

/-- Restricting either factor of a dot product to a set `s` of indices gives the same value. -/
theorem indicator_dotProduct {R : Type*} [NonUnitalNonAssocSemiring R] (s : Set m) (x y : m → R) :
    s.indicator x ⬝ᵥ y = x ⬝ᵥ s.indicator y :=
  Finset.sum_congr rfl fun i _ ↦ by by_cases h : i ∈ s <;> simp [h]

/-- The dot product of `x` with the characteristic vector of a finset `s` is the sum of `x`
over `s`. -/
@[simp]
theorem dotProduct_indicator_one {R : Type*} [NonAssocSemiring R] (x : m → R) (s : Finset m) :
    x ⬝ᵥ (s : Set m).indicator 1 = ∑ i ∈ s, x i := by
  classical
  simp [dotProduct, Set.indicator_apply, Finset.sum_ite_mem]

/-- The dot product of the characteristic vector of a finset `s` with `x` is the sum of `x`
over `s`. -/
@[simp]
theorem indicator_one_dotProduct {R : Type*} [NonAssocSemiring R] (s : Finset m) (x : m → R) :
    (s : Set m).indicator 1 ⬝ᵥ x = ∑ i ∈ s, x i := by
  classical
  simp [dotProduct, Set.indicator_apply, Finset.sum_ite_mem]

/-- The characteristic vector of a finset `s` pairs with the all-ones vector to `#s`. -/
theorem indicator_one_dotProduct_one {R : Type*} [NonAssocSemiring R] (s : Finset m) :
    (s : Set m).indicator 1 ⬝ᵥ (1 : m → R) = #s := by
  classical
  simp [dotProduct, Set.indicator_apply]

/-- The characteristic vector of a finset `s` has squared norm `#s`. -/
theorem indicator_one_dotProduct_self {R : Type*} [NonAssocSemiring R] (s : Finset m) :
    (s : Set m).indicator 1 ⬝ᵥ (s : Set m).indicator (1 : m → R) = #s := by
  classical
  simp [dotProduct, Set.indicator_apply]

/-- The dot product of the characteristic vectors of `s` and `t` is the cardinality
of `s ∩ t`. -/
theorem indicator_one_dotProduct_indicator_one {R : Type*} [NonAssocSemiring R] [DecidableEq m]
    (s t : Finset m) : (s : Set m).indicator 1 ⬝ᵥ (t : Set m).indicator (1 : m → R) =
      #(s ∩ t) := by
  rw [indicator_one_dotProduct]
  simp [Set.indicator_apply]

/-- The dot product of `e_a - e_b` and `e_c - e_d` is `[a = c] - [a = d] - [b = c] + [b = d]`. -/
theorem single_sub_single_dotProduct {R : Type*} [NonAssocRing R] [DecidableEq m] (a b c d : m) :
    (Pi.single a 1 - Pi.single b 1 : m → R) ⬝ᵥ (Pi.single c 1 - Pi.single d 1) =
      (if a = c then 1 else 0) - (if a = d then 1 else 0) - (if b = c then 1 else 0) +
        (if b = d then 1 else 0) := by
  simp only [sub_dotProduct, dotProduct_sub, single_dotProduct, Pi.single_apply, one_mul]
  abel

/-- The dot product of two product vectors on `m × n` factors as the product of the dot products
on `m` and `n`. -/
theorem mul_dotProduct_mul {R : Type*} [CommSemiring R] (a c : m → R) (b d : n → R) :
    (fun p : m × n ↦ a p.1 * b p.2) ⬝ᵥ (fun p ↦ c p.1 * d p.2) = (a ⬝ᵥ c) * (b ⬝ᵥ d) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_mul_mul_comm _ _ _ _

omit [Fintype m] [Fintype n] in
/-- **Relabelling the indices preserves the matrix pairing**: for relabellings `e₁ : I₁ ≃ J₁` and
`e₂ : I₂ ≃ J₂` of the rows and columns of `M`, the vectors `u ∘ e₁.symm` and `v ∘ e₂.symm` pair
under `M.reindex e₁ e₂` as `u` and `v` do under `M`. -/
theorem comp_equiv_symm_dotProduct_reindex_mulVec {I₁ I₂ J₁ J₂ α : Type*}
    [Fintype I₁] [Fintype I₂] [Fintype J₁] [Fintype J₂] [NonUnitalNonAssocSemiring α]
    (e₁ : I₁ ≃ J₁) (e₂ : I₂ ≃ J₂) (M : Matrix I₁ I₂ α) (u : I₁ → α) (v : I₂ → α) :
    u ∘ e₁.symm ⬝ᵥ M.reindex e₁ e₂ *ᵥ (v ∘ e₂.symm) = u ⬝ᵥ M *ᵥ v := by
  simp [submatrix_mulVec_equiv, Function.comp_assoc]

omit [Fintype m] [Fintype n] in
/-- The bilinear pairing of a framed matrix `Pᵀ * N * Q` at `(x, y)` is that of `N` at
`(P *ᵥ x, Q *ᵥ y)`. -/
theorem dotProduct_transpose_mul_mul_mulVec {ι₁ ι₂ κ₁ κ₂ S : Type*}
    [NonUnitalCommSemiring S] [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (P : Matrix ι₁ κ₁ S) (N : Matrix ι₁ ι₂ S) (Q : Matrix ι₂ κ₂ S) (x : κ₁ → S) (y : κ₂ → S) :
    x ⬝ᵥ ((Pᵀ * N * Q) *ᵥ y) = (P *ᵥ x) ⬝ᵥ (N *ᵥ (Q *ᵥ y)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

omit [Fintype m] [Fintype n] in
/-- Invariance of the bilinear pairing of `G * J` at `(A *ᵥ x, B *ᵥ y)`: if `J * B = C * J`,
`G * C = Pᵀ * G` and `P * A = 1`, then
`(A *ᵥ x) ⬝ᵥ (G * J) *ᵥ (B *ᵥ y) = x ⬝ᵥ (G * J) *ᵥ y`. -/
theorem dotProduct_mulVec_mul_mulVec_mulVec_eq_of_mul_eq {ι κ S : Type*} [CommSemiring S]
    [Fintype ι] [Fintype κ] [DecidableEq κ] {A C P G : Matrix κ κ S} {B : Matrix ι ι S}
    {J : Matrix κ ι S}
    (hJ : J * B = C * J) (hG : G * C = Pᵀ * G) (hP : P * A = 1) (x : κ → S) (y : ι → S) :
    (A *ᵥ x) ⬝ᵥ (G * J) *ᵥ (B *ᵥ y) = x ⬝ᵥ (G * J) *ᵥ y := by
  rw [← dotProduct_transpose_mul_mul_mulVec]
  congr 2
  calc Aᵀ * (G * J) * B = Aᵀ * (G * (J * B)) := by rw [Matrix.mul_assoc, Matrix.mul_assoc G]
    _ = Aᵀ * (G * C * J) := by rw [hJ, Matrix.mul_assoc G]
    _ = (P * A)ᵀ * (G * J) := by
      rw [hG, transpose_mul, Matrix.mul_assoc Aᵀ, Matrix.mul_assoc Pᵀ]
    _ = G * J := by rw [hP, transpose_one, Matrix.one_mul]

omit [Fintype m] in
/-- Pairing a finite sum `∑ j ∈ s, A j *ᵥ w j` of images under a family of rectangular matrices
`A j` with a vector `u` gives the sum of the pairings `w j ⬝ᵥ (A j)ᵀ *ᵥ u`. -/
theorem sum_mulVec_dotProduct {ι R : Type*} {k : ι → Type*} [∀ j, Fintype (k j)]
    [NonUnitalCommSemiring R] (s : Finset ι) (A : ∀ j, Matrix n (k j) R) (w : ∀ j, k j → R)
    (u : n → R) :
    (∑ j ∈ s, A j *ᵥ w j) ⬝ᵥ u = ∑ j ∈ s, w j ⬝ᵥ ((A j)ᵀ *ᵥ u) := by
  rw [sum_dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [dotProduct_comm, dotProduct_transpose_mulVec]

omit [Fintype m] in
/-- The zero-diagonal part of a matrix bilinear form over a non-unital ring is its sum over
ordered off-diagonal pairs. -/
theorem dotProduct_mulVec_sub_diagonal_eq_sum_offDiag {𝕜 : Type*} [DecidableEq n]
    [NonUnitalRing 𝕜] (A : Matrix n n 𝕜) (u v : n → 𝕜) :
    u ⬝ᵥ (A - diagonal A.diag) *ᵥ v =
      ∑ p ∈ (Finset.univ : Finset n).offDiag, u p.1 * A p.1 p.2 * v p.2 := by
  let f (p : n × n) := u p.1 * (A - diagonal A.diag) p.1 p.2 * v p.2
  have he : u ⬝ᵥ (A - diagonal A.diag) *ᵥ v =
      ∑ p ∈ (Finset.univ : Finset n) ×ˢ (Finset.univ : Finset n), f p := by
    rw [dot_mulVec_eq_sum_sum, Finset.sum_comm, Finset.sum_product]
  rw [he, ← Finset.sum_offDiag_eq_sum_product _ fun a _ ↦ by simp [f]]
  exact Finset.sum_congr rfl fun _ hp ↦ by
    simp only [f, Matrix.sub_apply, diagonal_apply_ne _ (Finset.mem_offDiag.mp hp).2.2, sub_zero]

omit [Fintype m] in
/-- Over a linearly ordered semiring satisfying `ExistsAddOfLE`, the dot product `v ⬝ᵥ v`, a sum
of squares, is nonnegative. -/
@[simp]
theorem dotProduct_self_nonneg {R : Type*} [Semiring R] [LinearOrder R] [IsOrderedRing R]
    [ExistsAddOfLE R] (v : n → R) : 0 ≤ v ⬝ᵥ v :=
  Fintype.sum_nonneg fun i ↦ mul_self_nonneg (v i)

/-- Evaluating a strict quadratic form bound at a coordinate vector bounds the corresponding
diagonal entry. The comparison need not be compatible with the semiring operations. -/
theorem lt_apply_self_of_lt_dotProduct_mulVec {ι S : Type*} [Fintype ι]
    [NonAssocSemiring S] [Nontrivial S] [LT S] {M : Matrix ι ι S} {t : S}
    (h : ∀ v : ι → S, v ≠ 0 → t * (v ⬝ᵥ v) < v ⬝ᵥ (M *ᵥ v)) (i : ι) : t < M i i := by
  classical
  have hv : Pi.single i (1 : S) ≠ (0 : ι → S) := Pi.single_ne_zero_iff.mpr one_ne_zero
  simpa only [single_dotProduct, Pi.single_eq_same, one_mul, mul_one, mulVec_single_one,
    col_apply] using h _ hv

section Gram

open Finset

variable {ι ρ S : Type*} [Fintype ρ] [CommRing S] [LinearOrder S] [IsStrictOrderedRing S]
variable [Fintype ι]

private theorem sum_gram_entries_le (y : ρ → ι → S) :
    (∑ i, ∑ j, ∑ p, y p i * y p j) ≤ (Fintype.card ι : S) * ∑ i, ∑ p, y p i * y p i := by
  calc
    _ = ∑ p, (∑ i, y p i) ^ 2 := by
      simp only [sq, Finset.sum_mul]
      simp only [Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ p, (Fintype.card ι : S) * ∑ i, y p i ^ 2 := by
      refine sum_le_sum fun p _ ↦ ?_
      simpa only [card_univ] using (sq_sum_le_card_mul_sum_sq (s := univ) (f := y p))
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]; simp only [sq]

/-- If `0 ≤ γ` and `|E i j| ≤ γ (|R|ᵀ |R|) i j` for distinct `i, j` in the support of `v`,
then `v ⬝ᵥ (E *ᵥ v) ≤ ∑ i, (E i i + (card ι - 1) γ (Rᵀ R) i i) v i ^ 2`. -/
theorem dotProduct_mulVec_le_of_offDiag_gram {E : Matrix ι ι S} {R : Matrix ρ ι S}
    {γ : S} (hγ : 0 ≤ γ) (v : ι → S)
    (hoff : ∀ i j, v i ≠ 0 → v j ≠ 0 → i ≠ j → |E i j| ≤ γ * (Rᵀ.map abs * R.map abs) i j) :
    v ⬝ᵥ (E *ᵥ v) ≤ ∑ i, (E i i + ((Fintype.card ι : S) - 1) * γ * (Rᵀ * R) i i) * v i ^ 2 := by
  classical
  let g (i j : ι) := ∑ p, |R p i * v i| * |R p j * v j|
  have hg (i) : g i i = (Rᵀ * R) i i * v i ^ 2 := by
    simp only [g, ← sq, sq_abs, mul_pow, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  have he (i j) : v i * (E i j * v j) ≤
      γ * g i j + if i = j then E i i * v i ^ 2 - γ * g i i else 0 := by
    by_cases hij : i = j
    · subst j
      simp only [↓reduceIte]
      exact le_of_eq (by ring)
    simp only [hij, ↓reduceIte, add_zero]
    by_cases hi : v i = 0
    · simp [g, hi]
    by_cases hj : v j = 0
    · simp [g, hj]
    calc
      _ ≤ |v i| * (γ * (Rᵀ.map abs * R.map abs) i j * |v j|) := by
        apply (le_abs_self _).trans
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hoff i j hi hj hij) (abs_nonneg _)) (abs_nonneg _)
      _ = _ := by
        simp only [g, Matrix.mul_apply, transpose_apply, map_apply, Finset.sum_mul, Finset.mul_sum]
        refine sum_congr rfl fun p _ ↦ ?_
        simp only [abs_mul]
        ring
  have hb : (∑ i, ∑ j, g i j) ≤ (Fintype.card ι : S) * ∑ i, g i i :=
    sum_gram_entries_le (fun p i ↦ |R p i * v i|)
  simp only [mulVec, dotProduct, Finset.mul_sum]
  refine (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ he i j).trans ?_
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hb hγ) le_rfl).trans_eq ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hg]
  ring

end Gram

omit [Fintype m] in
/-- The dot product `v ⬝ᵥ v` is the sum of the squares of the entries of `v`. -/
theorem dotProduct_self_eq_sum_sq {R : Type*} [Semiring R] (v : n → R) :
    v ⬝ᵥ v = ∑ i, v i ^ 2 := by
  simp only [dotProduct, sq]

omit [Fintype m] in
/-- Over a linearly ordered ring, `v ⬝ᵥ v` is positive exactly when `v` is nonzero. -/
@[simp]
theorem dotProduct_self_pos_iff {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {v : n → R} : 0 < v ⬝ᵥ v ↔ v ≠ 0 :=
  (dotProduct_self_nonneg v).lt_iff_ne'.trans dotProduct_self_eq_zero.not

omit [Fintype m] in
/-- **Cauchy–Schwarz** for the dot product over a linearly ordered commutative semiring satisfying
`ExistsAddOfLE`: `(u ⬝ᵥ v)² ≤ (u ⬝ᵥ u) (v ⬝ᵥ v)`. -/
theorem dotProduct_sq_le_dotProduct_self_mul_dotProduct_self {R : Type*} [CommSemiring R]
    [LinearOrder R] [IsOrderedRing R] [ExistsAddOfLE R] (u v : n → R) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  classical
  have h2 (a b : R) : 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
    wlog hab : a ≤ b generalizing a b
    · simpa [mul_comm, add_comm] using this b a (le_of_not_ge hab)
    obtain ⟨d, rfl⟩ := exists_add_of_le hab
    calc 2 * (a * (a + d)) = 2 * (a * a) + 2 * (a * d) := by ring
      _ ≤ 2 * (a * a) + 2 * (a * d) + d ^ 2 := le_add_of_nonneg_right (sq_nonneg d)
      _ = a ^ 2 + (a + d) ^ 2 := by ring
  suffices ∀ s : Finset n,
      (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i * u i) * (∑ i ∈ s, v i * v i) from
    this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hcross : 2 * (u a * v a * ∑ i ∈ s, u i * v i) ≤
        u a * u a * ∑ i ∈ s, v i * v i + (∑ i ∈ s, u i * u i) * (v a * v a) := by
      calc 2 * (u a * v a * ∑ i ∈ s, u i * v i)
          = ∑ i ∈ s, 2 * ((u a * v i) * (u i * v a)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i ∈ s, ((u a * v i) ^ 2 + (u i * v a) ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ h2 _ _
        _ = u a * u a * ∑ i ∈ s, v i * v i + (∑ i ∈ s, u i * u i) * (v a * v a) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    calc (u a * v a + ∑ i ∈ s, u i * v i) ^ 2
        = u a * u a * (v a * v a) + 2 * (u a * v a * ∑ i ∈ s, u i * v i) +
            (∑ i ∈ s, u i * v i) ^ 2 := by ring
      _ ≤ u a * u a * (v a * v a) +
            (u a * u a * ∑ i ∈ s, v i * v i + (∑ i ∈ s, u i * u i) * (v a * v a)) +
            (∑ i ∈ s, u i * u i) * ∑ i ∈ s, v i * v i :=
          add_le_add (add_le_add_right hcross _) ih
      _ = (u a * u a + ∑ i ∈ s, u i * u i) * (v a * v a + ∑ i ∈ s, v i * v i) := by ring

/-- **Frobenius bound** for matrix-vector multiplication over a linearly ordered commutative
semiring satisfying `ExistsAddOfLE`:
`(B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) ≤ (∑ p, B p ⬝ᵥ B p) * (ξ ⬝ᵥ ξ)`. -/
theorem dotProduct_self_mulVec_le {R : Type*} [CommSemiring R] [LinearOrder R] [IsOrderedRing R]
    [ExistsAddOfLE R] (B : Matrix m n R) (ξ : n → R) :
    (B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) ≤ (∑ p, B p ⬝ᵥ B p) * (ξ ⬝ᵥ ξ) := by
  calc (B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ)
      = ∑ p, (B p ⬝ᵥ ξ) ^ 2 := by simp [dotProduct, mulVec_apply, sq]
    _ ≤ ∑ p, (B p ⬝ᵥ B p) * (ξ ⬝ᵥ ξ) :=
      Finset.sum_le_sum fun p _ ↦ dotProduct_sq_le_dotProduct_self_mul_dotProduct_self _ _
    _ = (∑ p, B p ⬝ᵥ B p) * (ξ ⬝ᵥ ξ) := (Finset.sum_mul ..).symm

/-- Over a linearly ordered commutative ring, a matrix whose entries are bounded by `M` in
absolute value satisfies `|B ξ|² ≤ #m #n M² |ξ|²`. -/
theorem dotProduct_self_mulVec_le_of_abs_le {R : Type*} [CommRing R] [LinearOrder R]
    [IsOrderedRing R] {M : R} {B : Matrix m n R} (hB : ∀ p q, |B p q| ≤ M) (ξ : n → R) :
    (B *ᵥ ξ) ⬝ᵥ (B *ᵥ ξ) ≤ Fintype.card m * Fintype.card n * M ^ 2 * (ξ ⬝ᵥ ξ) := by
  refine (dotProduct_self_mulVec_le B ξ).trans <|
    mul_le_mul_of_nonneg_right ?_ (dotProduct_self_nonneg ξ)
  calc ∑ p, B p ⬝ᵥ B p
      ≤ ∑ _p : m, ∑ _q : n, M ^ 2 := Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ by
        rw [← sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB p q) 2
    _ = Fintype.card m * Fintype.card n * M ^ 2 := by simp [mul_assoc]

/-- For a skew-symmetric matrix `x`, multiplying a row vector `w` by `x` gives `-(x w)`. -/
theorem vecMul_eq_neg_mulVec_of_transpose_eq_neg {R : Type*} [CommRing R] {x : Matrix n n R}
    (hx : xᵀ = -x) (w : n → R) : w ᵥ* x = -(x *ᵥ w) := by
  rw [← mulVec_transpose, hx, neg_mulVec]

/-- A skew-symmetric matrix `x` is skew-adjoint for the dot product:
`a ⬝ᵥ x b = -(x a ⬝ᵥ b)`. -/
theorem dotProduct_mulVec_of_transpose_eq_neg {R : Type*} [CommRing R] {x : Matrix n n R}
    (hx : xᵀ = -x) (a b : n → R) : a ⬝ᵥ (x *ᵥ b) = -((x *ᵥ a) ⬝ᵥ b) := by
  rw [dotProduct_mulVec, vecMul_eq_neg_mulVec_of_transpose_eq_neg hx, neg_dotProduct]

/-- A skew-symmetric matrix `x` over a domain in which `2 ≠ 0` satisfies `v ⬝ᵥ x v = 0`. -/
theorem dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg {R : Type*} [CommRing R] [IsDomain R]
    [NeZero (2 : R)] {x : Matrix n n R} (hx : xᵀ = -x) (v : n → R) : v ⬝ᵥ (x *ᵥ v) = 0 := by
  have h := dotProduct_mulVec_of_transpose_eq_neg hx v v
  rw [dotProduct_comm (x *ᵥ v)] at h
  have h2 : (2 : R) * (v ⬝ᵥ (x *ᵥ v)) = 0 := by linear_combination h
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-- An eigenvector of a skew-symmetric matrix for a nonzero eigenvalue is isotropic for the dot
product, over a domain in which `2 ≠ 0`. -/
theorem dotProduct_self_eq_zero_of_transpose_eq_neg_of_mulVec_eq_smul {R : Type*} [CommRing R]
    [IsDomain R] [NeZero (2 : R)] {x : Matrix n n R} (hx : xᵀ = -x) {c : R} (hc : c ≠ 0) {v : n → R}
    (hv : x *ᵥ v = c • v) : v ⬝ᵥ v = 0 := by
  have h := dotProduct_mulVec_self_eq_zero_of_transpose_eq_neg hx v
  rw [hv, dotProduct_smul, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left hc

/-- The dot product of `l` with `Fin.snoc v a` splits off the last entry: it is the dot product of
`Fin.init l` with `v`, plus `l (Fin.last d) * a`. -/
@[simp]
theorem dotProduct_snoc {d : ℕ} {α : Type*} [Mul α] [AddCommMonoid α] (l : Fin (d + 1) → α)
    (v : Fin d → α) (a : α) :
    l ⬝ᵥ Fin.snoc (α := fun _ ↦ α) v a = Fin.init l ⬝ᵥ v + l (Fin.last d) * a := by
  simp only [dotProduct, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.init]

/-- The dot product of `f ∘ l` with `g ∘ Fin.snoc v a` splits off the last entry: it is the dot
product of `f ∘ Fin.init l` with `g ∘ v`, plus `f (l (Fin.last d)) * g a`. -/
theorem comp_dotProduct_comp_snoc {d : ℕ} {α β γ : Type*} [Mul α] [AddCommMonoid α] (f : γ → α)
    (g : β → α) (l : Fin (d + 1) → γ) (v : Fin d → β) (a : β) :
    (fun j ↦ f (l j)) ⬝ᵥ (fun j ↦ g (Fin.snoc (α := fun _ ↦ β) v a j)) =
      (fun j ↦ f (Fin.init l j)) ⬝ᵥ (fun j ↦ g (v j)) + f (l (Fin.last d)) * g a :=
  (congrArg _ (Fin.comp_snoc g v a)).trans (dotProduct_snoc _ _ _)

end Matrix

namespace TauCeti

/-- The dot product of a vector with strictly positive entries and a nonzero nonnegative vector
is strictly positive. -/
theorem dotProduct_pos {n R : Type*} [Fintype n] [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] {v y : n → R} (hv : ∀ j, 0 < v j) (hy : 0 ≤ y) (hy0 : y ≠ 0) :
    0 < v ⬝ᵥ y := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy0
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hv k).le (hy k))
    ⟨j, Finset.mem_univ j, mul_pos (hv j) ((hy j).lt_of_ne' hj)⟩

/-- For a vector `c` of strictly positive weights and a nonnegative vector `x`, the pairing
`c ⬝ᵥ x` vanishes only when `x` does. -/
@[simp]
theorem dotProduct_eq_zero_iff_of_pos {ι R : Type*} [Fintype ι] [NonUnitalNonAssocSemiring R]
    [PartialOrder R] [IsOrderedAddMonoid R] [PosMulMono R] [NoZeroDivisors R]
    {c x : ι → R} (hc : ∀ i, 0 < c i) (hx : 0 ≤ x) :
    c ⬝ᵥ x = 0 ↔ x = 0 := by
  simp [dotProduct, Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hc j).le (hx j),
    (hc _).ne', funext_iff]

/-- Against strictly positive weights `v`, a vector `x` dominating `y` coordinatewise whose pairing
with `v` is at most that of `y` is `y`. -/
theorem eq_of_le_of_dotProduct_le {n R : Type*} [Fintype n] [Ring R] [PartialOrder R]
    [IsStrictOrderedRing R] {v x y : n → R} (hv : ∀ j, 0 < v j) (hyx : y ≤ x)
    (h : v ⬝ᵥ x ≤ v ⬝ᵥ y) : x = y := by
  by_contra hne
  have hpos := dotProduct_pos hv (sub_nonneg.2 hyx) (sub_ne_zero.2 hne)
  rw [dotProduct_sub, sub_pos] at hpos
  exact (h.trans_lt hpos).false

/-- The pairing of `v` with the constant vector `t` is the sum of the entries of `v` times `t`. -/
@[simp]
theorem dotProduct_const {n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R] (v : n → R)
    (t : R) : (v ⬝ᵥ fun _ => t) = (∑ i, v i) * t := by
  simp [dotProduct, Finset.sum_mul]

/-- The pairing of the constant vector `t` with `v` is `t` times the sum of the entries of `v`. -/
@[simp]
theorem const_dotProduct {n R : Type*} [Fintype n] [NonUnitalNonAssocSemiring R] (t : R)
    (v : n → R) : ((fun _ => t) ⬝ᵥ v) = t * ∑ i, v i := by
  simp [dotProduct, Finset.mul_sum]

open Finset in
/-- Over a characteristic-zero ring without zero divisors, permutations of a nonconstant weight
vector separate distinct vectors of equal total by their dot products. Multiplication need
not be associative. -/
theorem exists_dotProduct_comp_perm_ne {ι R : Type*} [Fintype ι] [NonAssocRing R]
    [NoZeroDivisors R] [CharZero R] {α β w : ι → R} (hw : ∃ p q, w p ≠ w q)
    (hsum : ∑ i, α i = ∑ i, β i) (hne : α ≠ β) :
    ∃ σ : Equiv.Perm ι, α ⬝ᵥ (w ∘ σ) ≠ β ⬝ᵥ (w ∘ σ) := by
  classical
  obtain ⟨p, q, hpq⟩ := hw
  have h0 : ∑ i, (α i - β i) = 0 := by rw [sum_sub_distrib, hsum, sub_self]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨j, hij⟩ : ∃ j, α i - β i ≠ α j - β j := by
    by_contra! h
    have : Nonempty ι := ⟨i⟩
    simp only [← h, sum_const, card_univ, nsmul_eq_mul] at h0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (sub_ne_zero.mpr hi) h0
  have hne' : i ≠ j := fun h ↦ hij (h ▸ rfl)
  by_contra! hc
  obtain ⟨σ, rfl, rfl⟩ := MulAction.is_two_pretransitive_iff.mp
    (Equiv.Perm.isMultiplyPretransitive ι 2) hne' (show p ≠ q from fun h ↦ hpq (congrArg w h))
  have hz (τ : Equiv.Perm ι) : (α - β) ⬝ᵥ (w ∘ τ) = 0 := by
    rw [sub_dotProduct, hc τ, sub_self]
  simp only [Equiv.Perm.smul_def] at hpq
  have hswap := hz (σ * Equiv.swap i j)
  rw [Equiv.Perm.coe_mul, ← Function.comp_assoc] at hswap
  have h : (α - β) ⬝ᵥ (w ∘ σ) - (α - β) ⬝ᵥ ((w ∘ σ) ∘ Equiv.swap i j) = 0 := by
    rw [hz σ, hswap, sub_self]
  rw [← dotProduct_sub, sub_comp_swap_eq_single_sub_single (w ∘ σ) i j] at h
  simp only [dotProduct_sub, dotProduct_single, ← sub_mul, Function.comp_apply, Pi.sub_apply] at h
  exact mul_ne_zero (sub_ne_zero.2 hij) (sub_ne_zero.2 hpq) h

/-- A vector is orthogonal to all vectors summing to `0` if and only if it is constant (all entries
equal `w i₀`). -/
theorem forall_dotProduct_eq_zero_of_sum_eq_zero_iff {ι R : Type*} [Fintype ι]
    [NonAssocRing R] {w : ι → R} (i₀ : ι) :
    (∀ d : ι → R, ∑ i, d i = 0 → d ⬝ᵥ w = 0) ↔ ∀ i, w i = w i₀ := by
  classical
  constructor
  · intro h i
    have := h (Pi.single i 1 - Pi.single i₀ 1) (by simp [Finset.sum_sub_distrib])
    simpa [sub_dotProduct, sub_eq_zero] using this
  · intro h d hd
    simp only [dotProduct, h _]
    rw [← Finset.sum_mul, hd, zero_mul]

/-- A nonnegative vector `y` pairs with `v` to at least the least entry of `v` times the sum of the
entries of `y`. -/
theorem inf'_mul_sum_le_dotProduct {n R : Type*} [Fintype n] [Nonempty n] [Semiring R]
    [LinearOrder R] [IsOrderedRing R] (v : n → R) {y : n → R} (hy : 0 ≤ y) :
    Finset.univ.inf' Finset.univ_nonempty v * ∑ i, y i ≤ v ⬝ᵥ y := by
  rw [Finset.mul_sum, dotProduct]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (hy i)

/-- For weights `p` of total weight `1`, the `p`-average of the differences `v i - c` is
`p ⬝ᵥ v - c`. -/
theorem sum_mul_sub_eq_dotProduct_sub {ι R : Type*} [Fintype ι] [NonAssocRing R] {p : ι → R}
    (hp : ∑ i, p i = 1) (v : ι → R) (c : R) : ∑ i, p i * (v i - c) = p ⬝ᵥ v - c := by
  simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_const_of_sum_eq_one hp, dotProduct]

/-- For weights `p` of total weight `1`, the `p`-average of the differences `c - v i` is
`c - p ⬝ᵥ v`. -/
theorem sum_mul_sub_eq_sub_dotProduct {ι R : Type*} [Fintype ι] [NonAssocRing R] {p : ι → R}
    (hp : ∑ i, p i = 1) (v : ι → R) (c : R) : ∑ i, p i * (c - v i) = c - p ⬝ᵥ v := by
  simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_const_of_sum_eq_one hp, dotProduct]

/-- Affine changes of a matrix commute with averaging its rows against weights `q` of total weight
`1`. -/
theorem smul_add_const_mulVec {ι κ R : Type*} [Fintype κ] [Semiring R] {q : κ → R}
    (hq : ∑ j, q j = 1) (A : Matrix ι κ R) (c d : R) :
    (c • A + Matrix.of fun _ _ ↦ d) *ᵥ q = c • (A *ᵥ q) + fun _ ↦ d := by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.of_const_mulVec, hq, mul_one]

/-- Affine changes of a matrix commute with averaging its columns against weights `p` of total
weight `1`. -/
theorem vecMul_smul_add_const {ι κ R : Type*} [Fintype ι] [CommSemiring R] {p : ι → R}
    (hp : ∑ i, p i = 1) (A : Matrix ι κ R) (c d : R) :
    p ᵥ* (c • A + Matrix.of fun _ _ ↦ d) = c • (p ᵥ* A) + fun _ ↦ d := by
  have hconst : p ᵥ* (Matrix.of fun _ _ ↦ d : Matrix ι κ R) = fun _ ↦ d := by
    ext j
    simp [Matrix.vecMul, hp]
  rw [Matrix.vecMul_add, Matrix.vecMul_smul, hconst]

/-- Affine changes of a matrix commute with averaging against weights of sum one: for weights
`p` and `q` of total weight `1`, the pairing of `c • A` plus the constant matrix `d` is `c` times
the pairing of `A` plus `d`. -/
theorem dotProduct_smul_add_const_mulVec {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommSemiring R] {p : ι → R} {q : κ → R} (hp : ∑ i, p i = 1) (hq : ∑ j, q j = 1)
    (A : Matrix ι κ R) (c d : R) :
    p ⬝ᵥ ((c • A + Matrix.of fun _ _ ↦ d) *ᵥ q) = c * (p ⬝ᵥ (A *ᵥ q)) + d := by
  rw [smul_add_const_mulVec hq, dotProduct_add, dotProduct_smul, smul_eq_mul, dotProduct_const,
    hp, one_mul]

/-- **Second moment about a point.** For weights `p` summing to `1` and the mean
`μ = ∑_j p_j y_j`, the second moment `∑_j p_j ‖y_j - a‖²` about a point `a` is the second moment
about the mean plus `‖μ - a‖²`, with squared lengths written as dot products. This is
`Finset.sum_mul_sub_sq_eq` summed over the coordinates. -/
theorem sum_mul_dotProduct_sub_eq {ι k R : Type*} [Fintype ι] [Fintype k] [CommRing R]
    (p : ι → R) (y : ι → k → R) (hp : ∑ j, p j = 1) (a : k → R) :
    ∑ j, p j * ((y j - a) ⬝ᵥ (y j - a)) =
      ∑ j, p j * ((y j - ∑ l, p l • y l) ⬝ᵥ (y j - ∑ l, p l • y l)) +
        (∑ l, p l • y l - a) ⬝ᵥ (∑ l, p l • y l - a) := by
  have hμ (r : k) : (∑ l, p l • y l) r = ∑ l, p l * y l r := by simp [Finset.sum_apply]
  -- Swapping the sums over points and coordinates writes a second moment coordinatewise.
  have hswap (b : k → R) :
      ∑ j, p j * ((y j - b) ⬝ᵥ (y j - b)) = ∑ r, ∑ j, p j * (b r - y j r) ^ 2 := by
    simp only [dotProduct, Pi.sub_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap, hswap, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_mul_sub_sq_eq Finset.univ hp (a r) (fun j ↦ y j r), Pi.sub_apply, hμ]
  ring

/-- **The variance is the least second moment.** For weights `p` summing to `1`, the second moment
about the mean `μ = ∑_j p_j y_j` is at most the second moment about any point `a`. -/
theorem sum_mul_dotProduct_sub_sum_smul_le {ι k R : Type*} [Fintype ι] [Fintype k] [CommRing R]
    [LinearOrder R] [IsStrictOrderedRing R] (p : ι → R) (y : ι → k → R) (hp : ∑ j, p j = 1)
    (a : k → R) :
    ∑ j, p j * ((y j - ∑ l, p l • y l) ⬝ᵥ (y j - ∑ l, p l • y l)) ≤
      ∑ j, p j * ((y j - a) ⬝ᵥ (y j - a)) := by
  rw [sum_mul_dotProduct_sub_eq p y hp a]
  exact le_add_of_nonneg_right (Fintype.sum_nonneg fun i ↦ mul_self_nonneg _)

/-- Let `a` be a coefficient vector of a single weight `w` (`a d = 0` unless `u d = w`). If the
combination of the `y d` with coefficients `a` vanishes, then so does its part of every weight
`m`. -/
theorem dotProduct_ite_eq_zero_of_single_weight {R s Λ : Type*}
    [NonUnitalNonAssocSemiring R] [Fintype s] [DecidableEq Λ] (u : s → Λ) (y a : s → R) {w : Λ}
    (hw : ∀ d, u d ≠ w → a d = 0) (hy : a ⬝ᵥ y = 0) (m : Λ) :
    (a ⬝ᵥ fun d ↦ if u d = m then y d else 0) = 0 := by
  simp only [dotProduct, mul_ite, mul_zero, ← Finset.sum_filter] at hy ⊢
  -- Only the weight `w` contributes.
  by_cases hm : m = w
  · subst hm
    rwa [Finset.sum_filter_of_ne fun d _ hd ↦ not_not.mp fun h ↦ hd (by rw [hw d h, zero_mul])]
  · exact Finset.sum_eq_zero fun d hd ↦ by
      rw [hw d ((Finset.mem_filter.mp hd).2 ▸ hm), zero_mul]

end TauCeti

namespace Finset

open Polynomial in
/-- Over an infinite integral domain, for finitely many nonzero vectors `v` there is a vector `w`
with `w ⬝ᵥ v ≠ 0` for each of them. -/
theorem exists_forall_dotProduct_ne_zero {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    [Infinite R] (V : Finset (ι → R)) (hV : ∀ v ∈ V, v ≠ 0) :
    ∃ w : ι → R, ∀ v ∈ V, w ⬝ᵥ v ≠ 0 := by
  classical
  -- Number the coordinates by `e`; then `(M ^ e ·) ⬝ᵥ v` is the value at `M` of the nonzero
  -- polynomial `P v` whose coefficients are the coordinates of `v`.
  let e := Fintype.equivFin ι
  let P : (ι → R) → R[X] := fun v => ofFn _ (v ∘ e.symm)
  have hP (v : ι → R) (M : R) : (P v).eval M = (fun i => M ^ (e i : ℕ)) ⬝ᵥ v := by
    simp only [P]
    rw [ofFn_eq_sum_monomial, eval_finsetSum, dotProduct, ← e.symm.sum_comp]
    simp [mul_comm]
  have hP0 (v : ι → R) (hv : v ≠ 0) : P v ≠ 0 := by
    intro h
    refine hv (funext fun i => ?_)
    simpa [P] using congrFun ((injective_ofFn _).eq_iff.1 (h.trans (map_zero _).symm)) (e i)
  obtain ⟨M, hM⟩ : ∃ M : R, (∏ v ∈ V, P v).eval M ≠ 0 := by
    by_contra! h
    exact Finset.prod_ne_zero_iff.2 (fun v hv => hP0 v (hV v hv))
      (Polynomial.funext fun M => by simpa using h M)
  rw [eval_prod, Finset.prod_ne_zero_iff] at hM
  exact ⟨fun i => M ^ (e i : ℕ), fun v hv => by rw [← hP]; exact hM v hv⟩

end Finset

namespace Multiset

/-- The multiplicity vector `a ↦ count a s` of a multiset `s` pairs with `v` to the sum of `v`
over `s`. -/
theorem natCast_count_dotProduct {ι R : Type*} [Fintype ι] [DecidableEq ι] [NonAssocSemiring R]
    (s : Multiset ι) (v : ι → R) : (fun a ↦ (s.count a : R)) ⬝ᵥ v = (s.map v).sum := by
  simpa only [dotProduct, nsmul_eq_mul, finsum_eq_sum_of_fintype] using
    s.finsum_count_nsmul_eq_sum_map v

/-- Over a division semiring, the vector `a ↦ count a s / k` pairs with `v` to the sum of `v` over
the multiset `s`, divided by `k`. -/
theorem natCast_count_div_dotProduct {ι R : Type*} [Fintype ι] [DecidableEq ι] [DivisionSemiring R]
    (s : Multiset ι) (k : ℕ) (v : ι → R) :
    (fun a ↦ (s.count a : R) / k) ⬝ᵥ v = (s.map v).sum / k := by
  rw [← natCast_count_dotProduct, dotProduct, dotProduct, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [div_eq_mul_inv, mul_assoc, mul_assoc, ((Nat.cast_commute k (v a)).inv_left₀).eq]

end Multiset
