/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Homogenize.Basic
public import TauCeti.RingTheory.MvPolynomial.LinearSubst
import TauCeti.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Homogeneous substitution on univariate polynomials

View a polynomial of degree at most `n` as a binary form of degree `n`, with the second
variable specialized to one. A matrix with rows `(a, b)` and `(c, d)` acts by substituting
`a X + b` and `c X + d` into the two homogeneous variables. This works over any commutative
semiring, including when the degree drops or the matrix is singular. The operation transports
`MvPolynomial.linearSubstRep` to the univariate coordinates and composes in reverse matrix order.
For the Cayley transform `x ↦ (x + 1) / (x - 1)` the values are given by
`Polynomial.aeval_homogSubst_cayley` and `Polynomial.aeval_one_homogSubst_cayley`.
-/

public section

open Matrix

namespace Polynomial

variable {R : Type*} [CommSemiring R]

/-- Substitute a matrix in the degree-`n` homogenization of `p` and dehomogenize at `(X, 1)`.
Only coefficients of degree at most `n` enter the substitution. -/
noncomputable def homogSubst (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) : R[X] :=
  MvPolynomial.aeval ![X, 1] (MvPolynomial.linearSubst M (p.homogenize n))

/-- The substitution is the evaluation of the homogenization at the two affine linear forms. -/
theorem homogSubst_eq_aeval (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    p.homogSubst n M = MvPolynomial.aeval
      ![C (M 0 0) * X + C (M 0 1), C (M 1 0) * X + C (M 1 1)] (p.homogenize n) := by
  rw [homogSubst, MvPolynomial.aeval_linearSubst]
  congr 1
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Homogeneous substitution is division-free, with one term for each pair of exponents
adding to `n`. -/
theorem homogSubst_eq_sum (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    p.homogSubst n M =
      ∑ k ∈ Finset.range (n + 1), C (p.coeff k) *
        ((C (M 0 0) * X + C (M 0 1)) ^ k * (C (M 1 0) * X + C (M 1 1)) ^ (n - k)) := by
  rw [homogSubst_eq_aeval, aeval_homogenize_eq_sum]
  simpa only [mul_assoc, C_eq_algebraMap] using
    (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l ↦ C (p.coeff k) *
        ((C (M 0 0) * X + C (M 0 1)) ^ k * (C (M 1 0) * X + C (M 1 1)) ^ l)) n)

/-- Homogeneous substitution depends only on coefficients through the formal degree. -/
theorem homogSubst_congr {p q : R[X]} {n : ℕ}
    (h : ∀ i ≤ n, p.coeff i = q.coeff i) (M : Matrix (Fin 2) (Fin 2) R) :
    p.homogSubst n M = q.homogSubst n M := by
  simp only [homogSubst_eq_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [h i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]

/-- The homogeneous substitution of degree `n` has degree at most `n`. -/
@[grind! .]
theorem natDegree_homogSubst_le (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    (p.homogSubst n M).natDegree ≤ n := by
  rw [homogSubst_eq_aeval]
  apply (isHomogeneous_homogenize p).natDegree_aeval_le
  intro i
  fin_cases i <;> exact natDegree_linear_le

/-- Homogenizing the substituted polynomial recovers the substituted binary form. -/
@[simp]
theorem homogenize_homogSubst (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    (p.homogSubst n M).homogenize n = MvPolynomial.linearSubst M (p.homogenize n) :=
  homogenize_eq_of_isHomogeneous ((isHomogeneous_homogenize p).linearSubst M) (by rw [homogSubst])

/-- In univariate coordinates homogeneous substitution is the action of
`MvPolynomial.linearSubstRep` on binary forms of degree `n`. -/
theorem homogSubst_eq_aeval_linearSubstRep (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    p.homogSubst n M = MvPolynomial.aeval ![X, 1]
      (MvPolynomial.linearSubstRep (Fin 2) R n (MulOpposite.op M)
        ⟨p.homogenize n, isHomogeneous_homogenize p⟩ : MvPolynomial (Fin 2) R) := by
  rw [MvPolynomial.coe_linearSubstRep_apply, MulOpposite.unop_op, homogSubst]

/-- The identity matrix recovers the polynomial when its degree is at most the formal degree. -/
@[simp]
theorem homogSubst_one (p : R[X]) {n : ℕ} (hp : p.natDegree ≤ n) :
    p.homogSubst n 1 = p := by
  simp [homogSubst, hp]

/-- Substituting first along `M` and then along `N` substitutes along `M * N`. -/
theorem homogSubst_mul_matrix (p : R[X]) (n : ℕ) (M N : Matrix (Fin 2) (Fin 2) R) :
    p.homogSubst n (M * N) = (p.homogSubst n M).homogSubst n N := by
  conv_rhs => rw [homogSubst]
  rw [homogenize_homogSubst, ← MvPolynomial.linearSubst_mul_apply, homogSubst]

/-- Substituting into the zero polynomial gives zero. -/
@[simp]
theorem zero_homogSubst (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    (0 : R[X]).homogSubst n M = 0 := by
  simp [homogSubst]

/-- Homogeneous substitution is additive in the input polynomial. -/
@[simp]
theorem add_homogSubst (p q : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    (p + q).homogSubst n M = p.homogSubst n M + q.homogSubst n M := by
  simp [homogSubst]

/-- Homogeneous substitution commutes with multiplication by a constant polynomial. -/
@[simp]
theorem C_mul_homogSubst (r : R) (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    (C r * p).homogSubst n M = C r * p.homogSubst n M := by
  simp [homogSubst]

/-- Homogeneous substitution commutes with multiplication by a numeral. -/
@[simp]
theorem ofNat_mul_homogSubst (k : ℕ) [k.AtLeastTwo] (p : R[X]) (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) R) :
    ((ofNat(k) : R[X]) * p).homogSubst n M = ofNat(k) * p.homogSubst n M := by
  simpa only [map_ofNat] using C_mul_homogSubst (ofNat(k) : R) p n M

/-- Homogeneous substitution commutes with scalar multiplication of the input polynomial. -/
@[simp]
theorem smul_homogSubst (r : R) (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    (r • p).homogSubst n M = r • p.homogSubst n M := by
  simp only [smul_eq_C_mul, C_mul_homogSubst]

/-- Rescaling the matrix by a scalar multiplies the substituted polynomial by the
scalar to the formal degree. -/
theorem homogSubst_smul_matrix (p : R[X]) (n : ℕ) (r : R) (M : Matrix (Fin 2) (Fin 2) R) :
    p.homogSubst n (r • M) = r ^ n • p.homogSubst n M := by
  simp [homogSubst, (isHomogeneous_homogenize p).linearSubst_smul]

/-- Substituting along the scalar matrix `r • 1` multiplies a polynomial of degree at most the
formal degree `n` by `r ^ n`. -/
theorem homogSubst_scalar (p : R[X]) {n : ℕ} (hp : p.natDegree ≤ n) (r : R) :
    p.homogSubst n (Matrix.scalar (Fin 2) r) = C (r ^ n) * p := by
  rw [Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, homogSubst_smul_matrix,
    homogSubst_one p hp, smul_eq_C_mul]

/-- Substituting along an affine matrix `[[a, b], [0, 1]]` composes a polynomial of degree at most
the formal degree `n` with `a X + b`: the second homogeneous variable is not rescaled. -/
theorem homogSubst_eq_comp (p : R[X]) {n : ℕ} (hp : p.natDegree ≤ n) (a b : R) :
    p.homogSubst n !![a, b; 0, 1] = p.comp (C a * X + C b) := by
  rw [homogSubst_eq_sum, comp, eval₂_eq_sum_range' C (Nat.lt_succ_of_le hp)]
  simp

/-- The homogeneous substitution of the monomial `X ^ i`, of degree at most the formal degree `n`,
along `[[a, b], [c, d]]` is `(a X + b) ^ i (c X + d) ^ (n - i)`. -/
theorem homogSubst_X_pow {i n : ℕ} (hi : i ≤ n) (M : Matrix (Fin 2) (Fin 2) R) :
    (X ^ i : R[X]).homogSubst n M =
      (C (M 0 0) * X + C (M 0 1)) ^ i * (C (M 1 0) * X + C (M 1 1)) ^ (n - i) := by
  rw [homogSubst_eq_aeval, homogenize_X_pow hi]
  simp

/-- Substituting along a diagonal matrix `[[c, 0], [0, d]]` multiplies the coefficient of `X ^ k`
by `c ^ k * d ^ (n - k)` for `k` up to the formal degree `n`, and drops the coefficients of
higher degree. -/
theorem coeff_homogSubst_diagonal (p : R[X]) (n : ℕ) (c d : R) (k : ℕ) :
    (p.homogSubst n !![c, 0; 0, d]).coeff k =
      if k ≤ n then c ^ k * d ^ (n - k) * p.coeff k else 0 := by
  have hterm (j : ℕ) : C (p.coeff j) * ((C c * X + C 0) ^ j * (C 0 * X + C d) ^ (n - j)) =
      C (c ^ j * d ^ (n - j) * p.coeff j) * X ^ j := by
    simp only [map_zero, add_zero, zero_mul, zero_add, mul_pow, ← C_pow, map_mul]
    ring
  rw [(homogSubst_eq_sum p n !![c, 0; 0, d]).trans (Finset.sum_congr rfl fun j _ ↦ hterm j)]
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_iff]

/-- Substituting along a matrix `[[a, a], [b, b]]` with two equal columns gives `(X + 1) ^ n`
times the value at `(a, b)` of the degree-`n` homogenization of `p`. -/
theorem homogSubst_eq_C_mul_X_add_one_pow (p : R[X]) (n : ℕ) (a b : R) :
    p.homogSubst n !![a, a; b, b] =
      C (MvPolynomial.aeval ![a, b] (p.homogenize n)) * (X + 1) ^ n := by
  rw [aeval_homogenize_eq_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_sum, Finset.sum_mul, homogSubst_eq_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j :=
    ⟨n - k, (Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).symm⟩
  simp [← mul_add_one, mul_pow]
  ring

/-- Substitution distributes over a product at formal degree `m + n` when the factors
have degrees at most `m` and `n`, respectively. -/
theorem mul_homogSubst (p q : R[X]) {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (p * q).homogSubst (m + n) M = p.homogSubst m M * q.homogSubst n M := by
  simp [homogSubst, homogenize_mul p q hp hq]

/-- For `p` of degree at most `n`, raising the formal degree of the substitution from `n` to `m + n`
multiplies it by the `m`-th power of the second affine form. -/
theorem homogSubst_add_left (p : R[X]) (m : ℕ) {n : ℕ} (hp : p.natDegree ≤ n)
    (M : Matrix (Fin 2) (Fin 2) R) :
    p.homogSubst (m + n) M = (C (M 1 0) * X + C (M 1 1)) ^ m * p.homogSubst n M := by
  have h := mul_homogSubst 1 p (natDegree_one.trans_le m.zero_le) hp M
  rw [one_mul] at h
  rw [h]
  simp [homogSubst_eq_sum, coeff_one]

/-- Substitution distributes over a finite product at the sum of formal degrees bounding the
factors. -/
theorem prod_homogSubst {ι : Type*} (s : Finset ι) (p : ι → R[X]) (n : ι → ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ n i) (M : Matrix (Fin 2) (Fin 2) R) :
    (∏ i ∈ s, p i).homogSubst (∑ i ∈ s, n i) M = ∏ i ∈ s, (p i).homogSubst (n i) M := by
  simp only [homogSubst, homogenize_finsetProd h, map_prod]

/-- Substitution at formal degree `2 * n` sends the square of a polynomial of degree at most `n`
to the square of its substitution at formal degree `n`. -/
theorem sq_homogSubst (p : R[X]) {n : ℕ} (hp : p.natDegree ≤ n) (M : Matrix (Fin 2) (Fin 2) R) :
    (p ^ 2).homogSubst (2 * n) M = p.homogSubst n M ^ 2 := by
  rw [sq, sq, two_mul, mul_homogSubst p p hp hp]

/-- Substitution at formal degree `k * n` sends the `k`-th power of a polynomial of degree at
most `n` to the `k`-th power of its substitution at formal degree `n`. -/
theorem pow_homogSubst (p : R[X]) {n : ℕ} (hp : p.natDegree ≤ n) (k : ℕ)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (p ^ k).homogSubst (k * n) M = p.homogSubst n M ^ k := by
  induction k with
  | zero => simp [homogSubst, homogenize_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul,
      mul_homogSubst _ _ (natDegree_pow_le.trans (Nat.mul_le_mul_left k hp)) hp, ih]

/-- Homogeneous substitution commutes with finite sums of input polynomials. -/
@[simp]
theorem sum_homogSubst {ι : Type*} (s : Finset ι) (p : ι → R[X]) (n : ℕ)
    (M : Matrix (Fin 2) (Fin 2) R) :
    (∑ i ∈ s, p i).homogSubst n M = ∑ i ∈ s, (p i).homogSubst n M := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp [ih]

/-- Homogeneous substitution commutes with a map of coefficient semirings. -/
@[simp]
theorem map_homogSubst {S : Type*} [CommSemiring S] (φ : R →+* S)
    (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    (p.homogSubst n M).map φ = (p.map φ).homogSubst n (M.map φ) := by
  simp only [homogSubst, ← MvPolynomial.aeval_X_one_map, MvPolynomial.map_linearSubst,
    homogenize_map]

/-- The anti-diagonal matrix acts on polynomials of degree at most the formal degree `n` as
reflection at `n`: it exchanges the two homogeneous variables. -/
theorem homogSubst_eq_reflect {p : R[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    p.homogSubst n !![0, 1; 1, 0] = p.reflect n := by
  conv_rhs => rw [← homogSubst_one _ (natDegree_reflect_le.trans (max_le le_rfl hp))]
  rw [homogSubst_eq_aeval, homogSubst_eq_aeval, aeval_homogenize_reflect]
  simp

/-- Exchanging the columns of the matrix reflects the output at the formal degree:
`∑ pₖ (b X + a)ᵏ (d X + c)ⁿ⁻ᵏ` is `Xⁿ` times `∑ pₖ (a X + b)ᵏ (c X + d)ⁿ⁻ᵏ` at `1 / X`. -/
theorem reflect_homogSubst (p : R[X]) (n : ℕ) (a b c d : R) :
    (p.homogSubst n !![a, b; c, d]).reflect n = p.homogSubst n !![b, a; d, c] := by
  rw [← homogSubst_eq_reflect (natDegree_homogSubst_le p n _), ← homogSubst_mul_matrix]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Evaluating the homogeneous substitution of `p` of degree at most `n` at `x` in an `R`-algebra
`A` where `M₀₀ x + M₀₁ = (M₁₀ x + M₁₁) * y` gives `(M₁₀ x + M₁₁) ^ n * aeval y p`. -/
theorem aeval_homogSubst_of_eq_mul {A : Type*} [Semiring A] [Algebra R A]
    {p : R[X]} {n : ℕ} (hp : p.natDegree ≤ n) (M : Matrix (Fin 2) (Fin 2) R) {x y : A}
    (hxy : algebraMap R A (M 0 0) * x + algebraMap R A (M 0 1) =
      (algebraMap R A (M 1 0) * x + algebraMap R A (M 1 1)) * y) :
    aeval x (p.homogSubst n M) =
      (algebraMap R A (M 1 0) * x + algebraMap R A (M 1 1)) ^ n * aeval y p := by
  set d : A := algebraMap R A (M 1 0) * x + algebraMap R A (M 1 1)
  have hcomm : Commute d (d * y) := by
    have h := (Commute.all (C (M 1 0) * X + C (M 1 1)) (C (M 0 0) * X + C (M 0 1))).map
      (aeval (R := R) x)
    simpa only [map_add, map_mul, aeval_C, aeval_X, hxy] using h
  have hpow : ∀ k, (d * y) ^ k = d ^ k * y ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ih, ← mul_assoc, (hcomm.pow_left k).symm.eq, ← mul_assoc (d ^ k),
        ← pow_succ, mul_assoc, ← pow_succ']
  rw [homogSubst_eq_sum, map_sum, aeval_def,
    eval₂_eq_sum_range' (algebraMap R A) (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [map_mul, map_pow, map_add, aeval_C, aeval_X, hxy]
  rw [(hcomm.pow_pow (n - k) k).symm.eq, hpow k,
    ← mul_assoc (d ^ (n - k)), ← pow_add,
    Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)),
    ← mul_assoc, Algebra.commutes (p.coeff k) (d ^ n), mul_assoc]

/-- Evaluating the homogeneous substitution of `p` of degree at most `n` at `x` in an `R`-algebra
`A` where `M₁₀ x + M₁₁` is a unit gives
`(M₁₀ x + M₁₁) ^ n * aeval ((M₀₀ x + M₀₁) * Ring.inverse (M₁₀ x + M₁₁)) p`. -/
theorem aeval_homogSubst {A : Type*} [Semiring A] [Algebra R A]
    {p : R[X]} {n : ℕ} (hp : p.natDegree ≤ n) (M : Matrix (Fin 2) (Fin 2) R) {x : A}
    (hx : IsUnit (algebraMap R A (M 1 0) * x + algebraMap R A (M 1 1))) :
    aeval x (p.homogSubst n M) =
      (algebraMap R A (M 1 0) * x + algebraMap R A (M 1 1)) ^ n *
        aeval ((algebraMap R A (M 0 0) * x + algebraMap R A (M 0 1)) *
          Ring.inverse (algebraMap R A (M 1 0) * x + algebraMap R A (M 1 1))) p := by
  set num : A := algebraMap R A (M 0 0) * x + algebraMap R A (M 0 1)
  set den : A := algebraMap R A (M 1 0) * x + algebraMap R A (M 1 1)
  have hcomm_nd : Commute den num := by
    have h := (Commute.all (C (M 1 0) * X + C (M 1 1)) (C (M 0 0) * X + C (M 0 1))).map
      (aeval (R := R) x)
    simpa only [map_add, map_mul, aeval_C, aeval_X] using h
  refine aeval_homogSubst_of_eq_mul hp M ?_
  rw [← mul_assoc, hcomm_nd.eq, mul_assoc, Ring.mul_inverse_cancel _ hx, mul_one]

/-- Evaluating `p.homogSubst n M` at `x` in a commutative `R`-algebra `A` is evaluating the
degree-`n` homogenization of `p` at `(M₀₀ x + M₀₁, M₁₀ x + M₁₁)`. -/
theorem aeval_homogSubst_eq_aeval_homogenize {A : Type*} [CommSemiring A] [Algebra R A]
    (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) (x : A) :
    aeval x (p.homogSubst n M) =
      MvPolynomial.aeval
        ![algebraMap R A (M 0 0) * x + algebraMap R A (M 0 1),
          algebraMap R A (M 1 0) * x + algebraMap R A (M 1 1)]
        (p.homogenize n) := by
  rw [homogSubst_eq_aeval, MvPolynomial.comp_aeval_apply]
  have h := Matrix.comp_vec2 (aeval (R := R) x)
    (C (M 0 0) * X + C (M 0 1)) (C (M 1 0) * X + C (M 1 1))
  simp only [Function.comp_def, map_add, map_mul, aeval_C, aeval_X] at h
  rw [h]

/-- Evaluating `p.homogSubst n M` at `x : R` is evaluating the degree-`n` homogenization of `p`
at `(M₀₀ x + M₀₁, M₁₀ x + M₁₁)`. -/
theorem eval_homogSubst_eq_eval_homogenize (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R)
    (x : R) :
    (p.homogSubst n M).eval x =
      MvPolynomial.eval ![M 0 0 * x + M 0 1, M 1 0 * x + M 1 1] (p.homogenize n) := by
  simpa [MvPolynomial.aeval_eq_eval] using
    aeval_homogSubst_eq_aeval_homogenize (A := R) p n M x

/-- At a point `x` in an `R`-algebra `A` where the second linear form `M₁₀ x + M₁₁` vanishes,
evaluating `p.homogSubst n M` at `x` gives `algebraMap R A (p.coeff n) * (M₀₀ x + M₀₁) ^ n`:
only the degree-`n` coefficient survives. -/
theorem aeval_homogSubst_of_eq_zero {A : Type*} [Semiring A] [Algebra R A]
    (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) {x : A}
    (hx : algebraMap R A (M 1 0) * x + algebraMap R A (M 1 1) = 0) :
    aeval x (p.homogSubst n M) =
      algebraMap R A (p.coeff n) * (algebraMap R A (M 0 0) * x + algebraMap R A (M 0 1)) ^ n := by
  rw [homogSubst_eq_sum, map_sum, Finset.sum_eq_single n]
  · simp
  · intro k hk hne
    have hlt : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne
    simp [hx, zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · simp

/-- At a point `x : R` where the second linear form `M₁₀ x + M₁₁` vanishes, evaluating
`p.homogSubst n M` at `x` gives `p.coeff n * (M₀₀ x + M₀₁) ^ n`: only the degree-`n`
coefficient survives. -/
theorem eval_homogSubst_of_eq_zero (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R)
    {x : R} (hx : M 1 0 * x + M 1 1 = 0) :
    (p.homogSubst n M).eval x = p.coeff n * (M 0 0 * x + M 0 1) ^ n := by
  simpa using aeval_homogSubst_of_eq_zero (A := R) p n M hx

section CommRing

variable {R : Type*} [CommRing R]

/-- Homogeneous substitution commutes with negation of the input polynomial. -/
@[simp]
theorem neg_homogSubst (p : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    (-p).homogSubst n M = -p.homogSubst n M := by
  simp [homogSubst, homogenize_neg]

/-- Homogeneous substitution is compatible with subtraction of input polynomials. -/
@[simp]
theorem sub_homogSubst (p q : R[X]) (n : ℕ) (M : Matrix (Fin 2) (Fin 2) R) :
    (p - q).homogSubst n M = p.homogSubst n M - q.homogSubst n M := by
  simp [sub_eq_add_neg]

/-- **Adjugate identity for homogenized linear substitution.** For `natDegree p ≤ n`, substituting
`a X + b` and `c X + d` into `p.homogenize n`, homogenizing again in degree `n`, and substituting
the adjugate forms `d X - b` and `-c X + a` scales `p` by `(a * d - b * c) ^ n`. -/
theorem aeval_adjugate_homogenize_aeval_linear {p : R[X]} {n : ℕ} (hn : p.natDegree ≤ n)
    (a b c d : R) :
    MvPolynomial.aeval ![C d * X - C b, C (-c) * X + C a]
      ((MvPolynomial.aeval ![C a * X + C b, C c * X + C d] (p.homogenize n)).homogenize n) =
      (a * d - b * c) ^ n • p := by
  have h := (homogSubst_mul_matrix p n !![a, b; c, d]
    (Matrix.adjugate !![a, b; c, d])).symm
  rw [Matrix.mul_adjugate, homogSubst_smul_matrix, homogSubst_one p hn] at h
  simpa [homogSubst_eq_aeval, Matrix.adjugate_fin_two_of, Matrix.det_fin_two_of,
    sub_eq_add_neg] using h

/-- Substituting linear polynomials `a X + b` and `c X + d` of nonzero determinant `a * d - b * c`
into the degree-`n` homogenization of a nonzero polynomial `p` of degree at most `n` over a
commutative ring without zero divisors yields a nonzero polynomial. -/
theorem aeval_linear_homogenize_ne_zero [NoZeroDivisors R] {p : R[X]} (hp : p ≠ 0) {n : ℕ}
    (hn : p.natDegree ≤ n) {a b c d : R} (hdet : a * d - b * c ≠ 0) :
    MvPolynomial.aeval ![C a * X + C b, C c * X + C d] (p.homogenize n) ≠ 0 := by
  intro h0
  have h := aeval_adjugate_homogenize_aeval_linear hn a b c d
  rw [h0, homogenize_zero, map_zero, smul_eq_C_mul] at h
  exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero n hdet)) hp h.symm

/-- Substituting along `M` in degree one sends `X - r` to the affine form
`(M₀₀ - r M₁₀) X + (M₀₁ - r M₁₁)`. -/
theorem X_sub_C_homogSubst (r : R) (M : Matrix (Fin 2) (Fin 2) R) :
    (X - C r).homogSubst 1 M = C (M 0 0 - r * M 1 0) * X + C (M 0 1 - r * M 1 1) := by
  rw [homogSubst_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_sub, coeff_X_zero, coeff_C_zero,
    coeff_X_one, coeff_C_succ, C_sub, C_mul, map_zero, map_one]
  ring

/-- Over a commutative ring without zero divisors, substitution along a matrix of nonzero
determinant sends a polynomial of degree at most the formal degree to zero only if the polynomial
is zero. -/
theorem homogSubst_eq_zero_iff [NoZeroDivisors R] {p : R[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    {M : Matrix (Fin 2) (Fin 2) R} (hM : M.det ≠ 0) :
    p.homogSubst n M = 0 ↔ p = 0 := by
  refine ⟨fun h => by_contra fun hp0 => ?_, fun h => by simp [h]⟩
  rw [homogSubst_eq_aeval] at h
  exact aeval_linear_homogenize_ne_zero hp0 hp (by rwa [Matrix.det_fin_two] at hM) h

/-- Substitution along `M` at the degree of `(X - r) g` sends `(X - r) g` to the affine form
`(M₀₀ - r M₁₀) X + (M₀₁ - r M₁₁)` times the substitution of `g` at the degree of `g`. -/
theorem X_sub_C_mul_homogSubst (g : R[X]) (r : R) (M : Matrix (Fin 2) (Fin 2) R) :
    ((X - C r) * g).homogSubst ((X - C r) * g).natDegree M =
      (C (M 0 0 - r * M 1 0) * X + C (M 0 1 - r * M 1 1)) * g.homogSubst g.natDegree M := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have : Nontrivial R := nontrivial_iff.mp ⟨⟨g, 0, hg⟩⟩
  rw [(monic_X_sub_C r).natDegree_mul' hg, natDegree_X_sub_C,
    mul_homogSubst _ _ (natDegree_X_sub_C r).le le_rfl, X_sub_C_homogSubst]

end CommRing

/-- **The Cayley substitution.** Substitution along `!![1, 1; 1, -1]` gives, at a point `x ≠ 1` of a
field, `(x - 1) ^ n p((x + 1) / (x - 1))` for a polynomial `p` of degree at most `n`. -/
theorem aeval_homogSubst_cayley {R K : Type*} [CommRing R] [Field K] [Algebra R K] {p : R[X]}
    {n : ℕ} (hp : p.natDegree ≤ n) {x : K} (hx : x ≠ 1) :
    aeval x (p.homogSubst n !![1, 1; 1, -1]) =
      (x - 1) ^ n * aeval ((x + 1) / (x - 1)) p := by
  have hx' : x - 1 ≠ 0 := sub_ne_zero.2 hx
  simpa [sub_eq_add_neg] using aeval_homogSubst_of_eq_mul hp !![1, 1; 1, -1] (x := x)
    (y := (x + 1) / (x - 1)) (by simp [← sub_eq_add_neg, mul_div_cancel₀ _ hx'])

/-- The Cayley substitution, along `!![1, 1; 1, -1]`, has at `1` the value `2 ^ n` times the
coefficient of degree `n`. -/
theorem aeval_one_homogSubst_cayley {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (p : R[X])
    (n : ℕ) :
    aeval (1 : A) (p.homogSubst n !![1, 1; 1, -1]) = algebraMap R A (p.coeff n) * 2 ^ n := by
  rw [aeval_homogSubst_of_eq_zero p n _ (by simp)]
  simp [one_add_one_eq_two]

section Semifield

variable {K : Type*} [Semifield K]

/-- Evaluating the substitution of a polynomial `p` of degree at most `n` at a point `x` where
`M₁₀ x + M₁₁` is nonzero gives `(M₁₀ x + M₁₁) ^ n p((M₀₀ x + M₀₁) / (M₁₀ x + M₁₁))`. When
`M.det ≠ 0`, this says that on polynomials of degree at most `n` substitution is the action of the
Möbius map of `M`. -/
theorem eval_homogSubst {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (M : Matrix (Fin 2) (Fin 2) K) {x : K} (hx : M 1 0 * x + M 1 1 ≠ 0) :
    (p.homogSubst n M).eval x =
      (M 1 0 * x + M 1 1) ^ n * p.eval ((M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1)) := by
  simpa [div_eq_mul_inv, Ring.inverse_eq_inv'] using aeval_homogSubst (A := K) hp M hx.isUnit

end Semifield

end Polynomial
