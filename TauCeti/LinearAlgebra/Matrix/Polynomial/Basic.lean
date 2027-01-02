/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fintype.Order
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut

/-!
# Coefficients and determinants of polynomial matrices

Let `A` be a square matrix with polynomial entries whose `j`-th column has degree at most `e j`.
Every term of the Leibniz expansion of `det A` then has degree at most `∑ j, e j`, so `det A` does
too, and its coefficient in that degree is the determinant of the scalar matrix of
top coefficients `(A i j).coeff (e j)`. This is the standard way to show that a determinant of
polynomials is nonzero, by exhibiting a nonsingular matrix of leading coefficients.

Under the same column bounds, reflecting `det A` at `∑ j, e j`, that is, reading it in the
reciprocal variable `X ^ (∑ j, e j) * det A (1 / X)`, gives the determinant of the matrix whose
`j`-th column is reflected at `e j` (`Matrix.reflect_det_sum_eq_of_natDegree_le`). For instance,
when all entries have degree at most one, `det (X • Bᵀ + B)` is its own reflection at the
dimension, being the determinant of the transpose (`Matrix.reflect_det_X_smul_transpose_add`).

Taking entrywise coefficients commutes with multiplication by constant matrices on either side.
In particular, linear coefficients of matrix-valued curves commute with constant conjugation.
Right multiplication by a pencil `A + X B` sends coefficient `d + 1` to the combination of
coefficients `d + 1` and `d` against `A` and `B` (`Matrix.map_coeff_mul_map_C_add_X_smul`).
The entrywise derivative of the identity matrix vanishes (`Matrix.map_derivative_one`).
The matrices `M X ^ a` with constant `M` multiply as expected
(`Matrix.map_monomial_mul_map_monomial`), and over any ring the linear matrix `1 - νX` is invertible
exactly when `ν` is nilpotent (`Matrix.isUnit_one_sub_map_monomial_one_iff`).

Evaluating a polynomial in a matrix commutes with applying a ring homomorphism to the coefficients
and to the entries (`Matrix.aeval_map`), and with conjugate transposition
(`Matrix.conjTranspose_aeval`), and a rectangular matrix intertwining two square matrices
intertwines every polynomial in them (`Matrix.aeval_mul_eq_mul_aeval`), so annihilating polynomials
pass to matrix retracts (`Matrix.aeval_eq_zero_of_retract`). A polynomial in a diagonal
matrix is the diagonal matrix of its values (`Matrix.aeval_diagonal`). Natural matrix identities
valid at unit parameters extend to all parameters by polynomial specialization
(`Matrix.identity_of_units`).

The bilinear form of a matrix of constants, evaluated at polynomial vectors of degrees at most
`D₁` and `D₂`, has degree at most `D₁ + D₂` (`Matrix.natDegree_toBilin'_map_le`).

## Provenance

`Matrix.aeval_eq_zero_of_retract` is adapted and generalized from
`New.GaloisRep.polyKillsAt_of_retract` in `src/Lib/GaloisRep/Main/LocalConditions.lean` of
`grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), stated
over any `[CommSemiring R]`.
-/

public section

namespace Matrix

open Polynomial

/-- A matrix identity natural under coefficient homomorphisms holds at every parameter if
it holds at every unit of the Laurent polynomial ring. Embed the indeterminate into Laurent
polynomials, where it is a unit, then use injectivity and evaluate back in the original ring. -/
theorem identity_of_units {R : Type u} [CommRing R] {m n : Type*}
    (F G : (S : Type u) → [CommRing S] → S → Matrix m n S)
    (hF : ∀ {S : Type u} [CommRing S] (f : Polynomial R →+* S),
      (F (Polynomial R) X).map f = F S (f X))
    (hG : ∀ {S : Type u} [CommRing S] (f : Polynomial R →+* S),
      (G (Polynomial R) X).map f = G S (f X))
    (hunit : ∀ q : (LaurentPolynomial R)ˣ,
      F _ (q : LaurentPolynomial R) = G _ (q : LaurentPolynomial R))
    (s : R) : F R s = G R s := by
  have hpoly : F (Polynomial R) X = G (Polynomial R) X := by
    apply Matrix.map_injective Polynomial.toLaurent_injective
    obtain ⟨q, hq⟩ := LaurentPolynomial.isUnit_T (R := R) 1
    simpa only [hF Polynomial.toLaurent, hG Polynomial.toLaurent,
      Polynomial.toLaurent_X, ← hq] using hunit q
  have h := congrArg (fun A ↦ A.map (Polynomial.evalRingHom s)) hpoly
  have hX : (Polynomial.evalRingHom s) X = s := Polynomial.eval_X
  rw [hF (Polynomial.evalRingHom s), hG (Polynomial.evalRingHom s), hX] at h
  exact h

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- Evaluating a polynomial in a matrix commutes with applying a ring homomorphism to the
coefficients of the polynomial and to the entries of the matrix. -/
@[simp]
theorem aeval_map {R S : Type*} [CommSemiring R] [CommSemiring S] (A : Matrix n n R)
    (φ : R →+* S) (f : R[X]) :
    aeval (A.map φ) (f.map φ) = (aeval A f).map φ := by
  refine (map_aeval_eq_aeval_map (S := Matrix n n R) (U := Matrix n n S) (φ := φ)
    (ψ := φ.mapMatrix) (RingHom.ext fun r ↦ ?_) f A).symm
  ext i j
  by_cases h : i = j <;> simp [algebraMap_matrix_apply, h]

/-- **Polynomials preserve intertwiners.** If a rectangular matrix `V` intertwines the square
matrices `A` and `B`, that is `A * V = V * B`, then it intertwines every polynomial in them. -/
theorem aeval_mul_eq_mul_aeval {m : Type*} [Fintype m] [DecidableEq m] [CommSemiring R]
    {A : Matrix n n R} {B : Matrix m m R} {V : Matrix n m R} (h : A * V = V * B) (q : R[X]) :
    aeval A q * V = V * aeval B q := by
  have hA (C : Matrix n n R) : C.mulVecLin = toLinAlgEquiv' C :=
    LinearMap.ext fun v ↦ by rw [mulVecLin_apply, toLinAlgEquiv'_apply]
  have hB (C : Matrix m m R) : C.mulVecLin = toLinAlgEquiv' C :=
    LinearMap.ext fun v ↦ by rw [mulVecLin_apply, toLinAlgEquiv'_apply]
  have hAV := congr(mulVecLin $h)
  rw [mulVecLin_mul, mulVecLin_mul, hA, hB] at hAV
  apply toLin'.injective
  rw [toLin'_apply', toLin'_apply', mulVecLin_mul, mulVecLin_mul, hA, hB,
    ← aeval_algHom_apply, ← aeval_algHom_apply]
  exact Module.End.aeval_comp_of_comp_eq hAV q

/-- **Annihilating polynomials pass to matrix retracts.** If `P' * P = 1` and `B * P = P * A`, then
every polynomial annihilating `B` also annihilates `A`. -/
theorem aeval_eq_zero_of_retract {m : Type*} [Fintype m] [DecidableEq m] [CommSemiring R]
    {A : Matrix n n R} {B : Matrix m m R} {P : Matrix m n R} {P' : Matrix n m R}
    (hP : P' * P = 1) (hcomm : B * P = P * A) {q : R[X]} (hq : aeval B q = 0) :
    aeval A q = 0 :=
  mul_right_injective_of_mul_eq_one hP <| by
    dsimp only
    rw [← aeval_mul_eq_mul_aeval hcomm q, hq, Matrix.zero_mul, Matrix.mul_zero]

/-- The conjugate transpose of a polynomial `p` evaluated at a square matrix `A` is the polynomial
with conjugated coefficients evaluated at the conjugate transpose of `A`. -/
@[simp]
theorem conjTranspose_aeval [CommSemiring R] [StarRing R] (A : Matrix n n R) (p : R[X]) :
    (aeval A p)ᴴ = aeval Aᴴ (p.map (starRingEnd R)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, conjTranspose_add, hp, hq, Polynomial.map_add, map_add]
  | monomial k a =>
    simp only [aeval_monomial, Polynomial.map_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, conjTranspose_smul, conjTranspose_pow, starRingEnd_apply]

/-- A polynomial evaluated at a diagonal matrix is the diagonal matrix of its values at the
diagonal entries. -/
@[simp]
theorem aeval_diagonal [CommSemiring R] (d : n → R) (q : R[X]) :
    aeval (diagonal d) q = diagonal fun i ↦ q.eval (d i) := by
  rw [← diagonalAlgHom_apply R, aeval_algHom_apply, aeval_pi_apply, diagonalAlgHom_apply]
  simp only [coe_aeval_eq_eval]

/-- Evaluating a polynomial at a matrix conjugate to `diagonal c` by a unit `k : (Matrix n n R)ˣ`
conjugates `diagonal (z.eval ∘ c)` by `k`. -/
theorem aeval_conj_diagonal [CommSemiring R] {c : n → R} (k : (Matrix n n R)ˣ) (z : R[X]) :
    aeval ((k : Matrix n n R) * diagonal c * (k⁻¹ : (Matrix n n R)ˣ)) z =
      (k : Matrix n n R) * diagonal (fun i : n ↦ z.eval (c i)) * (k⁻¹ : (Matrix n n R)ˣ) := by
  simpa [GeneralLinearGroup.innerAut_apply, aeval_diagonal] using
    aeval_algHom_apply (GeneralLinearGroup.innerAut k).toAlgHom (diagonal c) z

omit [DecidableEq n] in
/-- Taking an entrywise polynomial coefficient commutes with multiplication on the left by a
constant matrix. -/
@[simp]
theorem map_coeff_map_C_mul [Semiring R] {m p : Type*}
    (A : Matrix m n R) (P : Matrix n p R[X])
    (d : ℕ) :
    (A.map C * P).map (fun p ↦ p.coeff d) = A * P.map (fun p ↦ p.coeff d) := by
  ext i j
  simp [Matrix.mul_apply, coeff_C_mul]

omit [DecidableEq n] in
/-- Taking an entrywise polynomial coefficient commutes with multiplication on the right by a
constant matrix. -/
@[simp]
theorem map_coeff_mul_map_C [Semiring R] {m p : Type*}
    (P : Matrix m n R[X]) (A : Matrix n p R)
    (d : ℕ) :
    (P * A.map C).map (fun p ↦ p.coeff d) = P.map (fun p ↦ p.coeff d) * A := by
  ext i j
  simp [Matrix.mul_apply, coeff_mul_C]

omit [DecidableEq n] in
/-- Taking coefficient `d + 1` after right multiplication by the pencil `A + X B`
combines coefficient `d + 1` of the input with `A` and coefficient `d` with `B`. -/
@[simp]
theorem map_coeff_mul_map_C_add_X_smul [Semiring R] {m p : Type*}
    (P : Matrix m n R[X]) (A B : Matrix n p R) (d : ℕ) :
    (P * (A.map C + (X : R[X]) • B.map C)).map (fun p ↦ p.coeff (d + 1)) =
      P.map (fun p ↦ p.coeff (d + 1)) * A + P.map (fun p ↦ p.coeff d) * B := by
  rw [Matrix.mul_add]
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
    coeff_add, finsetSum_coeff, ← mul_assoc, coeff_mul_C, coeff_mul_X]

omit [Fintype n] in
/-- The entrywise derivative of the identity polynomial matrix vanishes. -/
@[simp]
theorem map_derivative_one [Semiring R] : (1 : Matrix n n R[X]).map derivative = 0 := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- The product of the polynomial matrices `M X ^ a` and `N X ^ b` is `(M * N) X ^ (a + b)`. -/
theorem map_monomial_mul_map_monomial {l m p : Type*} [Fintype m] [Semiring R] (M : Matrix l m R)
    (N : Matrix m p R) (a b : ℕ) :
    M.map (monomial a) * N.map (monomial b) = (M * N).map (monomial (a + b)) := by
  ext i j : 1
  simp [Matrix.mul_apply, monomial_mul_monomial]

/-- The powers of the polynomial matrix `ν X ^ d` are `(ν X ^ d) ^ k = ν ^ k X ^ (d * k)`. -/
theorem map_monomial_pow [Semiring R] (ν : Matrix n n R) (d k : ℕ) :
    ν.map (monomial d) ^ k = (ν ^ k).map (monomial (d * k)) := by
  induction k with
  | zero =>
    ext i j : 1
    obtain rfl | hij := eq_or_ne i j
    · simp
    · simp [hij]
  | succ k ih => rw [pow_succ, ih, map_monomial_mul_map_monomial, ← pow_succ, Nat.mul_succ]

/-- The polynomial matrix `ν X ^ d` is nilpotent exactly when `ν` is. -/
@[simp]
theorem isNilpotent_map_monomial_iff [Semiring R] {ν : Matrix n n R} {d : ℕ} :
    IsNilpotent (ν.map (monomial d)) ↔ IsNilpotent ν := by
  refine exists_congr fun k ↦ ?_
  rw [map_monomial_pow, ← Matrix.ext_iff, ← Matrix.ext_iff]
  simp

/-- The linear polynomial matrix `1 - νX` is invertible exactly when `ν` is nilpotent. -/
@[simp]
theorem isUnit_one_sub_map_monomial_one_iff [Ring R] {ν : Matrix n n R} :
    IsUnit (1 - ν.map (monomial 1)) ↔ IsNilpotent ν := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ (isNilpotent_map_monomial_iff.2 h).isUnit_one_sub⟩
  -- The `k`-th coefficient of the inverse is `ν ^ k`, so it vanishes for large `k`.
  let W : Matrix n n R[X] := (u⁻¹ : GL n R[X])
  have hW : W = 1 + ν.map (monomial 1) * W := by
    rw [← sub_eq_iff_eq_add, ← one_sub_mul, ← hu, Units.mul_inv]
  have hone (k : ℕ) : (1 : Matrix n n R[X]).map (fun p ↦ p.coeff k) = if k = 0 then 1 else 0 := by
    ext i j
    obtain rfl | hij := eq_or_ne i j <;> split_ifs <;> simp_all [Polynomial.coeff_one]
  have hcoeff (k : ℕ) : W.map (fun p ↦ p.coeff k) = ν ^ k := by
    induction k with
    | zero =>
      rw [hW, Matrix.map_add _ fun _ _ ↦ Polynomial.coeff_add .., hone]
      ext i j
      simp [Matrix.mul_apply]
    | succ k ih =>
      rw [hW, Matrix.map_add _ fun _ _ ↦ Polynomial.coeff_add .., hone, pow_succ', ← ih]
      ext i j
      simp [Matrix.mul_apply, ← C_mul_X_eq_monomial, mul_assoc]
  obtain ⟨d, hd⟩ := Finite.exists_le fun p : n × n ↦ (W p.1 p.2).natDegree
  refine ⟨d + 1, ?_⟩
  rw [← hcoeff]
  ext i j
  simpa using coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (hd (i, j)))

variable [CommRing R]

/-- If the `j`-th column of a polynomial matrix `A` has degree at most `e j`, then the coefficient
of `det A` in degree `∑ j, e j` is the determinant of the matrix of coefficients of the entries
in the degrees `e j`. -/
theorem coeff_det_sum_eq_of_natDegree_le (A : Matrix n n R[X]) (e : n → ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ e j) :
    A.det.coeff (∑ j, e j) = (of fun i j ↦ (A i j).coeff (e j)).det := by
  simp only [det_apply', finsetSum_coeff, coeff_intCast_mul, of_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [coeff_prod_sum_eq_of_natDegree_le _ _ _ fun j _ ↦ h (σ j) j]

/-- If the `j`-th column of a polynomial matrix `A` has degree at most `e j`, then `det A` has
degree at most `∑ j, e j`. -/
theorem natDegree_det_le_of_natDegree_le (A : Matrix n n R[X]) (e : n → ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ e j) :
    A.det.natDegree ≤ ∑ j, e j := by
  rw [det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ ↦ h (σ j) j)

/-- If the `j`-th column of a polynomial matrix `A` has degree at most `e j`, then the reflection
of `det A` at `∑ j, e j` is the determinant of the matrix whose `j`-th column is reflected at
`e j`. -/
theorem reflect_det_sum_eq_of_natDegree_le (A : Matrix n n R[X]) (e : n → ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ e j) :
    A.det.reflect (∑ j, e j) = (of fun i j ↦ (A i j).reflect (e j)).det := by
  rw [det_apply', det_apply', reflect_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← C_eq_intCast, reflect_C_mul, reflect_prod _ _ _ fun i _ ↦ h (σ i) i, C_eq_intCast]
  simp only [of_apply]

/-- The polynomial `det (X • Sᵀ + S)` is its own reflection at the dimension: reflecting each
entry `X * Sⱼᵢ + Sᵢⱼ` at degree one transposes the matrix. -/
theorem reflect_det_X_smul_transpose_add (S : Matrix n n R) :
    reflect (Fintype.card n) (det ((X : R[X]) • Sᵀ.map C + S.map C)) =
      det ((X : R[X]) • Sᵀ.map C + S.map C) := by
  have hP (i j : n) : ((X : R[X]) • Sᵀ.map C + S.map C) i j = C (S j i) * X + C (S i j) := by
    simp only [Matrix.add_apply, Matrix.smul_apply, transpose_apply, map_apply, smul_eq_mul]
    ring
  have h := reflect_det_sum_eq_of_natDegree_le ((X : R[X]) • Sᵀ.map C + S.map C) (fun _ ↦ 1)
    fun i j ↦ by rw [hP]; compute_degree
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
  rw [h, ← det_transpose]
  congr 1
  ext i j
  simp [hP, reflect_C_mul, add_comm]

/-- A bilinear form with constant coefficients, evaluated at polynomial vectors of degrees at most
`D₁` and `D₂`, has degree at most `D₁ + D₂`. -/
theorem natDegree_toBilin'_map_le {K : Type*} [CommSemiring K] (M : Matrix n n K)
    {x y : n → K[X]} {D₁ D₂ : ℕ}
    (hx : ∀ i, (x i).natDegree ≤ D₁) (hy : ∀ i, (y i).natDegree ≤ D₂) :
    (Matrix.toBilin' (M.map (algebraMap K K[X])) x y).natDegree ≤ D₁ + D₂ := by
  rw [Matrix.toBilin'_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun i _ ↦ natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  refine (natDegree_mul_le).trans (add_le_add ((natDegree_mul_le).trans ?_) (hy j))
  rw [Matrix.map_apply, algebraMap_eq, natDegree_C, add_zero]
  exact hx i

end Matrix
