/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.ComputeDegree
import TauCeti.Algebra.Polynomial.BigOperators
import TauCeti.Algebra.Polynomial.Reverse
import TauCeti.LinearAlgebra.End.Aeval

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

Evaluating a polynomial in a matrix commutes with applying a ring homomorphism to the coefficients
and to the entries (`Matrix.aeval_map`), and with conjugate transposition
(`Matrix.conjTranspose_aeval`), and a rectangular matrix intertwining two square matrices
intertwines every polynomial in them (`Matrix.aeval_mul_eq_mul_aeval`). A polynomial in a diagonal
matrix is the diagonal matrix of its values (`Matrix.aeval_diagonal`). Natural matrix identities
valid at unit parameters extend to all parameters by polynomial specialization
(`Matrix.identity_of_units`). Finally, if strictly more than `k` polynomials in a family have
degree below `k`, then the corresponding evaluation matrix is singular
(`Matrix.det_of_eval_eq_zero_of_natDegree_lt`).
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
  have hA (C : Matrix n n R) : toLin' C = toLinAlgEquiv' C :=
    LinearMap.ext fun v ↦ by rw [toLin'_apply, toLinAlgEquiv'_apply]
  have hB (C : Matrix m m R) : toLin' C = toLinAlgEquiv' C :=
    LinearMap.ext fun v ↦ by rw [toLin'_apply, toLinAlgEquiv'_apply]
  have hAV := congr(toLin' $h)
  rw [toLin'_mul, toLin'_mul, hA, hB] at hAV
  apply toLin'.injective
  rw [toLin'_mul, toLin'_mul, hA, hB, ← aeval_algHom_apply, ← aeval_algHom_apply]
  exact Module.End.aeval_comp_of_comp_eq hAV q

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
  let ρ : R[X] →+ R[X] := ⟨⟨reflect (∑ j, e j), reflect_zero⟩, fun f g ↦ reflect_add f g _⟩
  have hsum := map_sum ρ (fun σ : Equiv.Perm n ↦ ((Equiv.Perm.sign σ : ℤ) : R[X]) *
    ∏ i, A (σ i) i) Finset.univ
  simp only [ρ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hsum
  rw [det_apply', det_apply', hsum]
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

private theorem det_of_eval_eq_zero_of_natDegree_lt_of_field {K ι : Type*} [Field K]
    [Fintype ι] [DecidableEq ι] (α : ι → K) (Q : ι → K[X]) {k : ℕ}
    (hk : k < (Finset.univ.filter fun i ↦ (Q i).natDegree < k).card) :
    (of fun i j ↦ (Q i).eval (α j)).det = 0 := by
  classical
  by_contra hdet
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  set S : Finset ι := Finset.univ.filter fun i ↦ (Q i).natDegree < k
  let V : Submodule K (ι → K) :=
    Submodule.span K (Set.range fun d : Fin k ↦ fun j ↦ α j ^ (d : ℕ))
  have hmem : ∀ i : S, (of fun i j ↦ (Q i).eval (α j)).row i ∈ V := by
    intro ⟨i, hi⟩
    have hdeg : (Q i).natDegree < k := (Finset.mem_filter.1 hi).2
    have hrow : (of fun i j ↦ (Q i).eval (α j)).row i =
        ∑ d : Fin k, (Q i).coeff d • (fun j ↦ α j ^ (d : ℕ)) := by
      ext j
      simp only [row_apply, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
    rw [hrow]
    exact Submodule.sum_mem V fun d _ ↦ Submodule.smul_mem V _
      (Submodule.subset_span (Set.mem_range_self d))
  have hliS : LinearIndependent K (fun i : S ↦ (⟨_, hmem i⟩ : V)) :=
    (LinearMap.linearIndependent_iff V.subtype V.ker_subtype).1
      (hli.comp (Subtype.val : S → ι) Subtype.val_injective)
  have hrank : Module.finrank K V ≤ k := by
    refine (finrank_span_le_card _).trans ?_
    simpa [Set.toFinset_range] using
      (Finset.card_image_le (f := fun d : Fin k ↦ fun j ↦ α j ^ (d : ℕ))
        (s := Finset.univ)).trans (by simp)
  have hcard : S.card ≤ Module.finrank K V := by
    simpa [Fintype.card_coe] using hliS.fintype_card_le_finrank
  omega

/-- If strictly more than `k` polynomials in a family `Q : ι → R[X]` over a commutative ring `R`
have degree strictly less than `k`, then the evaluation matrix `(Q i).eval (α j)` has zero
determinant. -/
theorem det_of_eval_eq_zero_of_natDegree_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → R) (Q : ι → R[X]) {k : ℕ}
    (hk : k < (Finset.univ.filter fun i ↦ (Q i).natDegree < k).card) :
    (of fun i j ↦ (Q i).eval (α j)).det = 0 := by
  let σ := ι ⊕ Σ i : ι, Fin ((Q i).natDegree + 1)
  let F := FractionRing (MvPolynomial σ ℤ)
  let ιF : MvPolynomial σ ℤ →+* F := algebraMap (MvPolynomial σ ℤ) F
  let αA : ι → MvPolynomial σ ℤ := fun j ↦ MvPolynomial.X (Sum.inl j)
  let QA : ι → (MvPolynomial σ ℤ)[X] := fun i ↦
    ∑ d : Fin ((Q i).natDegree + 1), C (MvPolynomial.X (Sum.inr ⟨i, d⟩)) * X ^ (d : ℕ)
  have hdegA : ∀ i, (QA i).natDegree ≤ (Q i).natDegree := fun i ↦
    (natDegree_sum_le _ _).trans (Finset.sup_le fun d _ ↦
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 d.isLt))
  have hkF : k < (Finset.univ.filter fun i ↦ ((QA i).map ιF).natDegree < k).card :=
    hk.trans_le (Finset.card_le_card fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (natDegree_map_le.trans (hdegA i)).trans_lt (Finset.mem_filter.1 hi).2⟩)
  have hzeroF : (of fun i j ↦ ((QA i).map ιF).eval (ιF (αA j))).det = 0 :=
    det_of_eval_eq_zero_of_natDegree_lt_of_field (fun j ↦ ιF (αA j)) (fun i ↦ (QA i).map ιF) hkF
  have hmapF : (of fun i j ↦ ((QA i).map ιF).eval (ιF (αA j))) =
      ιF.mapMatrix (of fun i j ↦ (QA i).eval (αA j)) := by
    ext i j; simp
  rw [hmapF, ← RingHom.map_det] at hzeroF
  have hzeroA : (of fun i j ↦ (QA i).eval (αA j)).det = 0 :=
    IsFractionRing.injective (MvPolynomial σ ℤ) F (by rwa [map_zero])
  let ev : MvPolynomial σ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun
    | Sum.inl j => α j
    | Sum.inr ⟨i, d⟩ => (Q i).coeff d
  have hzeroR := congrArg ev hzeroA
  rw [RingHom.map_det, map_zero] at hzeroR
  convert hzeroR using 2
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, of_apply, ← eval_map_apply]
  have hQi : (QA i).map ev = Q i := by
    simp only [QA, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, ev,
      MvPolynomial.eval₂Hom_X']
    rw [Fin.sum_univ_eq_sum_range (fun d ↦ C ((Q i).coeff d) * X ^ d)]
    simp_rw [C_mul_X_pow_eq_monomial]
    exact (as_sum_range' (Q i) _ (Nat.lt_succ_self _)).symm
  have hαj : ev (αA j) = α j := by simp [αA, ev]
  rw [hQi, hαj]

end Matrix
