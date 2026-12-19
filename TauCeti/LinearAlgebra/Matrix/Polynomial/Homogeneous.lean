/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.MulVec.Bijective

/-!
# Homogeneous matrices of polynomials

Let the basis vectors of the free `R[X]`-modules `n → R[X]` and `m → R[X]` carry degrees
`gn j` and `gm i` in a torsion-free additive group `ι`, with `X` lowering degrees by a nonzero
`d : ι`, so that `X ^ k` times the `i`-th basis vector has degree `gm i - k • d`. A matrix
`M : Matrix m n R[X]` is homogeneous of degree zero for these gradings when every term `X ^ k` of
an entry `M i j` satisfies `gm i - k • d = gn j`: it sends each `X ^ l e_j` to a sum of terms
`X ^ (k + l) e_i` of the same degree. Gradings of Floer chain complexes over `𝔽₂[U]` are of this
form, with `U` lowering the Maslov grading by two, and a shift of degree is absorbed into `gn`.

Setting `X = 0` reduces such a matrix to the matrix of its constant coefficients. This file proves
the graded Nakayama lemma for these matrices: a homogeneous matrix acts bijectively exactly when
its reduction does
(`Matrix.bijective_mulVec_iff_bijective_mulVec_map_constantCoeff_of_coeff_ne_zero`).

* **Square matrices.** In the Leibniz expansion of the determinant of a square homogeneous matrix,
  the term of a permutation `σ` has exponents `k` with `k • d = ∑ i, (g (σ i) - g i) = 0`, so it
  is a constant. Hence the determinant is the constant determinant of the reduction
  (`Matrix.det_eq_C_det_map_constantCoeff_of_coeff_ne_zero`), and the matrix is invertible exactly
  when its reduction is (`Matrix.isUnit_iff_isUnit_map_constantCoeff_of_coeff_ne_zero`).
* **Rectangular matrices.** The reduction of `M` only joins basis vectors of equal degrees, so a
  two-sided inverse of it does too, and its constant lift `N` makes `M * N` and `N * M` square
  homogeneous matrices reducing to the identity. These are invertible, so `M` acts bijectively.

Without the grading the statement fails: multiplication by `1 + X` on `R[X]` reduces to the
identity but is not surjective. Over `R⟦X⟧` no grading is needed
(`PowerSeries.bijective_mulVec_iff_bijective_mulVec_map_constantCoeff`).

## Main results

* `Matrix.det_eq_C_det_map_constantCoeff_of_coeff_ne_zero`: a square homogeneous matrix has
  constant determinant, the determinant of its reduction.
* `Matrix.isUnit_iff_isUnit_map_constantCoeff_of_coeff_ne_zero`: a square homogeneous matrix is
  invertible exactly when its reduction is.
* `Matrix.bijective_mulVec_iff_bijective_mulVec_map_constantCoeff_of_coeff_ne_zero`: a
  rectangular homogeneous matrix acts bijectively exactly when its reduction does.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Appendix A (graded modules over `𝔽[U]` and Nakayama's lemma for them).
-/

public section

open Polynomial

namespace Matrix

variable {ι R : Type*} [AddCommGroup ι] [CommRing R] {d : ι}

/-- The terms of a product of polynomials whose factors have terms `X ^ k` only with
`k • d = w a` have exponents `k` with `k • d = ∑ a, w a`. -/
private theorem nsmul_eq_sum_of_coeff_prod_ne_zero {α : Type*} {s : Finset α} {p : α → R[X]}
    {w : α → ι} (hp : ∀ a ∈ s, ∀ k, (p a).coeff k ≠ 0 → k • d = w a) {k : ℕ}
    (hk : (∏ a ∈ s, p a).coeff k ≠ 0) : k • d = ∑ a ∈ s, w a := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    obtain rfl : k = 0 := by
      by_contra h
      exact hk (by simp [coeff_one, h])
    rw [Finset.sum_empty, zero_nsmul]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, coeff_mul] at hk
    obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [Finset.mem_antidiagonal] at hij
    rw [Finset.sum_insert ha, ← hij, add_nsmul,
      hp a (Finset.mem_insert_self a s) i (left_ne_zero_of_mul hne),
      ih (fun b hb => hp b (Finset.mem_insert_of_mem hb)) (right_ne_zero_of_mul hne)]

variable [IsAddTorsionFree ι]

/-- **A square homogeneous matrix of polynomials has constant determinant.** If every term `X ^ k`
of an entry `M i j` satisfies `g i = g j + k • d`, with `d ≠ 0`, then the determinant of `M` is the
constant determinant of its matrix of constant coefficients. -/
theorem det_eq_C_det_map_constantCoeff_of_coeff_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (hd : d ≠ 0) (g : n → ι) {M : Matrix n n R[X]}
    (hM : ∀ i j k, (M i j).coeff k ≠ 0 → g i = g j + k • d) :
    M.det = C (M.map constantCoeff).det := by
  -- Each term `∏ i, M (σ i) i` of the Leibniz expansion has exponents `k` with
  -- `k • d = ∑ i, (g (σ i) - g i) = 0`, so it is constant.
  have h0 : M.det.natDegree ≤ 0 := by
    rw [det_apply']
    refine natDegree_sum_le_of_forall_le _ _ fun σ _ => natDegree_mul_le.trans ?_
    rw [natDegree_intCast, zero_add, natDegree_le_iff_coeff_eq_zero]
    intro k hk
    by_contra hne
    have h := nsmul_eq_sum_of_coeff_prod_ne_zero (w := fun i => g (σ i) - g i)
      (fun i _ l hl => by rw [hM _ _ l hl]; abel) hne
    rw [Finset.sum_sub_distrib, Equiv.sum_comp, sub_self,
      nsmul_eq_zero_iff_left hd] at h
    exact (Nat.pos_iff_ne_zero.mp (by simpa using hk)) h
  rw [eq_C_of_natDegree_le_zero h0, ← constantCoeff_apply, RingHom.map_det,
    RingHom.mapMatrix_apply]

/-- **A square homogeneous matrix of polynomials is invertible exactly when its matrix of constant
coefficients is.** -/
theorem isUnit_iff_isUnit_map_constantCoeff_of_coeff_ne_zero {n : Type*} [Fintype n]
    [DecidableEq n] (hd : d ≠ 0) (g : n → ι) {M : Matrix n n R[X]}
    (hM : ∀ i j k, (M i j).coeff k ≠ 0 → g i = g j + k • d) :
    IsUnit M ↔ IsUnit (M.map constantCoeff) := by
  rw [isUnit_iff_isUnit_det, det_eq_C_det_map_constantCoeff_of_coeff_ne_zero hd g hM, isUnit_C,
    ← isUnit_iff_isUnit_det]

omit [AddCommGroup ι] [IsAddTorsionFree ι] in
/-- The reduction of a homogeneous matrix only joins basis vectors of equal degrees, and so does
every two-sided inverse of it. -/
private theorem eq_of_mul_eq_one_of_mul_eq_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {gm : m → ι} {gn : n → ι} {A : Matrix m n R}
    (hA : ∀ i j, A i j ≠ 0 → gm i = gn j) {N : Matrix n m R} (hAN : A * N = 1)
    (hNA : N * A = 1) {j : n} {i : m} (hN : N j i ≠ 0) : gn j = gm i := by
  classical
  -- The truncation `T` of `N` to the entries joining equal degrees is again a right inverse of
  -- `A`, so it is `N`.
  set T : Matrix n m R := of fun j i => if gn j = gm i then N j i else 0 with hT
  have hAT : A * T = 1 := by
    ext i i'
    have hterm : ∀ j, A i j * T j i' = if gm i = gm i' then A i j * N j i' else 0 := by
      intro j
      by_cases hij : A i j = 0
      · simp [hij]
      · simp [hT, hA i j hij]
    rw [Matrix.mul_apply, Finset.sum_congr rfl fun j _ => hterm j]
    split_ifs with h
    · rw [← Matrix.mul_apply, hAN]
    · rw [Finset.sum_const_zero, one_apply_ne fun hii' => h (congrArg gm hii')]
  have hTN : T = N := by rw [← Matrix.one_mul T, ← hNA, Matrix.mul_assoc, hAT, Matrix.mul_one]
  have hTji : T j i ≠ 0 := by rwa [hTN]
  by_contra hne
  exact hTji (by simp [hT, hne])

/-- **Graded Nakayama lemma for matrices of polynomials.** Let `M` be a matrix of polynomials
which is homogeneous: every term `X ^ k` of an entry `M i j` satisfies `gm i = gn j + k • d`, with
`d ≠ 0`. Then `M` acts bijectively on vectors exactly when its matrix of constant coefficients
does. -/
theorem bijective_mulVec_iff_bijective_mulVec_map_constantCoeff_of_coeff_ne_zero {m n : Type*}
    [Finite m] [Fintype n] (hd : d ≠ 0) (gm : m → ι) (gn : n → ι) {M : Matrix m n R[X]}
    (hM : ∀ i j k, (M i j).coeff k ≠ 0 → gm i = gn j + k • d) :
    Function.Bijective M.mulVec ↔ Function.Bijective (M.map constantCoeff).mulVec := by
  classical
  cases nonempty_fintype m
  refine ⟨bijective_mulVec_map constantCoeff, fun h => ?_⟩
  obtain ⟨N, hMN, hNM⟩ := bijective_mulVec_iff_exists_mul_eq_one_and_mul_eq_one.mp h
  have hM₀ : ∀ i j, (M.map constantCoeff) i j ≠ 0 → gm i = gn j := fun i j hij => by
    simpa using hM i j 0 (by simpa [constantCoeff_apply] using hij)
  have hN := fun j i => eq_of_mul_eq_one_of_mul_eq_one hM₀ hMN hNM (j := j) (i := i)
  have hNC : (N.map C).map constantCoeff = N := by
    ext j i
    simp
  -- The products of `M` with the constant lift of `N` are square homogeneous matrices reducing
  -- to the identity.
  refine bijective_mulVec_of_isUnit_mul_of_isUnit_mul (N := N.map C) ?_ ?_
  · rw [isUnit_iff_isUnit_map_constantCoeff_of_coeff_ne_zero hd gm, Matrix.map_mul, hNC, hMN]
    · exact isUnit_one
    intro i i' k hk
    rw [Matrix.mul_apply, finsetSum_coeff] at hk
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [Matrix.map_apply, coeff_mul_C] at hj
    rw [hM i j k (left_ne_zero_of_mul hj), hN j i' (right_ne_zero_of_mul hj)]
  · rw [isUnit_iff_isUnit_map_constantCoeff_of_coeff_ne_zero hd gn, Matrix.map_mul, hNC, hNM]
    · exact isUnit_one
    intro j j' k hk
    rw [Matrix.mul_apply, finsetSum_coeff] at hk
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [Matrix.map_apply, coeff_C_mul] at hi
    rw [hN j i (left_ne_zero_of_mul hi), hM i j' k (right_ne_zero_of_mul hi)]

end Matrix
