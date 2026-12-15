/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Hankel
public import TauCeti.LinearAlgebra.Matrix.Signature
import TauCeti.GroupTheory.Perm.Inversion
import TauCeti.LinearAlgebra.Pi.Coordinates
import TauCeti.LinearAlgebra.QuadraticForm.Matrix

/-!
# Antitriangular matrices: determinant and inertia

A square matrix `A` indexed by `Fin n` is *antitriangular* when its entries strictly below the
antidiagonal vanish: `A i j = 0` whenever `n ≤ i + j`. Reversing the order of its columns makes
it upper triangular, so its determinant is `(-1) ^ (n choose 2)` times the product of its
antidiagonal entries `A i (n - 1 - i)`.

When moreover every antidiagonal entry is the same nonzero element `c` of a linearly ordered
field, the quadratic form `x ↦ xᵀ A x` has inertia indices determined by `n` and the sign of `c`
alone, whatever the entries above the antidiagonal are: for `c > 0` the positive index is
`n - ⌊n / 2⌋` and the negative index is `⌊n / 2⌋`. Hence the signature of `A` is `0` when `n` is
even and `sign c` when `n` is odd (Basu–Pollack–Roy, Lemma 9.5). The proof is by inertia
bounds: the form is nondegenerate, it vanishes on the vectors supported on the last `⌊n / 2⌋`
coordinates, and for `c > 0` it is nonnegative on the vectors supported on the last
`n - ⌊n / 2⌋` coordinates.

The main instance is the Hankel matrix `(q_{i+j+1})_{i,j<d}` of a polynomial `q` of degree `d`,
the matrix of the Bézoutian `(q(X) - q(Y)) / (X - Y)` of `q` and `1`. It is the block that the
Euclidean step adds to a Bézout matrix, and its signature is `sign (lc q)` for odd `d` and `0`
for even `d`.

## Main results

* `Matrix.det_of_antitriangular`: the determinant of an antitriangular matrix.
* `Matrix.sigPos_toQuadraticForm'_of_antitriangular` and
  `Matrix.sigNeg_toQuadraticForm'_of_antitriangular`: the indices of inertia of an antitriangular
  matrix with constant positive antidiagonal.
* `Matrix.signature_of_antitriangular`: its signature for a constant nonzero antidiagonal.
* `TauCeti.signature_hankelMatrix_coeff_succ`: the signature of the Hankel matrix
  `(q_{i+j+1})_{i,j<deg q}` of a polynomial `q`.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer
  (2006), Lemma 9.5.
-/

public section

open Finset QuadraticMap

namespace Matrix

section Determinant

variable {R : Type*} [CommRing R] {n : ℕ}

/-- **The determinant of an antitriangular matrix.** If the entries of `M` strictly below the
antidiagonal vanish, then `det M` is `(-1) ^ (n choose 2)` times the product of the antidiagonal
entries `M i (n - 1 - i)`. -/
theorem det_of_antitriangular {M : Matrix (Fin n) (Fin n) R}
    (hM : ∀ i j : Fin n, n ≤ (i : ℕ) + j → M i j = 0) :
    M.det = (-1) ^ n.choose 2 * ∏ i, M i i.rev := by
  -- Reversing the columns gives an upper triangular matrix with diagonal `M i i.rev`.
  have htri : (M.submatrix id Fin.revPerm).IsUpperTriangular := by
    intro i j hij
    simp only [submatrix_apply, id_eq, Fin.revPerm_apply]
    rw [id_eq, id_eq, Fin.lt_def] at hij
    exact hM _ _ (by simp only [Fin.val_rev]; omega)
  have h := det_permute' Fin.revPerm M
  rw [det_of_isUpperTriangular htri, Fin.sign_revPerm] at h
  simp only [submatrix_apply, id_eq, Fin.revPerm_apply] at h
  push_cast at h
  rw [h, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

end Determinant

section Inertia

variable {𝕜 : Type*} [Field 𝕜] {n : ℕ}

/-- A vector in the kernel of the restriction to the first `k` coordinates vanishes there. -/
private lemma eq_zero_of_mem_ker_funLeft_castLE {k : ℕ} (hk : k ≤ n) {x : Fin n → 𝕜}
    (hx : x ∈ LinearMap.ker (LinearMap.funLeft 𝕜 𝕜 (Fin.castLE hk))) {i : Fin n}
    (hi : (i : ℕ) < k) : x i = 0 :=
  congrFun (LinearMap.mem_ker.1 hx) ⟨i, hi⟩

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {A : Matrix (Fin n) (Fin n) 𝕜} {c : 𝕜}

/-- An antitriangular matrix with nonzero constant antidiagonal has a nondegenerate quadratic
form: the full polar matrix `A + Aᵀ` is antitriangular with antidiagonal `2 c`. -/
private lemma nondegenerate_toQuadraticForm'_of_antitriangular
    (hA : ∀ i j : Fin n, n ≤ (i : ℕ) + j → A i j = 0)
    (hc : ∀ i j : Fin n, (i : ℕ) + j + 1 = n → A i j = c) (hc0 : c ≠ 0) :
    A.toQuadraticForm'.Nondegenerate := by
  let := invertibleOfNonzero (two_ne_zero' 𝕜)
  have hdiag (i : Fin n) : (i : ℕ) + i.rev + 1 = n := by simp only [Fin.val_rev]; omega
  rw [← QuadraticMap.nondegenerate_polar_iff]
  refine (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun 𝕜 (Fin n))).2 ?_
  rw [toMatrix_polarBilin_toQuadraticForm',
    det_of_antitriangular fun i j hij ↦ by simp [hA i j hij, hA j i (by omega)]]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (prod_ne_zero_iff.2 fun i _ ↦ ?_)
  rw [Matrix.add_apply, transpose_apply, hc _ _ (hdiag i), hc _ _ (by have := hdiag i; omega),
    ← two_mul]
  exact mul_ne_zero two_ne_zero hc0

/-- **The positive index of an antitriangular matrix.** If the entries of `A` strictly below the
antidiagonal vanish and its antidiagonal entries are all equal to `c > 0`, the quadratic form of
`A` has positive index of inertia `n - n / 2`. -/
theorem sigPos_toQuadraticForm'_of_antitriangular
    (hA : ∀ i j : Fin n, n ≤ (i : ℕ) + j → A i j = 0)
    (hc : ∀ i j : Fin n, (i : ℕ) + j + 1 = n → A i j = c) (hc0 : 0 < c) :
    sigPos A.toQuadraticForm' = n - n / 2 := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (nondegenerate_toQuadraticForm'_of_antitriangular hA hc hc0.ne')
  rw [Module.finrank_fin_fun] at hsum
  -- The form vanishes on the vectors supported on the last `n / 2` coordinates.
  have hk : n - n / 2 ≤ n := Nat.sub_le n _
  set W := LinearMap.ker (LinearMap.funLeft 𝕜 𝕜 (Fin.castLE hk))
  have hW : sigPos (A.toQuadraticForm'.restrict W) = 0 := by
    refine (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero _).1 fun x ↦ le_of_eq ?_
    rw [restrict_apply, toQuadraticForm'_apply_eq_sum_sum]
    refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
    by_cases hi : (i : ℕ) < n - n / 2
    · simp [eq_zero_of_mem_ker_funLeft_castLE hk x.property hi]
    by_cases hj : (j : ℕ) < n - n / 2
    · simp [eq_zero_of_mem_ker_funLeft_castLE hk x.property hj]
    simp [hA i j (by omega)]
  -- For `c > 0` it is nonnegative on the vectors supported on the last `n - n / 2` coordinates.
  have hl : n / 2 ≤ n := Nat.div_le_self n 2
  set V := LinearMap.ker (LinearMap.funLeft 𝕜 𝕜 (Fin.castLE hl))
  have hV : sigNeg (A.toQuadraticForm'.restrict V) = 0 := by
    refine (QuadraticForm.forall_nonneg_iff_sigNeg_eq_zero _).1 fun x ↦ ?_
    rw [restrict_apply, toQuadraticForm'_apply_eq_sum_sum]
    refine sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
    by_cases hi : (i : ℕ) < n / 2
    · simp [eq_zero_of_mem_ker_funLeft_castLE hl x.property hi]
    by_cases hj : (j : ℕ) < n / 2
    · simp [eq_zero_of_mem_ker_funLeft_castLE hl x.property hj]
    by_cases hij : n ≤ (i : ℕ) + j
    · simp [hA i j hij]
    -- The only remaining entry is the central one, `i = j` with `2 i + 1 = n`.
    obtain rfl : i = j := Fin.ext (by omega)
    rw [hc i i (by omega)]
    exact mul_nonneg hc0.le (mul_self_nonneg _)
  have hpos := QuadraticForm.sigPos_le_sigPos_restrict_add A.toQuadraticForm' W
  have hneg := QuadraticForm.sigNeg_le_sigNeg_restrict_add A.toQuadraticForm' V
  rw [hW, LinearMap.finrank_ker_funLeft_of_injective (Fin.castLE_injective hk),
    Module.finrank_fin_fun] at hpos
  rw [hV, LinearMap.finrank_ker_funLeft_of_injective (Fin.castLE_injective hl),
    Module.finrank_fin_fun] at hneg
  simp only [Fintype.card_fin] at hpos hneg
  omega

/-- **The negative index of an antitriangular matrix.** If the entries of `A` strictly below the
antidiagonal vanish and its antidiagonal entries are all equal to `c > 0`, the quadratic form of
`A` has negative index of inertia `n / 2`. -/
theorem sigNeg_toQuadraticForm'_of_antitriangular
    (hA : ∀ i j : Fin n, n ≤ (i : ℕ) + j → A i j = 0)
    (hc : ∀ i j : Fin n, (i : ℕ) + j + 1 = n → A i j = c) (hc0 : 0 < c) :
    sigNeg A.toQuadraticForm' = n / 2 := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (nondegenerate_toQuadraticForm'_of_antitriangular hA hc hc0.ne')
  rw [Module.finrank_fin_fun, sigPos_toQuadraticForm'_of_antitriangular hA hc hc0] at hsum
  omega

/-- **The signature of an antitriangular matrix** (Basu–Pollack–Roy, Lemma 9.5). If the entries
of `A` strictly below the antidiagonal vanish and its antidiagonal entries are all equal to
`c ≠ 0`, the signature of `A` is `0` when `n` is even and `sign c` when `n` is odd. -/
theorem signature_of_antitriangular (hA : ∀ i j : Fin n, n ≤ (i : ℕ) + j → A i j = 0)
    (hc : ∀ i j : Fin n, (i : ℕ) + j + 1 = n → A i j = c) (hc0 : c ≠ 0) :
    signature A = if Even n then 0 else (SignType.sign c : ℤ) := by
  have key {B : Matrix (Fin n) (Fin n) 𝕜} {b : 𝕜}
      (hB : ∀ i j : Fin n, n ≤ (i : ℕ) + j → B i j = 0)
      (hb : ∀ i j : Fin n, (i : ℕ) + j + 1 = n → B i j = b) (hb0 : 0 < b) :
      signature B = if Even n then 0 else 1 := by
    rw [signature_def, sigPos_toQuadraticForm'_of_antitriangular hB hb hb0,
      sigNeg_toQuadraticForm'_of_antitriangular hB hb hb0]
    split_ifs with hn
    · obtain ⟨k, rfl⟩ := hn
      omega
    · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 hn
      omega
  rcases hc0.lt_or_gt with hneg | hpos
  · have h := key (B := -A) (b := -c) (fun i j hij ↦ by simp [hA i j hij])
      (fun i j hij ↦ by simp [hc i j hij]) (neg_pos.2 hneg)
    rw [signature_neg, neg_eq_iff_eq_neg] at h
    rw [h, sign_neg hneg]
    split_ifs <;> simp
  · rw [key hA hc hpos, sign_pos hpos]
    split_ifs <;> simp

end Inertia

end Matrix

namespace TauCeti

open Polynomial

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **The signature of the Hankel matrix of a polynomial.** For `q` of degree `d`, the Hankel
matrix `(q_{i+j+1})_{i,j<d}`, the matrix of `(q(X) - q(Y)) / (X - Y)`, has signature
`sign (lc q)` when `d` is odd and `0` when `d` is even. -/
theorem signature_hankelMatrix_coeff_succ (q : 𝕜[X]) :
    (hankelMatrix (fun k ↦ q.coeff (k + 1)) q.natDegree).signature =
      if Even q.natDegree then 0 else (SignType.sign q.leadingCoeff : ℤ) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simpa using Matrix.signature_of_isEmpty _
  refine Matrix.signature_of_antitriangular (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)
    (leadingCoeff_ne_zero.2 hq)
  · rw [hankelMatrix_apply]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [hankelMatrix_apply, leadingCoeff]
    exact congrArg q.coeff hij

end TauCeti
