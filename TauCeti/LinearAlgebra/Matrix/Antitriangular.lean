/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Signature
import TauCeti.LinearAlgebra.Matrix.Determinant.Antitriangular
import TauCeti.LinearAlgebra.Pi.Coordinates
import TauCeti.LinearAlgebra.QuadraticForm.Matrix

/-!
# Antitriangular matrices: inertia and signature

A square matrix `A` indexed by `Fin n` is *antitriangular* when its entries strictly below the
antidiagonal vanish: `A i j = 0` whenever `n ≤ i + j`. Its determinant is computed in
`TauCeti.LinearAlgebra.Matrix.Determinant.Antitriangular`.

When moreover every antidiagonal entry of `A` is positive, over a linearly ordered field, the
quadratic form `x ↦ xᵀ A x` has inertia indices determined by `n` alone, whatever the entries
above the antidiagonal are: the positive index is `n - ⌊n / 2⌋` and the negative index is
`⌊n / 2⌋`. Hence, when every antidiagonal entry is the same nonzero `c`, the signature of `A` is
`0` when `n` is even and `sign c` when `n` is odd (Basu–Pollack–Roy, Lemma 9.5). The proof is by
inertia bounds: the form is nondegenerate, it vanishes on the vectors supported on the last
`⌊n / 2⌋` coordinates, and it is nonnegative on the vectors supported on the last `n - ⌊n / 2⌋`
coordinates.

## Main results

* `Matrix.nondegenerate_toQuadraticForm'_of_antitriangular`: an antitriangular matrix with
  positive antidiagonal has a nondegenerate quadratic form.
* `Matrix.sigPos_toQuadraticForm'_of_antitriangular` and
  `Matrix.sigNeg_toQuadraticForm'_of_antitriangular`: the indices of inertia of an antitriangular
  matrix with positive antidiagonal.
* `Matrix.signature_of_antitriangular`: its signature for a constant nonzero antidiagonal.

## References

* S. Basu, R. Pollack, M.-F. Roy, *Algorithms in Real Algebraic Geometry*, 2nd ed., Springer
  (2006), Lemma 9.5.
-/

public section

open Finset QuadraticMap

namespace Matrix

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {n : ℕ}
  {A : Matrix (Fin n) (Fin n) 𝕜}

/-- An antitriangular matrix with positive antidiagonal has a nondegenerate quadratic form: the
full polar matrix `A + Aᵀ` is antitriangular with positive antidiagonal. -/
theorem nondegenerate_toQuadraticForm'_of_antitriangular
    (hA : ∀ i j : Fin n, n ≤ (i : ℕ) + j → A i j = 0)
    (hc : ∀ i j : Fin n, (i : ℕ) + j + 1 = n → 0 < A i j) :
    A.toQuadraticForm'.Nondegenerate := by
  let := invertibleOfNonzero (two_ne_zero' 𝕜)
  have hdiag (i : Fin n) : (i : ℕ) + i.rev + 1 = n := by simp only [Fin.val_rev]; omega
  rw [← QuadraticMap.nondegenerate_polar_iff]
  refine (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun 𝕜 (Fin n))).2 ?_
  rw [toMatrix_polarBilin_toQuadraticForm',
    det_of_antitriangular fun i j hij ↦ by simp [hA i j hij, hA j i (by omega)]]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (prod_ne_zero_iff.2 fun i _ ↦ ?_)
  rw [Matrix.add_apply, transpose_apply]
  exact (add_pos (hc _ _ (hdiag i)) (hc _ _ (by have := hdiag i; omega))).ne'

/-- **The positive index of an antitriangular matrix.** If the entries of `A` strictly below the
antidiagonal vanish and its antidiagonal entries are positive, the quadratic form of `A` has
positive index of inertia `n - n / 2`. -/
theorem sigPos_toQuadraticForm'_of_antitriangular
    (hA : ∀ i j : Fin n, n ≤ (i : ℕ) + j → A i j = 0)
    (hc : ∀ i j : Fin n, (i : ℕ) + j + 1 = n → 0 < A i j) :
    sigPos A.toQuadraticForm' = n - n / 2 := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (nondegenerate_toQuadraticForm'_of_antitriangular hA hc)
  rw [Module.finrank_fin_fun] at hsum
  -- The form vanishes on the vectors supported on the last `n / 2` coordinates.
  have hk : n - n / 2 ≤ n := Nat.sub_le n _
  have hpos := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := A.toQuadraticForm')
    (V := LinearMap.ker (LinearMap.funLeft 𝕜 𝕜 (Fin.castLE hk))) fun x hx ↦ le_of_eq ?_
  -- For positive antidiagonal entries it is nonnegative on the vectors supported on the last
  -- `n - n / 2` coordinates.
  · have hl : n / 2 ≤ n := Nat.div_le_self n 2
    have hneg := QuadraticForm.sigPos_add_finrank_le_of_nonpos (Q := -A.toQuadraticForm')
      (V := LinearMap.ker (LinearMap.funLeft 𝕜 𝕜 (Fin.castLE hl))) fun x hx ↦ ?_
    · rw [sigPos_neg] at hneg
      rw [LinearMap.finrank_ker_funLeft_of_injective (Fin.castLE_injective hk),
        Module.finrank_fin_fun] at hpos
      rw [LinearMap.finrank_ker_funLeft_of_injective (Fin.castLE_injective hl),
        Module.finrank_fin_fun] at hneg
      simp only [Fintype.card_fin] at hpos hneg
      omega
    rw [neg_apply, neg_nonpos, toQuadraticForm'_apply_eq_sum_sum]
    have hx (i : Fin n) (hi : (i : ℕ) < n / 2) : x i = 0 :=
      LinearMap.mem_ker_funLeft.1 hx ⟨i, hi⟩
    refine sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ ?_
    by_cases hi : (i : ℕ) < n / 2
    · simp [hx i hi]
    by_cases hj : (j : ℕ) < n / 2
    · simp [hx j hj]
    by_cases hij : n ≤ (i : ℕ) + j
    · simp [hA i j hij]
    -- The only remaining entry is the central one, `i = j` with `2 i + 1 = n`.
    obtain rfl : i = j := Fin.ext (by omega)
    exact mul_nonneg (hc i i (by omega)).le (mul_self_nonneg _)
  rw [toQuadraticForm'_apply_eq_sum_sum]
  have hx (i : Fin n) (hi : (i : ℕ) < n - n / 2) : x i = 0 :=
    LinearMap.mem_ker_funLeft.1 hx ⟨i, hi⟩
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ?_
  by_cases hi : (i : ℕ) < n - n / 2
  · simp [hx i hi]
  by_cases hj : (j : ℕ) < n - n / 2
  · simp [hx j hj]
  simp [hA i j (by omega)]

/-- **The negative index of an antitriangular matrix.** If the entries of `A` strictly below the
antidiagonal vanish and its antidiagonal entries are positive, the quadratic form of `A` has
negative index of inertia `n / 2`. -/
theorem sigNeg_toQuadraticForm'_of_antitriangular
    (hA : ∀ i j : Fin n, n ≤ (i : ℕ) + j → A i j = 0)
    (hc : ∀ i j : Fin n, (i : ℕ) + j + 1 = n → 0 < A i j) :
    sigNeg A.toQuadraticForm' = n / 2 := by
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (nondegenerate_toQuadraticForm'_of_antitriangular hA hc)
  rw [Module.finrank_fin_fun, sigPos_toQuadraticForm'_of_antitriangular hA hc] at hsum
  omega

/-- **The signature of an antitriangular matrix** (Basu–Pollack–Roy, Lemma 9.5). If the entries
of `A` strictly below the antidiagonal vanish and its antidiagonal entries are all equal to
`c ≠ 0`, the signature of `A` is `0` when `n` is even and `sign c` when `n` is odd. -/
theorem signature_of_antitriangular {c : 𝕜} (hA : ∀ i j : Fin n, n ≤ (i : ℕ) + j → A i j = 0)
    (hc : ∀ i j : Fin n, (i : ℕ) + j + 1 = n → A i j = c) (hc0 : c ≠ 0) :
    signature A = if Even n then 0 else (SignType.sign c : ℤ) := by
  have key {B : Matrix (Fin n) (Fin n) 𝕜}
      (hB : ∀ i j : Fin n, n ≤ (i : ℕ) + j → B i j = 0)
      (hb : ∀ i j : Fin n, (i : ℕ) + j + 1 = n → 0 < B i j) :
      signature B = if Even n then 0 else 1 := by
    rw [signature_def, sigPos_toQuadraticForm'_of_antitriangular hB hb,
      sigNeg_toQuadraticForm'_of_antitriangular hB hb]
    split_ifs with hn
    · obtain ⟨k, rfl⟩ := hn
      omega
    · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.1 hn
      omega
  rcases hc0.lt_or_gt with hneg | hpos
  · have h := key (B := -A) (fun i j hij ↦ by simp [hA i j hij])
      (fun i j hij ↦ by simpa [hc i j hij] using hneg)
    rw [signature_neg, neg_eq_iff_eq_neg] at h
    rw [h, sign_neg hneg]
    split_ifs <;> simp
  · rw [key hA fun i j hij ↦ hc i j hij ▸ hpos, sign_pos hpos]
    split_ifs <;> simp

end Matrix
