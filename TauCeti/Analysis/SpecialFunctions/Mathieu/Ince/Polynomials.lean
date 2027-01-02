/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Mathieu.Ince.Equation
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
import TauCeti.LinearAlgebra.Matrix.OfReal
import TauCeti.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Jacobi
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Ince polynomials

For `p ∈ ℕ`, Ince's equation (DLMF 28.31.3)

`w'' + ξ sin 2z w' + (η - p ξ cos 2z) w = 0`

has solutions which are finite sums of `cos kz`, or of `sin kz`, with `k ≤ p` and `k ≡ p (mod 2)`:
the three-term recurrences of DLMF 28.31.6–28.31.9 truncate. The coefficient vectors of the
solutions of this form satisfy the eigenvalue equation at `η` for a finite tridiagonal matrix
of size `⌊p/2⌋ + 1` for the cosines and `⌊(p+1)/2⌋` for the sines, `p + 1` together.

For real `ξ` the products of the off-diagonal entries of these matrices are positive if `ξ ≠ 0`, and
for `ξ = 0` the matrices are diagonal with the distinct entries `k²`. So their eigenvalues are real
and distinct. In increasing order these are the characteristic values `a_p^m(ξ)` and `b_p^m(ξ)`,
where `m` runs over the frequencies `k`. The solutions belonging to them, with the
normalization of DLMF 28.31.12, are the Ince polynomials `C_p^m(z, ξ)` and `S_p^m(z, ξ)`.

## Main definitions

* `TauCeti.inceCosMatrix p ξ`, `TauCeti.inceSinMatrix p ξ`: the tridiagonal matrices, over a field.
* `TauCeti.inceA p m ξ`, `TauCeti.inceB p m ξ`: the characteristic values `a_p^m(ξ)`, `b_p^m(ξ)`.
* `TauCeti.inceC p m ξ`, `TauCeti.inceS p m ξ`: the Ince polynomials `C_p^m(·, ξ)`, `S_p^m(·, ξ)`
  as functions on `ℂ`, with the real coefficients `TauCeti.inceCCoeff p m ξ`,
  `TauCeti.inceSCoeff p m ξ`.

## Main results

* `TauCeti.isInceSolution_sum_cos_iff`, `TauCeti.isInceSolution_sum_sin_iff`: for complex `ξ` and
  `η`, a finite sum of cosines or sines solves Ince's equation if and only if its coefficients `v`
  satisfy `M v = η v`.
* `TauCeti.eq_zero_of_inceCosMatrix_mulVec_eq_smul`,
  `TauCeti.eq_zero_of_inceSinMatrix_mulVec_eq_smul`: such a solution is determined by its value,
  respectively its derivative, at `0`. Over any field of characteristic zero,
  the eigenspaces have dimension at most one
  (`TauCeti.finrank_eigenspace_inceCosMatrix_le_one`,
  `TauCeti.finrank_eigenspace_inceSinMatrix_le_one`).
* `TauCeti.exists_strictMono_charpoly_inceCosMatrix_eq_prod`,
  `TauCeti.exists_strictMono_charpoly_inceSinMatrix_eq_prod`: for real `ξ` the eigenvalues are real
  and distinct. With the values `a_p^m`, `b_p^m` this is `TauCeti.charpoly_inceCosMatrix`,
  `TauCeti.charpoly_inceSinMatrix`, `TauCeti.isRoot_charpoly_inceCosMatrix_iff`,
  `TauCeti.isRoot_charpoly_inceSinMatrix_iff`, `TauCeti.inceA_lt_inceA` and
  `TauCeti.inceB_lt_inceB`.
* `TauCeti.exists_isInceSolution_sum_cos_iff`, `TauCeti.exists_isInceSolution_sum_sin_iff`: for
  real `ξ`, a complex `η` admits a nonzero solution of this form if and only if it is one of the
  `a_p^m(ξ)`, respectively `b_p^m(ξ)`.
* `TauCeti.exists_inceCosMatrix_mulVec_eq_inceA_smul`,
  `TauCeti.exists_inceSinMatrix_mulVec_eq_inceB_smul`: the normalized real eigenvectors exist.
* `TauCeti.isInceSolution_inceC`, `TauCeti.integral_inceC_sq`, `TauCeti.inceC_zero_re_pos` and
  `TauCeti.isInceSolution_inceS`, `TauCeti.integral_inceS_sq`, `TauCeti.deriv_inceS_zero_re_pos`:
  the equation, vanishing initial datum and normalization determine each polynomial
  (`TauCeti.eq_inceC`, `TauCeti.eq_inceS`).
* `TauCeti.inceA_zero`, `TauCeti.inceB_zero`: `a_p^m(0) = b_p^m(0) = m²`.
* `TauCeti.inceA_zero_zero`, `TauCeti.inceA_one_one`, `TauCeti.inceB_one_one`: `a_0^0(ξ) = 0`,
  `a_1^1(ξ) = 1 + ξ` and `b_1^1(ξ) = 1 - ξ`.
* `TauCeti.inceCosMatrix_def`, `TauCeti.inceSinMatrix_def`, `RingHom.map_inceCosMatrix`,
  `RingHom.map_inceSinMatrix`, `TauCeti.inceCosMatrix_zero`, `TauCeti.inceSinMatrix_zero`,
  `TauCeti.inceC_def`, `TauCeti.inceS_def`, `TauCeti.inceC_ofReal`, `TauCeti.inceS_ofReal`: basic
  properties of the definitions.

## Implementation notes

DLMF orders the characteristic values by the number `m` of zeros of the polynomial in `[0, π)`. Here
`m` is defined by the increasing order of the eigenvalues; the count of the zeros is not proved.

That a nonzero coefficient vector gives a nonzero function needs no orthogonality of the cosines:
the zero function solves Ince's equation for every `η`, so its coefficient vector satisfies
the eigenvalue equation for two different scalars.

## References

* NIST *Digital Library of Mathematical Functions*, §28.31(ii), (28.31.10)–(28.31.13),
  <https://dlmf.nist.gov/28.31>.
* The statements follow B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>), files
  `DLMF/Mathieu/Hill/IncePolynomials.lean` and `DLMF/Mathieu/Hill/InceSpec.lean`; the proof there
  is by the spectral theorem for Ince's operator instead of tridiagonal matrices.
-/

public section

open Complex Finset Matrix Polynomial

namespace TauCeti

noncomputable section

/-! ## The tridiagonal matrices -/

section Matrices

variable {K : Type*} [Field K]

/-- The tridiagonal matrix of size `⌊p/2⌋ + 1` describing Ince's equation for the sums of the
`cos (p % 2 + 2k)z` with `p % 2 + 2k ≤ p` (DLMF 28.31.6 and 28.31.7). Its entries are listed at
`inceCosMatrix_def`. -/
def inceCosMatrix (p : ℕ) (ξ : K) : Matrix (Fin (p / 2 + 1)) (Fin (p / 2 + 1)) K :=
  jacobiMatrix (fun k ↦ ξ * (p + (p % 2 : ℕ) + 2 * k + 2) / 2)
    (fun k ↦ ((p % 2 : ℕ) + 2 * k) ^ 2 + if p % 2 + 2 * k = 1 then ξ * (p + 1) / 2 else 0)
    (fun k ↦ (if p % 2 + 2 * k = 2 then 2 else 1) * (ξ * (p - (p % 2 : ℕ) - 2 * k + 2) / 2))
    (p / 2 + 1)

/-- The tridiagonal matrix of size `⌊(p+1)/2⌋` describing Ince's equation for the sums of the
`sin (2k + 2 - p % 2)z` with `2k + 2 - p % 2 ≤ p` (DLMF 28.31.8 and 28.31.9). Its entries are listed
at `inceSinMatrix_def`. It is empty for `p = 0`. -/
def inceSinMatrix (p : ℕ) (ξ : K) : Matrix (Fin ((p + 1) / 2)) (Fin ((p + 1) / 2)) K :=
  jacobiMatrix (fun k ↦ ξ * (p - (p % 2 : ℕ) + 2 * k + 4) / 2)
    (fun k ↦ (2 * k + 2 - (p % 2 : ℕ)) ^ 2 - if 2 * k + 2 - p % 2 = 1 then ξ * (p + 1) / 2 else 0)
    (fun k ↦ ξ * (p + (p % 2 : ℕ) - 2 * k) / 2)
    ((p + 1) / 2)

/-- The entries of `inceCosMatrix`, with `r = p % 2` and rows `k = 0, …, ⌊p/2⌋`: above the diagonal
`ξ (p + r + 2k + 2)/2`, on the diagonal `(r + 2k)²`, plus `ξ (p + 1)/2` in the row of the frequency
`1`, and below the diagonal `ξ (p - r - 2k + 2)/2`, doubled in the row of the frequency `2`. -/
theorem inceCosMatrix_def (p : ℕ) (ξ : K) : inceCosMatrix p ξ =
    jacobiMatrix (fun k ↦ ξ * (p + (p % 2 : ℕ) + 2 * k + 2) / 2)
      (fun k ↦ ((p % 2 : ℕ) + 2 * k) ^ 2 + if p % 2 + 2 * k = 1 then ξ * (p + 1) / 2 else 0)
      (fun k ↦ (if p % 2 + 2 * k = 2 then 2 else 1) * (ξ * (p - (p % 2 : ℕ) - 2 * k + 2) / 2))
      (p / 2 + 1) := (rfl)

/-- The entries of `inceSinMatrix`, with `r = p % 2` and rows `0 ≤ k < ⌊(p+1)/2⌋`: above the
diagonal `ξ (p - r + 2k + 4)/2`, on the diagonal `(2k + 2 - r)²`, minus `ξ (p + 1)/2` in the row of
the frequency `1`, and below the diagonal `ξ (p + r - 2k)/2`. -/
theorem inceSinMatrix_def (p : ℕ) (ξ : K) : inceSinMatrix p ξ =
    jacobiMatrix (fun k ↦ ξ * (p - (p % 2 : ℕ) + 2 * k + 4) / 2)
      (fun k ↦ (2 * k + 2 - (p % 2 : ℕ)) ^ 2 -
        if 2 * k + 2 - p % 2 = 1 then ξ * (p + 1) / 2 else 0)
      (fun k ↦ ξ * (p + (p % 2 : ℕ) - 2 * k) / 2)
      ((p + 1) / 2) := (rfl)

/-- A field homomorphism maps `inceCosMatrix p ξ` to the matrix for the image of `ξ`. -/
@[simp]
theorem _root_.RingHom.map_inceCosMatrix {L : Type*} [Field L] (f : K →+* L) (p : ℕ) (ξ : K) :
    (inceCosMatrix p ξ).map f = inceCosMatrix p (f ξ) := by
  simp [inceCosMatrix_def, Function.comp_def, apply_ite, map_ofNat f]

/-- A field homomorphism maps `inceSinMatrix p ξ` to the matrix for the image of `ξ`. -/
@[simp]
theorem _root_.RingHom.map_inceSinMatrix {L : Type*} [Field L] (f : K →+* L) (p : ℕ) (ξ : K) :
    (inceSinMatrix p ξ).map f = inceSinMatrix p (f ξ) := by
  simp [inceSinMatrix_def, Function.comp_def, apply_ite, map_ofNat f]

/-- For `ξ = 0` the matrix of the cosine sums is diagonal, with the squares of the frequencies. -/
@[simp]
theorem inceCosMatrix_zero (p : ℕ) :
    inceCosMatrix p (0 : K) =
      diagonal fun i : Fin (p / 2 + 1) ↦ ((p % 2 + 2 * (i : ℕ) : ℕ) : K) ^ 2 := by
  ext i j
  rw [inceCosMatrix_def, jacobiMatrix_apply, diagonal_apply]
  simp [Fin.ext_iff, eq_comm]

/-- For `ξ = 0` the matrix of the sine sums is diagonal, with the squares of the frequencies. -/
@[simp]
theorem inceSinMatrix_zero (p : ℕ) :
    inceSinMatrix p (0 : K) =
      diagonal fun i : Fin ((p + 1) / 2) ↦ ((2 * (i : ℕ) + 2 - p % 2 : ℕ) : K) ^ 2 := by
  ext i j
  have h : p % 2 ≤ 2 * (i : ℕ) + 2 := by omega
  rw [inceSinMatrix_def, jacobiMatrix_apply, diagonal_apply]
  simp [Fin.ext_iff, eq_comm, Nat.cast_sub h]

end Matrices

/-! ## Trigonometric polynomials solving Ince's equation -/

/-- **Cosine sums solving Ince's equation** (DLMF 28.31.6, 28.31.7 and 28.31.10). For `p ∈ ℕ` and
complex `ξ`, `η`, the sum `∑ v_i cos (p % 2 + 2i)z` over the frequencies up to `p` solves Ince's
equation if and only if `inceCosMatrix p ξ *ᵥ v = η • v`. -/
theorem isInceSolution_sum_cos_iff {p : ℕ} {ξ η : ℂ} {v : Fin (p / 2 + 1) → ℂ} :
    IsInceSolution ξ η p (fun z ↦ ∑ i, v i * Complex.cos ((p % 2 + 2 * i : ℕ) * z)) ↔
      inceCosMatrix p ξ *ᵥ v = η • v := by
  obtain ⟨A, hAn, hAv, hs, hmul⟩ := exists_summable_extension_fin ℂ v
  have hp : (p : ℂ) = 2 * (p / 2 : ℕ) + (p % 2 : ℕ) := by exact_mod_cast (Nat.div_add_mod p 2).symm
  have hsum : (fun z ↦ ∑ i, v i * Complex.cos ((p % 2 + 2 * i : ℕ) * z)) =
      fun z ↦ ∑' k, A k * Complex.cos ((p % 2 + 2 * k : ℕ) * z) :=
    funext fun z ↦ (hmul fun k ↦ Complex.cos ((p % 2 + 2 * k : ℕ) * z)).symm
  rw [hsum]
  conv_rhs => rw [hAv]
  rw [inceCosMatrix_def, jacobiMatrix_mulVec_eq_smul_iff _ _ _ hAn (by rw [hp]; push_cast; ring)]
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · have hw := isInceSolution_tsum_cos_even_iff (ξ := ξ) (η := η) (p := p) hs
    simp only [h, zero_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hw, ← Nat.and_forall_add_one (p := fun k ↦ _ = η * A (k + 1))]
    refine and_congr ?_ (and_congr ?_ (forall_congr' fun k ↦ ?_))
    · rw [ite_eq_right (by omega)]
      push_cast
      exact ⟨fun h ↦ by linear_combination (1 / 2 : ℂ) * h, fun h ↦ by linear_combination 2 * h⟩
    · rw [← sub_eq_zero (b := η * _)]
      refine Eq.congr_left ?_
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]
      push_cast
      ring
    · rw [← sub_eq_zero (b := η * _)]
      refine Eq.congr_left ?_
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      push_cast
      ring
  · have hw := isInceSolution_tsum_cos_odd_iff (ξ := ξ) (η := η) (p := p) hs
    simp only [h, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_comm (1 : ℂ)]
    rw [hw]
    refine and_congr ?_ (forall_congr' fun k ↦ ?_)
    · rw [← sub_eq_zero (b := η * _)]
      refine Eq.congr_left ?_
      rw [ite_eq_left trivial]
      push_cast
      ring
    · rw [← sub_eq_zero (b := η * _)]
      refine Eq.congr_left ?_
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      ring

/-- **Sine sums solving Ince's equation** (DLMF 28.31.8, 28.31.9 and 28.31.11). For `p ∈ ℕ` and
complex `ξ`, `η`, the sum `∑ v_i sin (2i + 2 - p % 2)z` over the positive frequencies up to `p`
solves Ince's equation if and only if `inceSinMatrix p ξ *ᵥ v = η • v`. -/
theorem isInceSolution_sum_sin_iff {p : ℕ} {ξ η : ℂ} {v : Fin ((p + 1) / 2) → ℂ} :
    IsInceSolution ξ η p (fun z ↦ ∑ i, v i * Complex.sin ((2 * i + 2 - p % 2 : ℕ) * z)) ↔
      inceSinMatrix p ξ *ᵥ v = η • v := by
  obtain ⟨B, hBn, hBv, hs, hmul⟩ := exists_summable_extension_fin ℂ v
  have hp : (p : ℂ) = 2 * ((p + 1) / 2 : ℕ) - (p % 2 : ℕ) := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (by omega : p + p % 2 = 2 * ((p + 1) / 2))
  have hsum : (fun z ↦ ∑ i, v i * Complex.sin ((2 * i + 2 - p % 2 : ℕ) * z)) =
      fun z ↦ ∑' k, B k * Complex.sin ((2 * k + 2 - p % 2 : ℕ) * z) :=
    funext fun z ↦ (hmul fun k ↦ Complex.sin ((2 * k + 2 - p % 2 : ℕ) * z)).symm
  rw [hsum]
  conv_rhs => rw [hBv]
  rw [inceSinMatrix_def, jacobiMatrix_mulVec_eq_smul_iff _ _ _ hBn (by rw [hp]; ring)]
  rcases Nat.mod_two_eq_zero_or_one p with h | h
  · have hw := isInceSolution_tsum_sin_even_iff (ξ := ξ) (η := η) (p := p) hs
    simp only [h, Nat.sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [hw]
    refine and_congr ?_ (forall_congr' fun k ↦ ?_)
    · rw [← sub_eq_zero (b := η * _)]
      refine Eq.congr_left ?_
      rw [ite_eq_right (by omega)]
      push_cast
      ring
    · rw [← sub_eq_zero (b := η * _)]
      refine Eq.congr_left ?_
      rw [ite_eq_right (by omega)]
      push_cast
      ring
  · have hw := isInceSolution_tsum_sin_odd_iff (ξ := ξ) (η := η) (p := p) hs
    simp only [h, show ∀ k, 2 * k + 2 - 1 = 2 * k + 1 from fun _ ↦ rfl,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hw]
    refine and_congr ?_ (forall_congr' fun k ↦ ?_)
    · rw [← sub_eq_zero (b := η * _)]
      refine Eq.congr_left ?_
      rw [ite_eq_left trivial]
      push_cast
      ring
    · rw [← sub_eq_zero (b := η * _)]
      refine Eq.congr_left ?_
      rw [ite_eq_right (by omega)]
      ring

/-- A solution `v` of `inceCosMatrix p ξ *ᵥ v = η • v`, for complex `ξ` and `η`, whose entries have
sum zero is zero: the cosine sum with these coefficients solves Ince's equation and vanishes with
its derivative at `0`. -/
theorem eq_zero_of_inceCosMatrix_mulVec_eq_smul {p : ℕ} {ξ η : ℂ} {v : Fin (p / 2 + 1) → ℂ}
    (h : inceCosMatrix p ξ *ᵥ v = η • v) (h₀ : ∑ i, v i = 0) : v = 0 := by
  have hw := (isInceSolution_sum_cos_iff.2 h).eq_zero (z₀ := 0) (by simpa using h₀)
    (hasDerivAt_sum_mul_ccos_zero v _).deriv
  -- The zero function also solves the equation for `η + 1`.
  have h' : inceCosMatrix p ξ *ᵥ v = (η + 1) • v :=
    isInceSolution_sum_cos_iff.1 (hw ▸ isInceSolution_zero ξ (η + 1) p)
  simpa [add_smul] using h.symm.trans h'

/-- A solution `v` of `inceSinMatrix p ξ *ᵥ v = η • v`, for complex `ξ` and `η`, with
`∑ v_i (2i + 2 - p % 2) = 0` is zero: the sine sum with these coefficients solves Ince's equation
and vanishes with its derivative at `0`. -/
theorem eq_zero_of_inceSinMatrix_mulVec_eq_smul {p : ℕ} {ξ η : ℂ} {v : Fin ((p + 1) / 2) → ℂ}
    (h : inceSinMatrix p ξ *ᵥ v = η • v) (h₀ : ∑ i, v i * (2 * i + 2 - p % 2 : ℕ) = 0) :
    v = 0 := by
  have hw := (isInceSolution_sum_sin_iff.2 h).eq_zero (z₀ := 0) (by simp)
    ((hasDerivAt_sum_mul_csin_zero v _).deriv.trans h₀)
  -- The zero function also solves the equation for `η + 1`.
  have h' : inceSinMatrix p ξ *ᵥ v = (η + 1) • v :=
    isInceSolution_sum_sin_iff.1 (hw ▸ isInceSolution_zero ξ (η + 1) p)
  simpa [add_smul] using h.symm.trans h'

/-- The eigenspaces of the cosine matrix have dimension at most one in characteristic zero. -/
theorem finrank_eigenspace_inceCosMatrix_le_one {K : Type*} [Field K] [CharZero K]
    (p : ℕ) (ξ η : K) :
    Module.finrank K (Module.End.eigenspace (inceCosMatrix p ξ).mulVecLin η) ≤ 1 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [inceCosMatrix_zero]
    apply finrank_eigenspace_diagonal_le_one
    intro i j h
    dsimp only at h
    norm_cast at h
    have := Nat.pow_left_injective (by decide : 2 ≠ 0) h
    omega
  rw [inceCosMatrix_def]
  apply finrank_eigenspace_jacobiMatrix_le_one
  intro i _ x hx
  have hn : (p + (p % 2 : ℕ) + 2 * i + 2 : K) ≠ 0 := by
    exact_mod_cast (by omega : p + p % 2 + 2 * i + 2 ≠ 0)
  exact (mul_eq_zero.mp hx).resolve_right (div_ne_zero (mul_ne_zero hξ hn) two_ne_zero)

/-- The eigenspaces of the sine matrix have dimension at most one in characteristic zero. -/
theorem finrank_eigenspace_inceSinMatrix_le_one {K : Type*} [Field K] [CharZero K]
    (p : ℕ) (ξ η : K) :
    Module.finrank K (Module.End.eigenspace (inceSinMatrix p ξ).mulVecLin η) ≤ 1 := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [inceSinMatrix_zero]
    apply finrank_eigenspace_diagonal_le_one
    intro i j h
    dsimp only at h
    norm_cast at h
    have := Nat.pow_left_injective (by decide : 2 ≠ 0) h
    omega
  rw [inceSinMatrix_def]
  cases (p + 1) / 2 with
  | zero => simp [Module.finrank_zero_of_subsingleton]
  | succ n =>
    apply finrank_eigenspace_jacobiMatrix_le_one
    intro i _ x hx
    have hn : (p - (p % 2 : ℕ) + 2 * i + 4 : K) ≠ 0 := by
      rw [← Nat.cast_sub (Nat.mod_le p 2)]
      exact_mod_cast (by omega : p - p % 2 + 2 * i + 4 ≠ 0)
    exact (mul_eq_zero.mp hx).resolve_right (div_ne_zero (mul_ne_zero hξ hn) two_ne_zero)

/-! ## The characteristic values -/

/-- For real `ξ`, zero included, the matrix of the cosine sums has `⌊p/2⌋ + 1` distinct real
eigenvalues. -/
theorem exists_strictMono_charpoly_inceCosMatrix_eq_prod (p : ℕ) (ξ : ℝ) :
    ∃ e : Fin (p / 2 + 1) → ℝ, StrictMono e ∧
      (inceCosMatrix p ξ).charpoly = ∏ i, (X - C (e i)) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine ⟨_, fun i j hij ↦ ?_, by rw [inceCosMatrix_zero, charpoly_diagonal]⟩
    have : (i : ℕ) < j := hij
    gcongr
  · rw [inceCosMatrix_def, charpoly_jacobiMatrix]
    refine exists_strictMono_monicThreeTerm_eq_prod _ _ fun k hk hkn ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
    have hj : ((p % 2 : ℕ) + 2 * j + 2 : ℝ) ≤ p := by
      exact_mod_cast (by omega : p % 2 + 2 * j + 2 ≤ p)
    have h₁ : 0 < ξ ^ 2 * ((p + (p % 2 : ℕ) + 2 * j + 2) * (p - (p % 2 : ℕ) - 2 * j)) :=
      mul_pos (by positivity) (mul_pos (by positivity) (by linarith))
    rw [Nat.add_sub_cancel]
    push_cast at h₁ ⊢
    split_ifs <;> linarith

/-- For real `ξ`, zero included, the matrix of the sine sums has `⌊(p+1)/2⌋` distinct real
eigenvalues. -/
theorem exists_strictMono_charpoly_inceSinMatrix_eq_prod (p : ℕ) (ξ : ℝ) :
    ∃ e : Fin ((p + 1) / 2) → ℝ, StrictMono e ∧
      (inceSinMatrix p ξ).charpoly = ∏ i, (X - C (e i)) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · refine ⟨_, fun i j hij ↦ ?_, by rw [inceSinMatrix_zero, charpoly_diagonal]⟩
    have : (i : ℕ) < j := hij
    have h' : 2 * (i : ℕ) + 2 - p % 2 < 2 * j + 2 - p % 2 := by omega
    gcongr
  · rw [inceSinMatrix_def, charpoly_jacobiMatrix]
    refine exists_strictMono_monicThreeTerm_eq_prod _ _ fun k hk hkn ↦ ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
    have hj : (2 * j + 4 : ℝ) ≤ p + (p % 2 : ℕ) := by
      exact_mod_cast (by omega : 2 * j + 4 ≤ p + p % 2)
    have hp : ((p % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : p % 2 ≤ 1)
    have h₁ : 0 < ξ ^ 2 * ((p - (p % 2 : ℕ) + 2 * j + 4) * (p + (p % 2 : ℕ) - 2 * j - 2)) :=
      mul_pos (by positivity) (mul_pos (by linarith [p.cast_nonneg (α := ℝ)]) (by linarith))
    rw [Nat.add_sub_cancel]
    push_cast at h₁ ⊢
    linarith

/-- The characteristic value `a_p^m(ξ)` of the Ince polynomial `C_p^m(·, ξ)`, for `m ≤ p` of the
parity of `p`: the eigenvalue number `⌊m/2⌋`, counted from `0` in increasing order, of
`inceCosMatrix p ξ`. For all other `m` the value is `0`. -/
def inceA (p m : ℕ) (ξ : ℝ) : ℝ :=
  if h : m ≤ p ∧ m % 2 = p % 2 then
    (exists_strictMono_charpoly_inceCosMatrix_eq_prod p ξ).choose ⟨m / 2, by omega⟩
  else 0

/-- The choice defining `inceA`, including its zero branch. -/
theorem inceA_def (p m : ℕ) (ξ : ℝ) : inceA p m ξ =
  if h : m ≤ p ∧ m % 2 = p % 2 then
    (exists_strictMono_charpoly_inceCosMatrix_eq_prod p ξ).choose ⟨m / 2, by omega⟩
  else 0 := (rfl)

/-- Outside the admissible indices, `inceA` vanishes. -/
@[simp]
theorem inceA_eq_zero_of_not_valid {p m : ℕ} (h : ¬ (m ≤ p ∧ m % 2 = p % 2)) (ξ : ℝ) :
    inceA p m ξ = 0 := by
  rw [inceA_def, dite_eq_right h]

/-- The characteristic value `b_p^m(ξ)` of the Ince polynomial `S_p^m(·, ξ)`, for `0 < m ≤ p` of
the parity of `p`: the eigenvalue number `⌊(m-1)/2⌋`, counted from `0` in increasing order, of
`inceSinMatrix p ξ`. For all other `m` the value is `0`. -/
def inceB (p m : ℕ) (ξ : ℝ) : ℝ :=
  if h : 0 < m ∧ m ≤ p ∧ m % 2 = p % 2 then
    (exists_strictMono_charpoly_inceSinMatrix_eq_prod p ξ).choose ⟨(m - 1) / 2, by omega⟩
  else 0

/-- The choice defining `inceB`, including its zero branch. -/
theorem inceB_def (p m : ℕ) (ξ : ℝ) : inceB p m ξ =
  if h : 0 < m ∧ m ≤ p ∧ m % 2 = p % 2 then
    (exists_strictMono_charpoly_inceSinMatrix_eq_prod p ξ).choose ⟨(m - 1) / 2, by omega⟩
  else 0 := (rfl)

/-- Outside the admissible indices, `inceB` vanishes. -/
@[simp]
theorem inceB_eq_zero_of_not_valid {p m : ℕ} (h : ¬ (0 < m ∧ m ≤ p ∧ m % 2 = p % 2)) (ξ : ℝ) :
    inceB p m ξ = 0 := by
  rw [inceB_def, dite_eq_right h]

/-- The characteristic values `a_p^m(ξ)` increase strictly with `m`, for `m ≤ p` of the parity of
`p`. -/
theorem inceA_lt_inceA {p m m' : ℕ} (hm : m % 2 = p % 2) (hm' : m' % 2 = p % 2) (h : m < m')
    (hp : m' ≤ p) (ξ : ℝ) : inceA p m ξ < inceA p m' ξ := by
  rw [inceA, inceA, dite_eq_left ⟨h.le.trans hp, hm⟩, dite_eq_left ⟨hp, hm'⟩]
  exact (exists_strictMono_charpoly_inceCosMatrix_eq_prod p ξ).choose_spec.1
    (Fin.mk_lt_mk.2 (by omega))

/-- The characteristic values `b_p^m(ξ)` increase strictly with `m`, for `0 < m ≤ p` of the parity
of `p`. -/
theorem inceB_lt_inceB {p m m' : ℕ} (h₀ : 0 < m) (hm : m % 2 = p % 2) (hm' : m' % 2 = p % 2)
    (h : m < m') (hp : m' ≤ p) (ξ : ℝ) : inceB p m ξ < inceB p m' ξ := by
  rw [inceB, inceB, dite_eq_left ⟨h₀, h.le.trans hp, hm⟩, dite_eq_left ⟨h₀.trans h, hp, hm'⟩]
  exact (exists_strictMono_charpoly_inceSinMatrix_eq_prod p ξ).choose_spec.1
    (Fin.mk_lt_mk.2 (by omega))

/-- For real `ξ` the characteristic polynomial of the matrix of the cosine sums is
`∏ (X - a_p^m(ξ))`, over `m = p % 2 + 2i ≤ p`. -/
theorem charpoly_inceCosMatrix (p : ℕ) (ξ : ℝ) :
    (inceCosMatrix p ξ).charpoly =
      ∏ i : Fin (p / 2 + 1), (X - C (inceA p (p % 2 + 2 * i) ξ)) := by
  rw [(exists_strictMono_charpoly_inceCosMatrix_eq_prod p ξ).choose_spec.2]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [inceA, dite_eq_left (by omega)]
  exact congrArg
    (fun j ↦ X - C ((exists_strictMono_charpoly_inceCosMatrix_eq_prod p ξ).choose j))
    (Fin.ext <| show (i : ℕ) = (p % 2 + 2 * i) / 2 by omega)

/-- For real `ξ` the characteristic polynomial of the matrix of the sine sums is
`∏ (X - b_p^m(ξ))`, over `0 < m = 2i + 2 - p % 2 ≤ p`. -/
theorem charpoly_inceSinMatrix (p : ℕ) (ξ : ℝ) :
    (inceSinMatrix p ξ).charpoly =
      ∏ i : Fin ((p + 1) / 2), (X - C (inceB p (2 * i + 2 - p % 2) ξ)) := by
  rw [(exists_strictMono_charpoly_inceSinMatrix_eq_prod p ξ).choose_spec.2]
  refine prod_congr rfl fun i _ ↦ ?_
  rw [inceB, dite_eq_left (by omega)]
  exact congrArg
    (fun j ↦ X - C ((exists_strictMono_charpoly_inceSinMatrix_eq_prod p ξ).choose j))
    (Fin.ext <| show (i : ℕ) = (2 * i + 2 - p % 2 - 1) / 2 by omega)

/-- For real `ξ` the eigenvalues of the cosine matrix over any extension field are
the images of `a_p^m(ξ)`, with `m ≤ p` of the parity of `p`. -/
theorem isRoot_charpoly_inceCosMatrix_iff {p : ℕ} {ξ : ℝ}
    {K : Type*} [Field K] (f : ℝ →+* K) {η : K} :
    (inceCosMatrix p (f ξ)).charpoly.IsRoot η ↔
      ∃ m ≤ p, m % 2 = p % 2 ∧ η = f (inceA p m ξ) := by
  have h : (inceCosMatrix p (f ξ)).charpoly = (inceCosMatrix p ξ).charpoly.map f := by
    rw [← Matrix.charpoly_map, RingHom.map_inceCosMatrix]
  rw [h, charpoly_inceCosMatrix, Polynomial.map_prod, isRoot_prod]
  simp only [mem_univ, true_and, Polynomial.map_sub, map_X, map_C, root_X_sub_C]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨_, by omega, by omega, hi.symm⟩, fun ⟨m, hm, hmp, h⟩ ↦
    ⟨⟨m / 2, by omega⟩, ?_⟩⟩
  rw [show p % 2 + 2 * (m / 2) = m by omega, h]

/-- For real `ξ` the eigenvalues of the sine matrix over any extension field are
the images of `b_p^m(ξ)`, with `0 < m ≤ p` of the parity of `p`. -/
theorem isRoot_charpoly_inceSinMatrix_iff {p : ℕ} {ξ : ℝ}
    {K : Type*} [Field K] (f : ℝ →+* K) {η : K} :
    (inceSinMatrix p (f ξ)).charpoly.IsRoot η ↔
      ∃ m, 0 < m ∧ m ≤ p ∧ m % 2 = p % 2 ∧ η = f (inceB p m ξ) := by
  have h : (inceSinMatrix p (f ξ)).charpoly = (inceSinMatrix p ξ).charpoly.map f := by
    rw [← Matrix.charpoly_map, RingHom.map_inceSinMatrix]
  rw [h, charpoly_inceSinMatrix, Polynomial.map_prod, isRoot_prod]
  simp only [mem_univ, true_and, Polynomial.map_sub, map_X, map_C, root_X_sub_C]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨_, by omega, by omega, by omega, hi.symm⟩, fun ⟨m, h₀, hm, hmp, h⟩ ↦
    ⟨⟨(m - 1) / 2, by omega⟩, ?_⟩⟩
  rw [show 2 * ((m - 1) / 2) + 2 - p % 2 = m by omega, h]

/-- **The characteristic values of the cosine sums.** For real `ξ` and complex `η`, Ince's equation
has a solution `∑ v_i cos (p % 2 + 2i)z` with `v ≠ 0`, over the frequencies up to `p`, if and only
if `η = a_p^m(ξ)` for some `m ≤ p` of the parity of `p`. -/
theorem exists_isInceSolution_sum_cos_iff {p : ℕ} {ξ : ℝ} {η : ℂ} :
    (∃ v : Fin (p / 2 + 1) → ℂ, v ≠ 0 ∧
      IsInceSolution ξ η p (fun z ↦ ∑ i, v i * Complex.cos ((p % 2 + 2 * i : ℕ) * z))) ↔
      ∃ m ≤ p, m % 2 = p % 2 ∧ η = inceA p m ξ := by
  simpa only [isInceSolution_sum_cos_iff, isRoot_charpoly_iff_exists_mulVec_eq_smul,
    ofRealHom_eq_coe] using
    (isRoot_charpoly_inceCosMatrix_iff (p := p) (ξ := ξ) ofRealHom (η := η))

/-- **The characteristic values of the sine sums.** For real `ξ` and complex `η`, Ince's equation
has a solution `∑ v_i sin (2i + 2 - p % 2)z` with `v ≠ 0`, over the positive frequencies up to `p`,
if and only if `η = b_p^m(ξ)` for some `0 < m ≤ p` of the parity of `p`. -/
theorem exists_isInceSolution_sum_sin_iff {p : ℕ} {ξ : ℝ} {η : ℂ} :
    (∃ v : Fin ((p + 1) / 2) → ℂ, v ≠ 0 ∧
      IsInceSolution ξ η p (fun z ↦ ∑ i, v i * Complex.sin ((2 * i + 2 - p % 2 : ℕ) * z))) ↔
      ∃ m, 0 < m ∧ m ≤ p ∧ m % 2 = p % 2 ∧ η = inceB p m ξ := by
  simpa only [isInceSolution_sum_sin_iff, isRoot_charpoly_iff_exists_mulVec_eq_smul,
    ofRealHom_eq_coe] using
    (isRoot_charpoly_inceSinMatrix_iff (p := p) (ξ := ξ) ofRealHom (η := η))

/-- Any strictly increasing factorization of the cosine matrix's characteristic
polynomial lists the characteristic values `inceA`. -/
theorem inceA_eq_of_strictMono {p : ℕ} {ξ : ℝ} {e : Fin (p / 2 + 1) → ℝ}
    (he : StrictMono e) (h : (inceCosMatrix p ξ).charpoly = ∏ i, (X - C (e i)))
    (i : Fin (p / 2 + 1)) : inceA p (p % 2 + 2 * i) ξ = e i := by
  have h₂ : StrictMono fun i : Fin (p / 2 + 1) ↦ inceA p (p % 2 + 2 * i) ξ := fun i j hij ↦
    inceA_lt_inceA (by omega) (by omega) (by simpa using hij) (by omega) ξ
  exact congrFun (IsEigenvalueEnumeration.eq_of_strictMono
    (isEigenvalueEnumeration_iff_charpoly_eq_prod.2 (charpoly_inceCosMatrix p ξ))
    (isEigenvalueEnumeration_iff_charpoly_eq_prod.2 h) h₂ he) i

/-- Any strictly increasing factorization of the sine matrix's characteristic
polynomial lists the characteristic values `inceB`. -/
theorem inceB_eq_of_strictMono {p : ℕ} {ξ : ℝ} {e : Fin ((p + 1) / 2) → ℝ}
    (he : StrictMono e) (h : (inceSinMatrix p ξ).charpoly = ∏ i, (X - C (e i)))
    (i : Fin ((p + 1) / 2)) : inceB p (2 * i + 2 - p % 2) ξ = e i := by
  have h₂ : StrictMono fun i : Fin ((p + 1) / 2) ↦ inceB p (2 * i + 2 - p % 2) ξ := fun i j hij ↦
    inceB_lt_inceB (by omega) (by omega) (by omega)
      (by have : (i : ℕ) < j := hij; omega) (by omega) ξ
  exact congrFun (IsEigenvalueEnumeration.eq_of_strictMono
    (isEigenvalueEnumeration_iff_charpoly_eq_prod.2 (charpoly_inceSinMatrix p ξ))
    (isEigenvalueEnumeration_iff_charpoly_eq_prod.2 h) h₂ he) i

/-- `a_p^m(0) = m²` for `m ≤ p` of the parity of `p`. -/
@[simp]
theorem inceA_zero {p m : ℕ} (hm : m ≤ p) (hmp : m % 2 = p % 2) : inceA p m 0 = m ^ 2 := by
  have h₁ : StrictMono fun i : Fin (p / 2 + 1) ↦ ((p % 2 + 2 * (i : ℕ) : ℕ) : ℝ) ^ 2 :=
    fun i j hij ↦ by
      have : (i : ℕ) < j := hij
      dsimp only
      gcongr
  have h₃ := inceA_eq_of_strictMono (p := p) (ξ := 0) h₁
    (by rw [inceCosMatrix_zero, charpoly_diagonal])
    ⟨m / 2, by omega⟩
  simpa only [show p % 2 + 2 * (m / 2) = m by omega] using h₃

/-- `b_p^m(0) = m²` for `m ≤ p` of the parity of `p`; for `m = 0` both sides are zero. -/
@[simp]
theorem inceB_zero {p m : ℕ} (hm : m ≤ p) (hmp : m % 2 = p % 2) : inceB p m 0 = m ^ 2 := by
  rcases m.eq_zero_or_pos with rfl | h₀
  · simp [inceB]
  have h₁ : StrictMono fun i : Fin ((p + 1) / 2) ↦ ((2 * (i : ℕ) + 2 - p % 2 : ℕ) : ℝ) ^ 2 :=
    fun i j hij ↦ by
      have : (i : ℕ) < j := hij
      have h' : 2 * (i : ℕ) + 2 - p % 2 < 2 * j + 2 - p % 2 := by omega
      dsimp only
      gcongr
  have h₃ := inceB_eq_of_strictMono (p := p) (ξ := 0) h₁
    (by rw [inceSinMatrix_zero, charpoly_diagonal])
    ⟨(m - 1) / 2, by omega⟩
  simpa only [show 2 * ((m - 1) / 2) + 2 - p % 2 = m by omega] using h₃

/-! ## The Ince polynomials -/

/-- For real `ξ` and `m ≤ p` of the parity of `p` there is a real eigenvector `v` for `a_p^m(ξ)`
whose cosine sum `U` has `∫₀^{2π} U² = π` and `U(0) = ∑ v_i > 0`. -/
theorem exists_inceCosMatrix_mulVec_eq_inceA_smul {p m : ℕ} (hm : m ≤ p) (hmp : m % 2 = p % 2)
    (ξ : ℝ) : ∃ v : Fin (p / 2 + 1) → ℝ, inceCosMatrix p ξ *ᵥ v = inceA p m ξ • v ∧
      ∫ x in (0 : ℝ)..2 * Real.pi, (∑ i, v i * Real.cos ((p % 2 + 2 * i : ℕ) * x)) ^ 2 =
        Real.pi ∧ 0 < ∑ i, v i := by
  have hroot : (inceCosMatrix p ξ).charpoly.IsRoot (inceA p m ξ) := by
    exact (isRoot_charpoly_inceCosMatrix_iff (ξ := ξ) (RingHom.id ℝ)).2
      ⟨m, hm, hmp, rfl⟩
  obtain ⟨v, hv, h⟩ := isRoot_charpoly_iff_exists_mulVec_eq_smul.1 hroot
  have hS : ∑ i, v i ≠ 0 := fun hS ↦ hv <| by
    have hc := map_ofReal_mulVec_eq_smul h
    rw [RingHom.map_inceCosMatrix, ofRealHom_eq_coe] at hc
    have := eq_zero_of_inceCosMatrix_mulVec_eq_smul hc (by exact_mod_cast hS)
    exact funext fun i ↦ by simpa using congrFun this i
  obtain ⟨c, hc, hcS⟩ := exists_integral_mul_sq_eq (x := 0)
    (a := 0) (b := 2 * Real.pi) (by positivity) Real.pi_pos
    (U := fun x ↦ ∑ i, v i * Real.cos ((p % 2 + 2 * i : ℕ) * x)) (by fun_prop) hS
    (Set.left_mem_Icc.2 (by positivity)) (by simpa using hS)
  refine ⟨c • v, by rw [mulVec_smul, h, smul_comm], ?_, by simpa [mul_sum] using hcS⟩
  simpa [mul_sum, mul_assoc] using hc

/-- For real `ξ` and `0 < m ≤ p` of the parity of `p` there is a real eigenvector `v` for
`b_p^m(ξ)` whose sine sum `U` has `∫₀^{2π} U² = π` and `U'(0) = ∑ v_i (2i + 2 - p % 2) > 0`. -/
theorem exists_inceSinMatrix_mulVec_eq_inceB_smul {p m : ℕ} (h₀ : 0 < m) (hm : m ≤ p)
    (hmp : m % 2 = p % 2) (ξ : ℝ) :
    ∃ v : Fin ((p + 1) / 2) → ℝ, inceSinMatrix p ξ *ᵥ v = inceB p m ξ • v ∧
      ∫ x in (0 : ℝ)..2 * Real.pi, (∑ i, v i * Real.sin ((2 * i + 2 - p % 2 : ℕ) * x)) ^ 2 =
        Real.pi ∧ 0 < ∑ i, v i * (2 * i + 2 - p % 2 : ℕ) := by
  have hroot : (inceSinMatrix p ξ).charpoly.IsRoot (inceB p m ξ) := by
    exact (isRoot_charpoly_inceSinMatrix_iff (ξ := ξ) (RingHom.id ℝ)).2
      ⟨m, h₀, hm, hmp, rfl⟩
  obtain ⟨v, hv, h⟩ := isRoot_charpoly_iff_exists_mulVec_eq_smul.1 hroot
  have hS : ∑ i, v i * (2 * i + 2 - p % 2 : ℕ) ≠ 0 := fun hS ↦ hv <| by
    have hc := map_ofReal_mulVec_eq_smul h
    rw [RingHom.map_inceSinMatrix, ofRealHom_eq_coe] at hc
    have := eq_zero_of_inceSinMatrix_mulVec_eq_smul hc (by exact_mod_cast hS)
    exact funext fun i ↦ by simpa using congrFun this i
  -- The sine sum does not vanish on `[0, 2π]`, since its derivative at `0` is not zero.
  obtain ⟨x, hx, hUx⟩ : ∃ x ∈ Set.Icc 0 (2 * Real.pi),
      ∑ i, v i * Real.sin ((2 * i + 2 - p % 2 : ℕ) * x) ≠ 0 := by
    by_contra! hU
    have hd : HasDerivAt (fun x : ℝ ↦ ∑ i, v i * Real.sin ((2 * i + 2 - p % 2 : ℕ) * x))
        (∑ i, v i * (2 * i + 2 - p % 2 : ℕ)) 0 := by
      have hc := hasDerivAt_sum_mul_csin_zero (fun i ↦ (v i : ℂ))
        (fun i ↦ ((2 * i + 2 - p % 2 : ℕ) : ℂ))
      rw [← ofReal_zero] at hc
      simpa [← ofReal_natCast, ← ofReal_mul, ← ofReal_sin, ← ofReal_sum] using hc.real_of_complex
    have h0 : (0 : ℝ) ∈ Set.Icc 0 (2 * Real.pi) := Set.left_mem_Icc.2 (by positivity)
    exact hS <| (uniqueDiffOn_Icc (by positivity) 0 h0).eq_deriv _ hd.hasDerivWithinAt
      ((hasDerivWithinAt_const 0 _ (0 : ℝ)).congr hU (hU 0 h0))
  obtain ⟨c, hc, hcS⟩ := exists_integral_mul_sq_eq
    (a := 0) (b := 2 * Real.pi) (by positivity) Real.pi_pos
    (U := fun x ↦ ∑ i, v i * Real.sin ((2 * i + 2 - p % 2 : ℕ) * x)) (by fun_prop) hS hx hUx
  refine ⟨c • v, by rw [mulVec_smul, h, smul_comm], ?_,
    by simpa [mul_sum, mul_assoc] using hcS⟩
  simpa [mul_sum, mul_assoc] using hc

/-- The real coefficients of `C_p^m(·, ξ)`: the coefficient of `cos (p % 2 + 2i)z` has index `i`.
They are zero unless `m ≤ p` has the parity of `p`. -/
def inceCCoeff (p m : ℕ) (ξ : ℝ) : Fin (p / 2 + 1) → ℝ :=
  if h : m ≤ p ∧ m % 2 = p % 2 then
    (exists_inceCosMatrix_mulVec_eq_inceA_smul h.1 h.2 ξ).choose
  else 0

/-- The choice defining `inceCCoeff`, including its zero branch. -/
theorem inceCCoeff_def (p m : ℕ) (ξ : ℝ) : inceCCoeff p m ξ =
  if h : m ≤ p ∧ m % 2 = p % 2 then
    (exists_inceCosMatrix_mulVec_eq_inceA_smul h.1 h.2 ξ).choose
  else 0 := (rfl)

/-- Outside the admissible indices, `inceCCoeff` vanishes. -/
@[simp]
theorem inceCCoeff_eq_zero_of_not_valid {p m : ℕ} (h : ¬ (m ≤ p ∧ m % 2 = p % 2)) (ξ : ℝ) :
    inceCCoeff p m ξ = 0 := by
  rw [inceCCoeff_def, dite_eq_right h]

/-- The real coefficients of `S_p^m(·, ξ)`: the coefficient of `sin (2i + 2 - p % 2)z` has index
`i`. They are zero unless `0 < m ≤ p` has the parity of `p`. -/
def inceSCoeff (p m : ℕ) (ξ : ℝ) : Fin ((p + 1) / 2) → ℝ :=
  if h : 0 < m ∧ m ≤ p ∧ m % 2 = p % 2 then
    (exists_inceSinMatrix_mulVec_eq_inceB_smul h.1 h.2.1 h.2.2 ξ).choose
  else 0

/-- The choice defining `inceSCoeff`, including its zero branch. -/
theorem inceSCoeff_def (p m : ℕ) (ξ : ℝ) : inceSCoeff p m ξ =
  if h : 0 < m ∧ m ≤ p ∧ m % 2 = p % 2 then
    (exists_inceSinMatrix_mulVec_eq_inceB_smul h.1 h.2.1 h.2.2 ξ).choose
  else 0 := (rfl)

/-- Outside the admissible indices, `inceSCoeff` vanishes. -/
@[simp]
theorem inceSCoeff_eq_zero_of_not_valid {p m : ℕ} (h : ¬ (0 < m ∧ m ≤ p ∧ m % 2 = p % 2)) (ξ : ℝ) :
    inceSCoeff p m ξ = 0 := by
  rw [inceSCoeff_def, dite_eq_right h]

/-- **The Ince polynomial `C_p^m(z, ξ)`** (DLMF 28.31.10) for `m ≤ p` of the parity of `p`: the
sum of cosines solving Ince's equation for `η = a_p^m(ξ)`, normalized by
`(1/π) ∫₀^{2π} C_p^m(x, ξ)² dx = 1` and `C_p^m(0, ξ) > 0`. For all other `m` it is zero. -/
def inceC (p m : ℕ) (ξ : ℝ) (z : ℂ) : ℂ :=
  ∑ i, (inceCCoeff p m ξ i : ℂ) * Complex.cos ((p % 2 + 2 * i : ℕ) * z)

/-- **The Ince polynomial `S_p^m(z, ξ)`** (DLMF 28.31.11) for `0 < m ≤ p` of the parity of `p`: the
sum of sines solving Ince's equation for `η = b_p^m(ξ)`, normalized by
`(1/π) ∫₀^{2π} S_p^m(x, ξ)² dx = 1` and a positive derivative at `z = 0`. For all other `m` it is
zero. -/
def inceS (p m : ℕ) (ξ : ℝ) (z : ℂ) : ℂ :=
  ∑ i, (inceSCoeff p m ξ i : ℂ) * Complex.sin ((2 * i + 2 - p % 2 : ℕ) * z)

/-- `C_p^m(z, ξ)` as a sum of cosines. -/
theorem inceC_def (p m : ℕ) (ξ : ℝ) (z : ℂ) : inceC p m ξ z =
    ∑ i, (inceCCoeff p m ξ i : ℂ) * Complex.cos ((p % 2 + 2 * i : ℕ) * z) := (rfl)

/-- `S_p^m(z, ξ)` as a sum of sines. -/
theorem inceS_def (p m : ℕ) (ξ : ℝ) (z : ℂ) : inceS p m ξ z =
    ∑ i, (inceSCoeff p m ξ i : ℂ) * Complex.sin ((2 * i + 2 - p % 2 : ℕ) * z) := (rfl)

/-- `C_p^m(x, ξ)` is real for real `x`. -/
theorem inceC_ofReal (p m : ℕ) (ξ x : ℝ) : inceC p m ξ x =
    ((∑ i, inceCCoeff p m ξ i * Real.cos ((p % 2 + 2 * i : ℕ) * x) : ℝ) : ℂ) := by
  simp [inceC_def]

/-- `S_p^m(x, ξ)` is real for real `x`. -/
theorem inceS_ofReal (p m : ℕ) (ξ x : ℝ) : inceS p m ξ x =
    ((∑ i, inceSCoeff p m ξ i * Real.sin ((2 * i + 2 - p % 2 : ℕ) * x) : ℝ) : ℂ) := by
  simp [inceS_def]

/-- Outside the admissible indices the polynomial `inceS` vanishes. -/
@[simp]
theorem inceS_eq_zero_of_not_valid {p m : ℕ} (h : ¬ (0 < m ∧ m ≤ p ∧ m % 2 = p % 2)) (ξ : ℝ) :
    inceS p m ξ = 0 := by
  funext z
  simp [inceS_def, inceSCoeff_eq_zero_of_not_valid h]

/-- Outside the admissible indices the polynomial `inceC` vanishes. -/
@[simp]
theorem inceC_eq_zero_of_not_valid {p m : ℕ} (h : ¬ (m ≤ p ∧ m % 2 = p % 2)) (ξ : ℝ) :
    inceC p m ξ = 0 := by
  funext z
  simp [inceC_def, inceCCoeff_eq_zero_of_not_valid h]

/-- The defining properties of `inceCCoeff`. -/
theorem inceCCoeff_spec {p m : ℕ} (hm : m ≤ p) (hmp : m % 2 = p % 2) (ξ : ℝ) :
    inceCosMatrix p ξ *ᵥ inceCCoeff p m ξ =
      inceA p m ξ • inceCCoeff p m ξ ∧
    ∫ x in (0 : ℝ)..2 * Real.pi,
      (∑ i, inceCCoeff p m ξ i * Real.cos ((p % 2 + 2 * i : ℕ) * x)) ^ 2 = Real.pi ∧
    0 < ∑ i, inceCCoeff p m ξ i := by
  rw [inceCCoeff, dite_eq_left ⟨hm, hmp⟩]
  exact (exists_inceCosMatrix_mulVec_eq_inceA_smul hm hmp ξ).choose_spec

/-- The defining properties of `inceSCoeff`. -/
theorem inceSCoeff_spec {p m : ℕ} (hm₀ : 0 < m) (hm : m ≤ p) (hmp : m % 2 = p % 2)
    (ξ : ℝ) : inceSinMatrix p ξ *ᵥ inceSCoeff p m ξ =
      inceB p m ξ • inceSCoeff p m ξ ∧
    ∫ x in (0 : ℝ)..2 * Real.pi,
      (∑ i, inceSCoeff p m ξ i * Real.sin ((2 * i + 2 - p % 2 : ℕ) * x)) ^ 2 = Real.pi ∧
    0 < ∑ i, inceSCoeff p m ξ i * (2 * i + 2 - p % 2 : ℕ) := by
  rw [inceSCoeff, dite_eq_left ⟨hm₀, hm, hmp⟩]
  exact (exists_inceSinMatrix_mulVec_eq_inceB_smul hm₀ hm hmp ξ).choose_spec

/-- The coefficients satisfy the eigenvalue equation even at invalid indices. -/
theorem inceCosMatrix_mulVec_inceCCoeff (p m : ℕ) (ξ : ℝ) :
    inceCosMatrix p ξ *ᵥ inceCCoeff p m ξ = inceA p m ξ • inceCCoeff p m ξ := by
  by_cases h : m ≤ p ∧ m % 2 = p % 2
  · exact (inceCCoeff_spec h.1 h.2 ξ).1
  · simp [inceCCoeff, h]

/-- `C_p^m(·, ξ)` solves Ince's equation with `η = a_p^m(ξ)`. This needs no condition on `m`, since
`C_p^m` is zero unless `m ≤ p` has the parity of `p`. -/
theorem isInceSolution_inceC (p m : ℕ) (ξ : ℝ) :
    IsInceSolution ξ (inceA p m ξ) p (inceC p m ξ) := by
  apply isInceSolution_sum_cos_iff.2
  simpa only [RingHom.map_inceCosMatrix, ofRealHom_eq_coe] using
    map_ofReal_mulVec_eq_smul (inceCosMatrix_mulVec_inceCCoeff p m ξ)

/-- The coefficients satisfy the eigenvalue equation even at invalid indices. -/
theorem inceSinMatrix_mulVec_inceSCoeff (p m : ℕ) (ξ : ℝ) :
    inceSinMatrix p ξ *ᵥ inceSCoeff p m ξ = inceB p m ξ • inceSCoeff p m ξ := by
  by_cases h : 0 < m ∧ m ≤ p ∧ m % 2 = p % 2
  · exact (inceSCoeff_spec h.1 h.2.1 h.2.2 ξ).1
  · simp [inceSCoeff, h]

/-- `S_p^m(·, ξ)` solves Ince's equation with `η = b_p^m(ξ)`. This needs no condition on `m`, since
`S_p^m` is zero unless `0 < m ≤ p` has the parity of `p`. -/
theorem isInceSolution_inceS (p m : ℕ) (ξ : ℝ) :
    IsInceSolution ξ (inceB p m ξ) p (inceS p m ξ) := by
  apply isInceSolution_sum_sin_iff.2
  simpa only [RingHom.map_inceSinMatrix, ofRealHom_eq_coe] using
    map_ofReal_mulVec_eq_smul (inceSinMatrix_mulVec_inceSCoeff p m ξ)

/-- The value of the cosine polynomial at the origin is the sum of its coefficients. -/
theorem inceC_zero (p m : ℕ) (ξ : ℝ) :
    inceC p m ξ 0 = ((∑ i, inceCCoeff p m ξ i : ℝ) : ℂ) := by
  simp [inceC_def]

/-- The cosine polynomial has zero derivative at the origin. -/
@[simp]
theorem deriv_inceC_zero (p m : ℕ) (ξ : ℝ) : deriv (inceC p m ξ) 0 = 0 :=
  (hasDerivAt_sum_mul_ccos_zero (fun i ↦ (inceCCoeff p m ξ i : ℂ))
    (fun i ↦ ((p % 2 + 2 * i : ℕ) : ℂ))).deriv

/-- The sine polynomial vanishes at the origin. -/
@[simp]
theorem inceS_zero (p m : ℕ) (ξ : ℝ) : inceS p m ξ 0 = 0 := by
  simp [inceS_def]

/-- The derivative at the origin is the real sum of the coefficients weighted by frequency. -/
theorem deriv_inceS_zero (p m : ℕ) (ξ : ℝ) : deriv (inceS p m ξ) 0 =
    ((∑ i, inceSCoeff p m ξ i * (2 * i + 2 - p % 2 : ℕ) : ℝ) : ℂ) := by
  have h : HasDerivAt (inceS p m ξ) _ 0 := hasDerivAt_sum_mul_csin_zero _ _
  simp [h.deriv]

private theorem eq_coeff_of_sum_eq {ι : Type*} [Fintype ι] {M : Matrix ι ι ℂ}
    {ξ p : ℂ} {F : ι → ℂ → ℂ} {v u : ι → ℝ}
    (h : ∀ {μ : ℂ} {a : ι → ℂ}, IsInceSolution ξ μ p (fun z ↦ ∑ i, a i * F i z) →
      M *ᵥ a = μ • a)
    (he : (fun z ↦ ∑ i, (v i : ℂ) * F i z) = fun z ↦ ∑ i, (u i : ℂ) * F i z) :
    v = u := by
  let a := fun i ↦ (v i : ℂ) - u i
  have hz : (fun z ↦ ∑ i, a i * F i z) = 0 := by
    funext z
    simp only [a, sub_mul, sum_sub_distrib, congrFun he z, sub_self, Pi.zero_apply]
  have hm (μ : ℂ) : M *ᵥ a = μ • a := h (hz ▸ isInceSolution_zero ξ μ p)
  have ha : a = 0 := by simpa using (hm 1).symm.trans (hm 0)
  exact funext fun i ↦ ofReal_injective (sub_eq_zero.mp (congrFun ha i))

section Cosine

variable {p m : ℕ} (hm : m ≤ p) (hmp : m % 2 = p % 2) (ξ : ℝ)
include hm hmp

/-- **Normalization** (DLMF 28.31.12): `(1/π) ∫₀^{2π} C_p^m(x, ξ)² dx = 1`, for `m ≤ p` of the
parity of `p`. -/
theorem integral_inceC_sq :
    (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceC p m ξ x ^ 2 = 1 := by
  simp_rw [inceC_ofReal, ← ofReal_pow, intervalIntegral.integral_ofReal,
    (inceCCoeff_spec hm hmp ξ).2.1]
  exact one_div_mul_cancel (ofReal_ne_zero.2 Real.pi_ne_zero)

/-- `C_p^m(0, ξ) > 0` for `m ≤ p` of the parity of `p`. The value is real by `inceC_ofReal`. -/
theorem inceC_zero_re_pos : 0 < (inceC p m ξ 0).re := by
  rw [inceC_zero, ofReal_re]
  simpa using (inceCCoeff_spec hm hmp ξ).2.2

/-- **Uniqueness of `C_p^m(·, ξ)`.** For `m ≤ p` of the parity of `p`, a solution
`w` with `deriv w 0 = 0` for the parameter
`η = a_p^m(ξ)` satisfying `(1/π) ∫₀^{2π} w² = 1` and `Re w(0) > 0` is `C_p^m(·, ξ)`. -/
theorem eq_inceC {w : ℂ → ℂ} (hv : deriv w 0 = 0)
    (hw : IsInceSolution ξ (inceA p m ξ) p w)
    (hn : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, w x ^ 2 = 1) (h₀ : 0 < (w 0).re) :
    w = inceC p m ξ := by
  have hC₀ := inceC_zero_re_pos hm hmp ξ
  have hC : inceC p m ξ 0 ≠ 0 := fun h ↦ by simp [h] at hC₀
  set c := w 0 / inceC p m ξ 0
  have hwc : w = c • inceC p m ξ :=
    hw.eq_smul (isInceSolution_inceC p m ξ) (z₀ := 0)
      (div_mul_cancel₀ _ hC).symm (by simp [hv])
  exact eq_of_eq_smul_of_mul_integral_sq_eq_one hwc hn
    (integral_inceC_sq hm hmp ξ) h₀ hC₀
    (div_mul_cancel₀ _ hC).symm

/-- The eigenvalue equation, square integral and positive initial value determine
the cosine coefficients uniquely. -/
theorem eq_inceCCoeff {v : Fin (p / 2 + 1) → ℝ}
    (hv : inceCosMatrix p ξ *ᵥ v = inceA p m ξ • v)
    (hn : ∫ x in (0 : ℝ)..2 * Real.pi,
      (∑ i, v i * Real.cos ((p % 2 + 2 * i : ℕ) * x)) ^ 2 = Real.pi)
    (h₀ : 0 < ∑ i, v i) : v = inceCCoeff p m ξ := by
  apply eq_coeff_of_sum_eq (ξ := ξ) (p := p) (M := inceCosMatrix p (ξ : ℂ))
    (F := fun i z ↦ Complex.cos ((p % 2 + 2 * i : ℕ) * z))
    (fun h ↦ isInceSolution_sum_cos_iff.mp h)
  refine eq_inceC hm hmp ξ (hasDerivAt_sum_mul_ccos_zero _ _).deriv ?_ ?_ ?_
  · apply isInceSolution_sum_cos_iff.2
    simpa only [RingHom.map_inceCosMatrix, ofRealHom_eq_coe] using map_ofReal_mulVec_eq_smul hv
  · simp_rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_cos, ← ofReal_mul, ← ofReal_sum,
      ← ofReal_pow, intervalIntegral.integral_ofReal, hn]
    exact one_div_mul_cancel (ofReal_ne_zero.2 Real.pi_ne_zero)
  · simpa using h₀

end Cosine

section Sine

variable {p m : ℕ} (hm₀ : 0 < m) (hm : m ≤ p) (hmp : m % 2 = p % 2) (ξ : ℝ)
include hm₀ hm hmp

/-- **Normalization** (DLMF 28.31.12): `(1/π) ∫₀^{2π} S_p^m(x, ξ)² dx = 1`, for `0 < m ≤ p` of the
parity of `p`. -/
theorem integral_inceS_sq :
    (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, inceS p m ξ x ^ 2 = 1 := by
  simp_rw [inceS_ofReal, ← ofReal_pow, intervalIntegral.integral_ofReal,
    (inceSCoeff_spec hm₀ hm hmp ξ).2.1]
  exact one_div_mul_cancel (ofReal_ne_zero.2 Real.pi_ne_zero)

/-- The derivative of `S_p^m(·, ξ)` at `0` has positive real part, for `0 < m ≤ p` of the parity of
`p`. -/
theorem deriv_inceS_zero_re_pos : 0 < (deriv (inceS p m ξ) 0).re := by
  rw [deriv_inceS_zero, ofReal_re]
  exact (inceSCoeff_spec hm₀ hm hmp ξ).2.2

/-- **Uniqueness of `S_p^m(·, ξ)`.** For `0 < m ≤ p` of the parity of `p`, a solution
`w` with `w 0 = 0` for the parameter
`η = b_p^m(ξ)` satisfying `(1/π) ∫₀^{2π} w² = 1` and `Re w'(0) > 0` is `S_p^m(·, ξ)`. -/
theorem eq_inceS {w : ℂ → ℂ} (hv : w 0 = 0)
    (hw : IsInceSolution ξ (inceB p m ξ) p w)
    (hn : (1 / Real.pi : ℂ) * ∫ x in (0 : ℝ)..2 * Real.pi, w x ^ 2 = 1)
    (h₀ : 0 < (deriv w 0).re) : w = inceS p m ξ := by
  have hS := isInceSolution_inceS p m ξ
  have hS₀ := deriv_inceS_zero_re_pos hm₀ hm hmp ξ
  have hS₁ : deriv (inceS p m ξ) 0 ≠ 0 := fun h ↦ by simp [h] at hS₀
  set c := deriv w 0 / deriv (inceS p m ξ) 0
  have hwc : w = c • inceS p m ξ :=
    hw.eq_smul hS (z₀ := 0) (by simp [hv]) (div_mul_cancel₀ _ hS₁).symm
  exact eq_of_eq_smul_of_mul_integral_sq_eq_one hwc hn
    (integral_inceS_sq hm₀ hm hmp ξ) h₀ hS₀
    (div_mul_cancel₀ _ hS₁).symm

/-- The eigenvalue equation, square integral and positive initial derivative determine
the sine coefficients uniquely. -/
theorem eq_inceSCoeff {v : Fin ((p + 1) / 2) → ℝ}
    (hv : inceSinMatrix p ξ *ᵥ v = inceB p m ξ • v)
    (hn : ∫ x in (0 : ℝ)..2 * Real.pi,
      (∑ i, v i * Real.sin ((2 * i + 2 - p % 2 : ℕ) * x)) ^ 2 = Real.pi)
    (h₀ : 0 < ∑ i, v i * (2 * i + 2 - p % 2 : ℕ)) : v = inceSCoeff p m ξ := by
  apply eq_coeff_of_sum_eq (ξ := ξ) (p := p) (M := inceSinMatrix p (ξ : ℂ))
    (F := fun i z ↦ Complex.sin ((2 * i + 2 - p % 2 : ℕ) * z))
    (fun h ↦ isInceSolution_sum_sin_iff.mp h)
  refine eq_inceS hm₀ hm hmp ξ (by simp) ?_ ?_ ?_
  · apply isInceSolution_sum_sin_iff.2
    simpa only [RingHom.map_inceSinMatrix, ofRealHom_eq_coe] using map_ofReal_mulVec_eq_smul hv
  · simp_rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_sin, ← ofReal_mul, ← ofReal_sum,
      ← ofReal_pow, intervalIntegral.integral_ofReal, hn]
    exact one_div_mul_cancel (ofReal_ne_zero.2 Real.pi_ne_zero)
  · rw [(hasDerivAt_sum_mul_csin_zero _ _).deriv]
    simpa [← ofReal_natCast, ← ofReal_mul, ← ofReal_sum] using h₀

end Sine

/-! ## The cases `p = 0` and `p = 1` -/

/-- `a_0^0(ξ) = 0`: for `p = 0` the constants solve Ince's equation with `η = 0`. -/
@[simp]
theorem inceA_zero_zero (ξ : ℝ) : inceA 0 0 ξ = 0 := by
  obtain ⟨m, hm, -, h⟩ := exists_isInceSolution_sum_cos_iff (p := 0) (ξ := ξ) (η := 0) |>.1
    ⟨1, one_ne_zero, .mk (by simp) (by simp)⟩
  obtain rfl : m = 0 := by omega
  exact_mod_cast h.symm

/-- `a_1^1(ξ) = 1 + ξ`: for `p = 1` the function `cos z` solves Ince's equation with `η = 1 + ξ`. -/
@[simp]
theorem inceA_one_one (ξ : ℝ) : inceA 1 1 ξ = 1 + ξ := by
  have h := isRoot_charpoly_inceCosMatrix_iff ofRealHom (p := 1) (ξ := ξ) |>.2
    ⟨1, le_rfl, rfl, rfl⟩
  rw [inceCosMatrix_def, charpoly_jacobiMatrix, show 1 / 2 + 1 = 1 by norm_num,
    monicThreeTerm_one, root_X_sub_C] at h
  norm_num at h
  exact_mod_cast h.symm

/-- `b_1^1(ξ) = 1 - ξ`: for `p = 1` the function `sin z` solves Ince's equation with `η = 1 - ξ`. -/
@[simp]
theorem inceB_one_one (ξ : ℝ) : inceB 1 1 ξ = 1 - ξ := by
  have h := isRoot_charpoly_inceSinMatrix_iff ofRealHom (p := 1) (ξ := ξ) |>.2
    ⟨1, one_pos, le_rfl, rfl, rfl⟩
  rw [inceSinMatrix_def, charpoly_jacobiMatrix, show (1 + 1) / 2 = 1 by norm_num,
    monicThreeTerm_one, root_X_sub_C] at h
  norm_num at h
  exact_mod_cast h.symm

/-- The degree-zero cosine polynomial is the positive normalized constant. -/
@[simp]
theorem inceC_zero_zero (ξ : ℝ) : inceC 0 0 ξ = fun _ ↦ (1 / Real.sqrt 2 : ℂ) := by
  have h : (fun _ ↦ 1 / Real.sqrt 2) = inceCCoeff 0 0 ξ := by
    apply eq_inceCCoeff le_rfl rfl
    · ext i
      fin_cases i
      norm_num [mulVec, dotProduct, show 0 / 2 + 1 = 1 by decide,
        inceCosMatrix, jacobiMatrix_apply]
    · norm_num [intervalIntegral.integral_const, div_pow, Real.sq_sqrt]
    · simp
  funext z
  simp [inceC_def, ← h]

/-- The normalized degree-one cosine polynomial is the cosine function. -/
@[simp]
theorem inceC_one_one (ξ : ℝ) : inceC 1 1 ξ = Complex.cos := by
  have h : (fun _ ↦ 1) = inceCCoeff 1 1 ξ := by
    apply eq_inceCCoeff le_rfl rfl
    · ext i
      fin_cases i
      norm_num [mulVec, dotProduct, show 1 / 2 + 1 = 1 by decide,
        inceCosMatrix, jacobiMatrix_apply]
    · norm_num [integral_cos_sq, Real.sin_two_pi]
    · norm_num
  funext z
  norm_num [inceC_def, ← h]

/-- The normalized degree-one sine polynomial is the sine function. -/
@[simp]
theorem inceS_one_one (ξ : ℝ) : inceS 1 1 ξ = Complex.sin := by
  have h : (fun _ ↦ 1) = inceSCoeff 1 1 ξ := by
    apply eq_inceSCoeff one_pos le_rfl rfl
    · ext i
      fin_cases i
      norm_num [mulVec, dotProduct, show (1 + 1) / 2 = 1 by decide,
        inceSinMatrix, jacobiMatrix_apply]
    · norm_num [integral_sin_sq, Real.sin_two_pi]
    · norm_num
  funext z
  norm_num [inceS_def, ← h]

end

end TauCeti
