/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Basic
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.HessenbergQRStep
import TauCeti.Analysis.Matrix.Triangular

/-!
# The implicit Q theorem

Let `Qᴴ * A * Q` be a reduction of a square matrix `A` to upper Hessenberg form by a unitary `Q`.
If the subdiagonal entries of `Qᴴ * A * Q` other than the last one are nonzero, then the first
column of `Q` determines `Q` up to the phases of its columns, and the Hessenberg matrix
`Qᴴ * A * Q` up to similarity by a diagonal unitary matrix. This is what makes the
implicitly shifted QR algorithm work: a step may be computed by any unitary `U` whose first column
is that of the explicit QR factor and which restores Hessenberg form.

The proof compares columns. With `H = Qᴴ * A * Q`, `K = Uᴴ * A * U` and `W = Uᴴ * Q`, the matrix
`W` intertwines, `K * W = W * H`, and its first column is a multiple of `e₀`. Column `j` of the
intertwining relation expresses `W i (j + 1) * H (j + 1) j` through the columns `0, …, j` of `W`,
so `W` is upper triangular column by column, the subdiagonal entries `H (j + 1) j` with
`j + 1 < n` being nonzero (`Matrix.IsUpperHessenberg.isUpperTriangular_of_mul_eq_mul`). The last
column of a square matrix is upper triangular for free, so the last subdiagonal entry is not
needed. A unitary upper triangular matrix is diagonal.

## Main results

* `TauCeti.exists_phase_eq_mul_of_isUpperHessenberg`: **the implicit Q theorem.** If `Qᴴ * A * Q`
  and `Uᴴ * A * U` are upper Hessenberg for unitary `Q`, `U`, the subdiagonal entries of
  `Qᴴ * A * Q` other than the last one are nonzero, and the first column of `U` is a multiple of
  that of `Q`, then `U = Q * S` for a phase matrix `S = diagonal s`, `‖s i‖ = 1`, and
  `Uᴴ * A * U = Sᴴ * (Qᴴ * A * Q) * S`.
* `TauCeti.exists_phase_eq_shiftedQRStep`: **the implicitly shifted QR step.** For an unreduced
  Hessenberg `H`, any shift `k` and `H - k • 1 = Q * R` with `Q` unitary and `R` upper triangular,
  a unitary `U` whose first column is a multiple of that of `Q` and with `Uᴴ * H * U` upper
  Hessenberg satisfies `U = Q * S` and `Uᴴ * H * U = Sᴴ * (R * Q + k • 1) * S` for a phase matrix
  `S`. This holds also when `k` is an eigenvalue of `H`; for order at least two the step then
  deflates (`Matrix.IsUnreducedHessenberg.shiftedQRStep_apply_last_of_det_eq_zero`).
* `Matrix.IsUnreducedHessenberg.implicitQRStep_apply_last_of_det_eq_zero`: at an
  eigenvalue shift, alignment with the first column of `H - k • 1` suffices for deflation
  under a unitary similarity restoring upper Hessenberg form, even without QR data.

## References

* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  Theorem (6.6.5.1), pp. 426–427, and p. 433.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Theorem 4.9, p. 167.
* B. N. Parlett, *The Symmetric Eigenvalue Problem*, SIAM, 1998, Theorem 7.2.1, p. 121.
-/

public section

open Matrix

namespace TauCeti

variable {𝕜 : Type*} [NormedField 𝕜] [StarRing 𝕜] [CStarRing 𝕜] {n : ℕ}

/-- **The implicit Q theorem.** Let `Q` and `U` be unitary of order `n + 1` with `Qᴴ * A * Q`
and `Uᴴ * A * U` upper Hessenberg, let the subdiagonal entries `(Qᴴ * A * Q) i j`, `i = j + 1`,
with `i < n` be nonzero (the last one may vanish), and let the first column of `U` be `σ` times
that of `Q`. Then `U = Q * S` for a phase matrix `S = diagonal s`, `‖s i‖ = 1`, and
`Uᴴ * A * U = Sᴴ * (Qᴴ * A * Q) * S`. The factor `σ` is unimodular, since both columns are unit
vectors. -/
theorem exists_phase_eq_mul_of_isUpperHessenberg {A Q U : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (hQ : Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜))
    (hU : U ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜))
    (hH : (Qᴴ * A * Q).IsUpperHessenberg) (hK : (Uᴴ * A * U).IsUpperHessenberg)
    (hsub : ∀ i j : Fin (n + 1), i.val = j.val + 1 → i.val < n → (Qᴴ * A * Q) i j ≠ 0)
    (σ : 𝕜) (hcol : ∀ i, U i 0 = σ * Q i 0) :
    ∃ s : Fin (n + 1) → 𝕜, (∀ i, ‖s i‖ = 1) ∧ U = Q * diagonal s ∧
      Uᴴ * A * U = (diagonal s)ᴴ * (Qᴴ * A * Q) * diagonal s := by
  have hQQ : Q * Qᴴ = 1 := Unitary.mul_star_self_of_mem hQ
  have hUU : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hU
  -- `W = Uᴴ * Q` is unitary and intertwines the two Hessenberg forms.
  set W := Uᴴ * Q with hWdef
  have hWu : W ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :=
    mul_mem (Unitary.star_mem hU) hQ
  have hKW : Uᴴ * A * U * W = W * (Qᴴ * A * Q) := by
    simp only [hWdef, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, ← Matrix.mul_assoc Q Qᴴ, hUU,
      hQQ, Matrix.one_mul]
  -- The first column of `W` is a multiple of `e₀`: `σ * W i 0 = (Uᴴ * U) i 0`.
  have hσW (i : Fin (n + 1)) : σ * W i 0 = (Uᴴ * U) i 0 := by
    simp only [hWdef, Matrix.mul_apply, hcol, Finset.mul_sum, mul_left_comm σ]
  have hUU' : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hU
  have hσ : σ ≠ 0 := by
    rintro rfl
    simpa [hUU'] using hσW 0
  have hW0 (i : Fin (n + 1)) (hi : i ≠ 0) : W i 0 = 0 := by
    have := hσW i
    rwa [hUU', one_apply_ne hi, mul_eq_zero, or_iff_right hσ] at this
  -- So `W` is upper triangular, hence diagonal since it is unitary.
  have hWt := hK.isUpperTriangular_of_mul_eq_mul hH hKW hW0 hsub
  obtain ⟨hWd, hWn⟩ := diagonal_diag_eq_and_norm_eq_one_of_mem_unitary_of_isUpperTriangular hWu hWt
  refine ⟨star W.diag, fun i ↦ by simpa using hWn i, ?_, ?_⟩
  · rw [← diagonal_conjTranspose, hWd, hWdef, conjTranspose_mul, conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, hQQ, Matrix.one_mul]
  · rw [← diagonal_conjTranspose, hWd, conjTranspose_conjTranspose, ← hKW,
      Matrix.mul_assoc (Uᴴ * A * U), ← star_eq_conjTranspose W, Unitary.mul_star_self_of_mem hWu,
      Matrix.mul_one]

/-- **The implicitly shifted QR step.** Let `H` be unreduced Hessenberg of order `n + 1`, `k` any
shift and `H - k • 1 = Q * R` with `Q` unitary and `R` upper triangular. If `U` is unitary, its
first column is `σ` times that of `Q` and `Uᴴ * H * U` is upper Hessenberg, then `U = Q * S` and
`Uᴴ * H * U = Sᴴ * (R * Q + k • 1) * S` for a phase matrix `S = diagonal s`, `‖s i‖ = 1`. The
shift `k` may be an eigenvalue of `H`. If moreover `n > 0`, then the last subdiagonal entry of the
step `R * Q + k • 1`, and no other, vanishes; see
`Matrix.IsUnreducedHessenberg.shiftedQRStep_apply_last_of_det_eq_zero` for this deflation. -/
theorem exists_phase_eq_shiftedQRStep {H Q R U : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (hH : H.IsUnreducedHessenberg) (k : 𝕜)
    (hQ : Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) (hR : R.IsUpperTriangular)
    (hQR : H - k • 1 = Q * R) (hU : U ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜))
    (hK : (Uᴴ * H * U).IsUpperHessenberg) (σ : 𝕜) (hcol : ∀ i, U i 0 = σ * Q i 0) :
    ∃ s : Fin (n + 1) → 𝕜, (∀ i, ‖s i‖ = 1) ∧ U = Q * diagonal s ∧
      Uᴴ * H * U = (diagonal s)ᴴ * (R * Q + k • 1) * diagonal s := by
  rw [TauCeti.shiftedQRStep_eq_conjTranspose_mul_mul k hQ hQR]
  refine exists_phase_eq_mul_of_isUpperHessenberg hQ hU ?_ hK ?_ σ hcol <;>
    rw [← TauCeti.shiftedQRStep_eq_conjTranspose_mul_mul k hQ hQR]
  · exact hH.isUpperHessenberg_shiftedQRStep k hR hQR
  · -- the subdiagonal entries but the last are those of the leading block of order `n`
    intro i j hij hin
    have hsub := hH.isUnreducedHessenberg_submatrix_castSucc_shiftedQRStep k hR hQR
    have hne := (isUnreducedHessenberg_fin_iff.1 hsub).2 ⟨i.val, hin⟩ ⟨j.val, by omega⟩ hij
    simpa only [submatrix_apply, Fin.castSucc_mk] using hne

end TauCeti

/-- **Implicit deflation.** Let `H` be unreduced Hessenberg and `k` an eigenvalue.
If `T` is unitary, `Tᴴ * H * T` is upper Hessenberg and the first column of `H - k • 1`
is a multiple of that of `T`, the last row of `Tᴴ * H * T` is `(0, …, 0, k)`.
Neither Hermitian symmetry nor a QR factorization is required. -/
theorem Matrix.IsUnreducedHessenberg.implicitQRStep_apply_last_of_det_eq_zero
    {K : Type*} [Field K] [StarRing K] {n : ℕ}
    {H T : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hH : H.IsUnreducedHessenberg) (k : K)
    (hT : T ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K))
    (hK : (Tᴴ * H * T).IsUpperHessenberg) (σ : K)
    (hcol : ∀ i, (H - k • 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i 0 = σ * T i 0)
    (hk : (H - k • 1).det = 0) :
    (Tᴴ * H * T) (Fin.last n) = Pi.single (Fin.last n) k := by
  let R := Tᴴ * (H - k • 1)
  have hTT : T * Tᴴ = 1 := Unitary.mul_star_self_of_mem hT
  have hQR : H - k • 1 = T * R := by
    dsimp only [R]
    rw [← Matrix.mul_assoc, hTT, Matrix.one_mul]
  have hstep := TauCeti.shiftedQRStep_eq_conjTranspose_mul_mul k hT hQR
  -- The intertwiner R has first column σ e₀, hence it is upper triangular.
  have hKR : Tᴴ * H * T * R = R * H := by
    rw [← hstep, Matrix.add_mul, Matrix.mul_assoc, ← hQR]
    simp [Matrix.mul_sub]
  have hR0 (i : Fin (n + 1)) (hi : i ≠ 0) : R i 0 = 0 := by
    have ht : Tᴴ * T = 1 := Unitary.star_mul_self_of_mem hT
    calc
      R i 0 = σ * (Tᴴ * T) i 0 := by
        simp only [R, Matrix.mul_apply, hcol, Finset.mul_sum, mul_left_comm σ]
      _ = 0 := by rw [ht, one_apply_ne hi, mul_zero]
  have hR := hK.isUpperTriangular_of_mul_eq_mul hH.isUpperHessenberg hKR hR0
    (fun i j hij _ ↦ (isUnreducedHessenberg_fin_iff.mp hH).2 i j hij)
  rw [← hstep]
  exact hH.shiftedQRStep_apply_last_of_det_eq_zero k
    (det_ne_zero_of_right_inverse hTT) hR hQR hk
