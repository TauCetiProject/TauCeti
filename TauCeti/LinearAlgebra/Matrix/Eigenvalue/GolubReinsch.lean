/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Bidiagonal
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.ImplicitQ

/-!
# The Golub–Reinsch step

The Gram matrix of the new bidiagonal factor agrees with a shifted QR step on the
original Gram matrix up to diagonal phases. At an eigenvalue shift, the first column
of the shifted matrix determines the deflation without an explicit QR factorization.

The input `J` can be rectangular. The left factor satisfies `S * Sᴴ * J = J`, as it does
when the columns of `S` form an orthonormal basis of the column space of `J`.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer,
  2002, §6.7, pp. 437–440.
-/

public section

open Matrix

namespace TauCeti

variable {𝕜 ι : Type*} [NormedField 𝕜] [StarRing 𝕜] [CStarRing 𝕜] [Fintype ι] {m n : ℕ}
    {J : Matrix ι (Fin (n + 1)) 𝕜} {S : Matrix ι (Fin m) 𝕜}
    {Q R T : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}

/-- **The Golub–Reinsch step.** Suppose the right transformation starts in the direction
of the first column of the shifted QR factor and the new factor is upper bidiagonal.
Then the right transformation and the new Gram matrix agree with the QR factor and
the shifted QR step, respectively, up to the same diagonal phases. -/
theorem exists_phase_conjTranspose_mul_self_eq_shiftedQRStep
    (hM : (Jᴴ * J).IsUnreducedHessenberg) (k : 𝕜)
    (hQ : Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) (hR : R.IsUpperTriangular)
    (hQR : Jᴴ * J - k • 1 = Q * R) (hS : S * Sᴴ * J = J)
    (hT : T ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) (σ : 𝕜)
    (hcol : ∀ i, T i 0 = σ * Q i 0) (hB : (Sᴴ * J * T).IsUpperBidiagonal) :
    ∃ d : Fin (n + 1) → 𝕜, (∀ i, ‖d i‖ = 1) ∧ T = Q * diagonal d ∧
      (Sᴴ * J * T)ᴴ * (Sᴴ * J * T) = (diagonal d)ᴴ * (R * Q + k • 1) * diagonal d := by
  have h : (Sᴴ * J * T)ᴴ * (Sᴴ * J * T) = Tᴴ * (Jᴴ * J) * T := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc S Sᴴ, ← Matrix.mul_assoc (S * Sᴴ) J, hS]
  rw [h]
  refine exists_phase_eq_shiftedQRStep hM k hQ hR hQR hT ?_ σ hcol
  rw [← h]
  exact (hB.isTridiagonal_conjTranspose_mul hB).isUpperHessenberg

/-- At an eigenvalue shift the new Gram matrix has last row `k eₙᵀ`. It suffices to align
the first column of the right transformation with the first column of the shifted matrix:
no QR factorization needs to be supplied. -/
theorem conjTranspose_mul_self_apply_last_of_golubReinsch
    {K : Type*} [Field K] [StarRing K]
    {J : Matrix ι (Fin (n + 1)) K} {S : Matrix ι (Fin m) K}
    {T : Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hM : (Jᴴ * J).IsUnreducedHessenberg) (k : K) (hS : S * Sᴴ * J = J)
    (hT : T ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) K)) (σ : K)
    (hcol : ∀ i, (Jᴴ * J - k • 1 : Matrix (Fin (n + 1)) (Fin (n + 1)) K) i 0 = σ * T i 0)
    (hB : (Sᴴ * J * T).IsUpperBidiagonal)
    (hk : (Jᴴ * J - k • 1).det = 0) :
    ((Sᴴ * J * T)ᴴ * (Sᴴ * J * T)) (Fin.last n) = Pi.single (Fin.last n) k := by
  have h : (Sᴴ * J * T)ᴴ * (Sᴴ * J * T) = Tᴴ * (Jᴴ * J) * T := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc S Sᴴ, ← Matrix.mul_assoc (S * Sᴴ) J, hS]
  let R := Tᴴ * (Jᴴ * J - k • 1)
  have hTT : T * Tᴴ = 1 := Unitary.mul_star_self_of_mem hT
  have hQR : Jᴴ * J - k • 1 = T * R := by
    dsimp only [R]
    rw [← Matrix.mul_assoc, hTT, Matrix.one_mul]
  have hstep := shiftedQRStep_eq_conjTranspose_mul_mul k hT hQR
  -- The two Hessenberg forms determine the triangular factor by intertwining.
  have hK : (Tᴴ * (Jᴴ * J) * T).IsUpperHessenberg := by
    rw [← h]
    exact (hB.isTridiagonal_conjTranspose_mul hB).isUpperHessenberg
  have hKR : Tᴴ * (Jᴴ * J) * T * R = R * (Jᴴ * J) := by
    rw [← hstep, Matrix.add_mul, Matrix.mul_assoc, ← hQR]
    simp [Matrix.mul_sub]
  have hR0 (i : Fin (n + 1)) (hi : i ≠ 0) : R i 0 = 0 := by
    have ht : Tᴴ * T = 1 := Unitary.star_mul_self_of_mem hT
    calc
      R i 0 = σ * (Tᴴ * T) i 0 := by
        simp only [R, Matrix.mul_apply, hcol, Finset.mul_sum, mul_left_comm σ]
      _ = 0 := by rw [ht, one_apply_ne hi, mul_zero]
  have hR := hK.isUpperTriangular_of_mul_eq_mul hM.isUpperHessenberg hKR hR0
    (fun i j hij _ ↦ (isUnreducedHessenberg_fin_iff.mp hM).2 i j hij)
  rw [h, ← hstep]
  exact hM.shiftedQRStep_apply_last_of_det_eq_zero k
    (det_ne_zero_of_right_inverse hTT) hR hQR hk

end TauCeti
