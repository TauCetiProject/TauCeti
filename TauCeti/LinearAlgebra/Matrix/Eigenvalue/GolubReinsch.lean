/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Bidiagonal.Basic
public import TauCeti.LinearAlgebra.Matrix.Eigenvalue.ImplicitQ

/-!
# The Golub–Reinsch step

Suppose the original Gram matrix `Jᴴ * J` is unreduced Hessenberg. If a unitary right
transformation starts in the direction of the shifted QR factor's first column and
restores upper bidiagonal form with the left transformation, the new Gram matrix agrees
with the shifted QR step up to diagonal phases. At an eigenvalue shift, alignment with
the first column of the shifted Gram matrix suffices for deflation without explicit QR data.

The input `J` can be rectangular. The left factor satisfies `S * Sᴴ * J = J`, as it does
when the columns of `S` form an orthonormal basis of the column space of `J`.

## References

* J. Stoer and R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer,
  2002, §6.7, pp. 437–440.
-/

public section

open Matrix

namespace TauCeti

private theorem gram_eq_and_isUpperHessenberg
    {K ι : Type*} [NonUnitalSemiring K] [StarRing K] [Fintype ι] {m n : ℕ}
    {J : Matrix ι (Fin n) K} {S : Matrix ι (Fin m) K} {T : Matrix (Fin n) (Fin n) K}
    (hS : S * Sᴴ * J = J) (hB : (Sᴴ * J * T).IsUpperBidiagonal) :
    (Sᴴ * J * T)ᴴ * (Sᴴ * J * T) = Tᴴ * (Jᴴ * J) * T ∧
      (Tᴴ * (Jᴴ * J) * T).IsUpperHessenberg := by
  have h : (Sᴴ * J * T)ᴴ * (Sᴴ * J * T) = Tᴴ * (Jᴴ * J) * T := by
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc S Sᴴ, ← Matrix.mul_assoc (S * Sᴴ) J, hS]
  refine ⟨h, ?_⟩
  rw [← h]
  exact (hB.isTridiagonal_conjTranspose_mul hB).isUpperHessenberg

variable {𝕜 ι : Type*} [NormedField 𝕜] [StarRing 𝕜] [CStarRing 𝕜] [Fintype ι] {m n : ℕ}
    {J : Matrix ι (Fin (n + 1)) 𝕜} {S : Matrix ι (Fin m) 𝕜}
    {Q R T : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}

/-- **The Golub–Reinsch step.** Suppose `Jᴴ * J` is unreduced Hessenberg and
`Jᴴ * J - k • 1 = Q * R` is a QR factorization. If the first column of the unitary `T`
is a multiple of that of `Q`, `S * Sᴴ * J = J` and `Sᴴ * J * T` is upper bidiagonal,
then `T` and the new Gram matrix agree with `Q` and the shifted QR step, respectively,
up to the same diagonal phases. -/
theorem exists_phase_conjTranspose_mul_self_eq_shiftedQRStep
    (hM : (Jᴴ * J).IsUnreducedHessenberg) (k : 𝕜)
    (hQ : Q ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) (hR : R.IsUpperTriangular)
    (hQR : Jᴴ * J - k • 1 = Q * R) (hS : S * Sᴴ * J = J)
    (hT : T ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) (σ : 𝕜)
    (hcol : ∀ i, T i 0 = σ * Q i 0) (hB : (Sᴴ * J * T).IsUpperBidiagonal) :
    ∃ d : Fin (n + 1) → 𝕜, (∀ i, ‖d i‖ = 1) ∧ T = Q * diagonal d ∧
      (Sᴴ * J * T)ᴴ * (Sᴴ * J * T) = (diagonal d)ᴴ * (R * Q + k • 1) * diagonal d := by
  obtain ⟨h, hK⟩ := gram_eq_and_isUpperHessenberg hS hB
  rw [h]
  exact exists_phase_eq_shiftedQRStep hM k hQ hR hQR hT hK σ hcol

/-- Suppose `Jᴴ * J` is unreduced Hessenberg with eigenvalue `k`, `S * Sᴴ * J = J`,
`T` is unitary and `Sᴴ * J * T` is upper bidiagonal. If the first column of
`Jᴴ * J - k • 1` is a multiple of that of `T`, the new Gram matrix has last row
`(0, …, 0, k)`. No QR factorization needs to be supplied. -/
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
  obtain ⟨h, hK⟩ := gram_eq_and_isUpperHessenberg hS hB
  rw [h]
  exact hM.implicitQRStep_apply_last_of_det_eq_zero k hT hK σ hcol hk

end TauCeti
