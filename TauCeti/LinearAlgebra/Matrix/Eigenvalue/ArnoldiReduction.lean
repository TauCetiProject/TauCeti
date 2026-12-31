/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.LinearAlgebra.Matrix.Arnoldi
import TauCeti.LinearAlgebra.Matrix.Eigenvalue.ImplicitQ
import TauCeti.LinearAlgebra.Matrix.Eigenvalue.KrylovMatrix

/-!
# Arnoldi as a Hessenberg reduction

When the grade of `b` is the full order `n` of the square matrix `A`, that is
`dim K_n(A, b) = n`, the Arnoldi process does not break down before its last step: the Arnoldi
basis `Q = arnoldiBasis A b n` is a unitary matrix with first column `b / ‖b‖`, and
`Qᴴ A Q = H_n = lanczosMatrix A b n` is an unreduced upper Hessenberg matrix. So the Arnoldi
process computes a unitary reduction of `A` to Hessenberg form.

Conversely, let `Uᴴ A U` be a unitary reduction to upper Hessenberg form where the first column
of `U` is a multiple `σ b / ‖b‖` of the normalized starting vector (necessarily `‖σ‖ = 1`). It
is unreduced exactly when the grade of `b` is full, and it is then the Arnoldi reduction up to
the phases of the columns: `U = Q S` and `Uᴴ A U = Sᴴ H_n S` for a diagonal unitary `S`.

The grade condition holds over any integral domain with involution
(`Matrix.finrank_krylov_eq_iff_isUnreducedHessenberg`); the comparison with `Q` is the implicit
Q theorem (`TauCeti.exists_phase_eq_mul_of_isUpperHessenberg`).

## Main results

* `Matrix.arnoldiBasis_apply_zero`: the first column of the Arnoldi basis is `b / ‖b‖`.
* `Matrix.arnoldiBasis_mem_unitary`: at full grade the Arnoldi basis is unitary.
* `Matrix.arnoldiBasis_isUnreducedHessenberg`: at full grade the Arnoldi basis `Q` is unitary
  with first column `b / ‖b‖`, and `Qᴴ A Q = H_n` is unreduced upper Hessenberg.
* `Matrix.eq_arnoldiBasis_mul_phase`: a unitary Hessenberg reduction with first column
  `σ b / ‖b‖` is unreduced exactly at full grade, and is then the Arnoldi reduction
  up to a phase matrix.

## References

* L. N. Trefethen, D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Lecture 26, p. 196,
  (33.6)–(33.7), p. 253, and Theorem 33.1, p. 255.
-/

public section

open Module

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The first column of the Arnoldi basis is the normalized starting vector `b / ‖b‖` (and `0`
when `b = 0`). -/
theorem arnoldiBasis_apply_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι 𝕜)
    (b : ι → 𝕜) (m : ℕ) (i : ι) :
    arnoldiBasis A b (m + 1) i 0 = b i / (energyNorm 1 b : 𝕜) := by
  rw [arnoldiBasis_apply, Fin.val_zero, lanczosVec_zero, energyNorm_one, Pi.smul_apply,
    smul_eq_mul, div_eq_inv_mul]

variable {n : ℕ}

/-- If the grade of `b` is the order `n` of `A`, the Arnoldi basis `Q = arnoldiBasis A b n` is a
unitary matrix. -/
theorem arnoldiBasis_mem_unitary {A : Matrix (Fin n) (Fin n) 𝕜} {b : Fin n → 𝕜}
    (hb : finrank 𝕜 (krylov A b n) = n) :
    arnoldiBasis A b n ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) :=
  mem_unitaryGroup_iff'.2 (conjTranspose_arnoldiBasis_mul_arnoldiBasis hb)

/-- **Arnoldi is a Hessenberg reduction.** If the grade of `b` is the full order `n + 1`, the
Arnoldi basis `Q` is unitary with first column `b / ‖b‖`, and `Qᴴ A Q = H_(n+1)` is an unreduced
upper Hessenberg matrix. -/
theorem arnoldiBasis_isUnreducedHessenberg (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
    (b : Fin (n + 1) → 𝕜) (hb : finrank 𝕜 (krylov A b (n + 1)) = n + 1) :
    arnoldiBasis A b (n + 1) ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) ∧
      (∀ i, arnoldiBasis A b (n + 1) i 0 = b i / (energyNorm 1 b : 𝕜)) ∧
      (arnoldiBasis A b (n + 1))ᴴ * A * arnoldiBasis A b (n + 1) = lanczosMatrix A b (n + 1) ∧
      (lanczosMatrix A b (n + 1)).IsUnreducedHessenberg :=
  ⟨arnoldiBasis_mem_unitary hb, arnoldiBasis_apply_zero A b n, (lanczosMatrix_eq A b _).symm,
    lanczosMatrix_isUnreducedHessenberg hb⟩

/-- **Uniqueness of Hessenberg reductions.** Let `U` be unitary with first column `σ b / ‖b‖`
and `Uᴴ A U` upper Hessenberg. Then `Uᴴ A U` is unreduced exactly when the grade of `b` is the
full order `n + 1`, and in that case `U = Q S` for the Arnoldi basis `Q` and a phase matrix
`S = diagonal s`, `‖s i‖ = 1`, with `Uᴴ A U = Sᴴ H_(n+1) S`. No hypothesis on `σ` is needed:
since the first column of `U` is a unit vector, `b ≠ 0` and `‖σ‖ = 1`. -/
theorem eq_arnoldiBasis_mul_phase (A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
    (b : Fin (n + 1) → 𝕜) {U : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜}
    (hU : U ∈ unitary (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)) (σ : 𝕜)
    (hcol : ∀ i, U i 0 = σ * (b i / (energyNorm 1 b : 𝕜)))
    (hH : (Uᴴ * A * U).IsUpperHessenberg) :
    (finrank 𝕜 (krylov A b (n + 1)) = n + 1 ↔ (Uᴴ * A * U).IsUnreducedHessenberg) ∧
      ((Uᴴ * A * U).IsUnreducedHessenberg →
        ∃ s : Fin (n + 1) → 𝕜, (∀ i, ‖s i‖ = 1) ∧ U = arnoldiBasis A b (n + 1) * diagonal s ∧
          Uᴴ * A * U = (diagonal s)ᴴ * lanczosMatrix A b (n + 1) * diagonal s) := by
  have hiff := finrank_krylov_eq_iff_isUnreducedHessenberg A hU (σ / (energyNorm 1 b : 𝕜))
    (b := b) (fun i ↦ by rw [hcol, mul_div_left_comm, mul_comm]) hH
  refine ⟨hiff, fun hK ↦ ?_⟩
  -- At full grade the Arnoldi reduction is unreduced, and the implicit Q theorem compares it
  -- with `U`.
  obtain ⟨hQ, hQ0, hQH, hHu⟩ := arnoldiBasis_isUnreducedHessenberg A b (hiff.2 hK)
  have hsub : ∀ i j : Fin (n + 1), i.val = j.val + 1 → i.val < n →
      ((arnoldiBasis A b (n + 1))ᴴ * A * arnoldiBasis A b (n + 1)) i j ≠ 0 := fun i j hij _ ↦ by
    rw [hQH]
    exact (isUnreducedHessenberg_fin_iff.1 hHu).2 i j hij
  rw [← hQH]
  exact TauCeti.exists_phase_eq_mul_of_isUpperHessenberg hQ hU (hQH ▸ hHu.isUpperHessenberg) hH
    hsub σ fun i ↦ by rw [hcol, hQ0]

end Matrix
