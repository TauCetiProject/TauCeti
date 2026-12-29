/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.LinearAlgebra.Matrix.Arnoldi

/-!
# Euclidean norm in Arnoldi coordinates

On the Krylov space `K_k(A, r)`, the coordinate map `v ↦ Q_kᴴ v` preserves the Euclidean norm
(`Matrix.energyNorm_one_conjTranspose_arnoldiBasis_mulVec`). This holds even when the Arnoldi
columns are dependent, since `Q_k Q_kᴴ` acts as the identity on that space.

For any Arnoldi coefficients, `Matrix.energyNorm_one_sub_mulVec_arnoldiBasis` equates
the norm of the full residual with that of the reduced Hessenberg residual.

## References

* L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*, SIAM, 1997,
  Lecture 35, equations (35.3)–(35.6).
-/

public section

open scoped Matrix

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Taking Arnoldi coordinates preserves the Euclidean norm on the Krylov space
regardless of its dimension. -/
theorem energyNorm_one_conjTranspose_arnoldiBasis_mulVec {A : Matrix ι ι 𝕜} {r v : ι → 𝕜}
    {k : ℕ} (hv : v ∈ krylov A r k) :
    energyNorm 1 ((arnoldiBasis A r k)ᴴ *ᵥ v) = energyNorm 1 v := by
  rw [← energyNorm_mul_mul_conjTranspose, Matrix.mul_one, energyNorm_def, ← mulVec_mulVec,
    arnoldiBasis_mulVec_conjTranspose_mulVec hv, energyNorm_def, one_mulVec]

/-- The norm of the residual associated to any Arnoldi coefficients is exactly
the norm of the residual in the reduced Hessenberg least-squares problem. -/
theorem energyNorm_one_sub_mulVec_arnoldiBasis (A : Matrix ι ι 𝕜) (r : ι → 𝕜)
    {k : ℕ} (y : Fin k → 𝕜) :
    energyNorm 1 (r - A *ᵥ (arnoldiBasis A r k *ᵥ y)) =
      energyNorm 1 ((energyNorm 1 r : 𝕜) • Pi.single 0 1 - arnoldiMatrix A r k *ᵥ y) := by
  have hy : arnoldiBasis A r k *ᵥ y ∈ krylov A r k := by
    simpa using (sub_mem_krylov_iff_exists_arnoldiBasis_mulVec A r k _ 0).2
      ⟨y, (zero_add _).symm⟩
  have hv := (krylov A r (k + 1)).sub_mem (self_mem_krylov (Nat.succ_pos k))
    (mulVec_mem_krylov_succ hy)
  rw [← energyNorm_one_conjTranspose_arnoldiBasis_mulVec hv, mulVec_sub,
    conjTranspose_arnoldiBasis_mulVec_self, ← energyNorm_one r, mulVec_mulVec, mulVec_mulVec,
    arnoldiMatrix_eq]

end Matrix
