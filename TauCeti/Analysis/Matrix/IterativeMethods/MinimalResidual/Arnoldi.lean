/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.EnergyNorm
public import TauCeti.Analysis.Matrix.IterativeMethods.MinimalResidual
public import TauCeti.LinearAlgebra.Matrix.Arnoldi

/-!
# GMRES as a Hessenberg least-squares problem

At step `k` of GMRES the full residual and a vector with `k + 1` entries have the same
Euclidean norm. The smaller problem uses the extended Arnoldi matrix and the length
of the initial residual.

This reduction works even after the Krylov spaces stabilize. The columns of the Arnoldi
basis need not be independent: the residual belongs to the next Krylov space, on which
projection onto the Arnoldi coordinates preserves the norm.

## References

* L. N. Trefethen and D. Bau III, *Numerical Linear Algebra*, SIAM, 1997,
  Lecture 35, equations (35.3)–(35.6).
-/

public section

open scoped Matrix

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]

/-- Arnoldi coordinates parametrize any translate of a Krylov space, including when
the coordinates are not unique. -/
theorem sub_mem_krylov_iff_exists_arnoldiBasis_mulVec (A : Matrix ι ι 𝕜) (r : ι → 𝕜)
    (k : ℕ) (x x₀ : ι → 𝕜) :
    x - x₀ ∈ krylov A r k ↔ ∃ y : Fin k → 𝕜, x = x₀ + arnoldiBasis A r k *ᵥ y := by
  have h : (arnoldiBasis A r k).mulVecLin.range = krylov A r k := by
    rw [range_mulVecLin, ← span_lanczosVec]
    rw [show (arnoldiBasis A r k).col = fun i : Fin k ↦ lanczosVec A r i from
      funext (col_arnoldiBasis A r k)]
  rw [← h, LinearMap.mem_range]
  exact exists_congr fun y ↦ by rw [mulVecLin_apply, eq_sub_iff_add_eq', eq_comm]

/-- Taking Arnoldi coordinates preserves the Euclidean norm on the Krylov space
regardless of its dimension. -/
theorem energyNorm_one_conjTranspose_arnoldiBasis_mulVec {A : Matrix ι ι 𝕜} {r v : ι → 𝕜}
    {k : ℕ} (hv : v ∈ krylov A r k) :
    energyNorm 1 ((arnoldiBasis A r k)ᴴ *ᵥ v) = energyNorm 1 v := by
  rw [← energyNorm_mul_mul_conjTranspose, Matrix.mul_one, energyNorm_def, ← mulVec_mulVec,
    arnoldiBasis_mulVec_conjTranspose_mulVec hv, energyNorm_def, one_mulVec]

/-- In Arnoldi coordinates the starting vector is its length times the first unit vector.
This includes the zero starting vector. -/
theorem conjTranspose_arnoldiBasis_mulVec_self (A : Matrix ι ι 𝕜) (r : ι → 𝕜) (k : ℕ) :
    (arnoldiBasis A r (k + 1))ᴴ *ᵥ r = (energyNorm 1 r : 𝕜) • Pi.single 0 1 := by
  by_cases hr : r = 0
  · simp [hr]
  have hn : (energyNorm 1 r : 𝕜) ≠ 0 := by
    rw [energyNorm_one, RCLike.ofReal_ne_zero, norm_ne_zero_iff, Ne, WithLp.toLp_eq_zero]
    exact hr
  have h0 : (energyNorm 1 r : 𝕜) • lanczosVec A r 0 = r := by
    rw [lanczosVec_zero, ← energyNorm_one, smul_smul, mul_inv_cancel₀ hn, one_smul]
  have hq : lanczosVec A r 0 ≠ 0 := fun h ↦ hr (by rw [h, smul_zero] at h0; exact h0.symm)
  ext i
  rw [Pi.smul_apply, Pi.single_apply]
  have h : ((arnoldiBasis A r (k + 1))ᴴ *ᵥ r) i = star (lanczosVec A r i) ⬝ᵥ r := by
    simp [mulVec, dotProduct, conjTranspose_apply]
  rw [h]
  conv_lhs => rhs; rw [← h0]
  rw [dotProduct_smul]
  split_ifs with hi
  · subst i
    rw [Fin.val_zero, star_lanczosVec_dotProduct_self hq]
  · have hi' : i.val ≠ 0 := Fin.val_injective.ne hi
    rw [star_lanczosVec_dotProduct_lanczosVec_of_ne hi']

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
    conjTranspose_arnoldiBasis_mulVec_self, mulVec_mulVec, mulVec_mulVec, arnoldiMatrix_eq]

/-- **GMRES via Arnoldi least squares.** A correction in Arnoldi coordinates gives
a minimal residual iterate exactly when its coefficients minimize the reduced residual.
There is no assumption on the matrix or the grade of the initial residual. -/
theorem isGMRESIterate_iff_arnoldiMatrix (A : Matrix ι ι 𝕜) (b x₀ : ι → 𝕜)
    {k : ℕ} (y : Fin k → 𝕜) :
    let r := b - A *ᵥ x₀
    IsGMRESIterate A b x₀ k (x₀ + arnoldiBasis A r k *ᵥ y) ↔
      ∀ z : Fin k → 𝕜,
        energyNorm 1 ((energyNorm 1 r : 𝕜) • Pi.single 0 1 - arnoldiMatrix A r k *ᵥ y) ≤
          energyNorm 1 ((energyNorm 1 r : 𝕜) • Pi.single 0 1 - arnoldiMatrix A r k *ᵥ z) := by
  let r := b - A *ᵥ x₀
  have hmem (z : Fin k → 𝕜) : x₀ + arnoldiBasis A r k *ᵥ z - x₀ ∈ krylov A r k :=
    (sub_mem_krylov_iff_exists_arnoldiBasis_mulVec ..).2 ⟨z, rfl⟩
  have he (z : Fin k → 𝕜) :
      ‖WithLp.toLp 2 (b - A *ᵥ (x₀ + arnoldiBasis A r k *ᵥ z))‖ =
        energyNorm 1 ((energyNorm 1 r : 𝕜) • Pi.single 0 1 - arnoldiMatrix A r k *ᵥ z) := by
    rw [← energyNorm_one, mulVec_add, sub_add_eq_sub_sub]
    exact energyNorm_one_sub_mulVec_arnoldiBasis A r z
  dsimp only
  rw [isGMRESIterate_def]
  constructor
  · intro hx z
    rw [← he, ← he]
    exact hx.2 _ (hmem z)
  · refine fun h ↦ ⟨hmem y, fun x hx ↦ ?_⟩
    obtain ⟨z, rfl⟩ := (sub_mem_krylov_iff_exists_arnoldiBasis_mulVec A r k x x₀).1 hx
    rw [he, he]
    exact h z

end Matrix
