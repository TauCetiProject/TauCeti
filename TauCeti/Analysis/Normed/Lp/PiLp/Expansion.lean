/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Coordinate expansions on finite products

Expand linear maps and bilinear forms on `PiLp` in the standard basis, independently of
the choice of exponent.
-/

public section

open scoped ENNReal

namespace LinearMap

variable {p q : ℝ≥0∞}

/-- Expanding a linear map on `PiLp` in the standard basis:
`L x = ∑ j, x j • L (PiLp.single p j 1)`. -/
theorem apply_eq_sum_smul_apply_single {𝕜 ι F : Type*} [Ring 𝕜] [Fintype ι] [DecidableEq ι]
    [AddCommGroup F] [Module 𝕜 F]
    (L : PiLp p (fun _ : ι ↦ 𝕜) →ₗ[𝕜] F)
    (x : PiLp p (fun _ : ι ↦ 𝕜)) :
    L x = ∑ j, x j • L (PiLp.single p j 1) := by
  have hx : x = ∑ j, x j • PiLp.single p j (1 : 𝕜) := by
    simpa using ((PiLp.basisFun p 𝕜 ι).sum_repr x).symm
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ map_smul L (x j) _

/-- Coordinatewise expansion of a linear map between PiLp spaces in the standard basis:
`(L x) l = ∑ j, x j * L (PiLp.single p j 1) l`. -/
theorem apply_apply_eq_sum_mul_apply_single {𝕜 ι κ : Type*} [Ring 𝕜] [Fintype ι] [DecidableEq ι]
    (L : PiLp p (fun _ : ι ↦ 𝕜) →ₗ[𝕜] PiLp q (fun _ : κ ↦ 𝕜))
    (x : PiLp p (fun _ : ι ↦ 𝕜)) (l : κ) :
    L x l = ∑ j, x j * L (PiLp.single p j 1) l := by
  rw [L.apply_eq_sum_smul_apply_single x]
  simp [smul_eq_mul]

/-- Expanding a bilinear coordinate sum `∑ k, ∑ l, M k l * (L v) k * (L w) l` in the standard
basis of `PiLp`. -/
theorem sum_mul_apply_mul_apply {𝕜 m n : Type*} [CommRing 𝕜] [Fintype m] [Fintype n] [DecidableEq m]
    (L : PiLp p (fun _ : m ↦ 𝕜) →ₗ[𝕜] PiLp q (fun _ : n ↦ 𝕜))
    (M : n → n → 𝕜)
    (v w : PiLp p (fun _ : m ↦ 𝕜)) :
    ∑ k, ∑ l, M k l * (L v) k * (L w) l =
      ∑ i, ∑ j, (∑ k, ∑ l, M k l * L (PiLp.single p i 1) k *
        L (PiLp.single p j 1) l) * v i * w j := by
  classical
  let B := (Matrix.toBilin (PiLp.basisFun q 𝕜 n) (Matrix.of M)).comp L L
  have h := congrArg (fun b : LinearMap.BilinForm 𝕜 (PiLp p fun _ : m ↦ 𝕜) ↦ b v w)
    (Matrix.toBilin_toMatrix (PiLp.basisFun p 𝕜 m) B)
  simpa only [B, Matrix.toBilin_apply, LinearMap.BilinForm.toMatrix_apply,
    LinearMap.BilinForm.comp_apply, PiLp.basisFun_repr, PiLp.basisFun_apply, Matrix.of_apply,
    mul_comm, mul_left_comm, mul_assoc] using h.symm

end LinearMap
