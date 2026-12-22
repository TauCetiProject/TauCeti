/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.Richardson
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Matrix.L2OpNorm
import Mathlib.Algebra.Ring.Semiconj
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-!
# Smoothing for symmetric iterations

For a positive definite weight matrix `W` and a positive semidefinite system matrix `A`
with `A ≤ Γ • W`, the smoother `I - W⁻¹ A` satisfies
`‖A (I - W⁻¹ A) ^ ν‖ ≤ ‖W‖ max (η₀(ν), Γ |1 - Γ| ^ ν)` in the spectral norm.
This allows the use of a nonscalar weight instead of the scalar damping of Richardson's
iteration. The bound is valid even when `Γ ≥ 2`.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Springer,
  2016, Lemma 11.48, p. 307 (the source assumes `Γ < 2`).
-/

public section

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- For positive definite `W`, the polynomial `A (I - W⁻¹ A)^ν` mapping the initial error
to the residual after `ν` smoothing steps is the sandwich by `L = W^(1/2)` of `X (I - X)^ν`,
where `X = L⁻¹ A L⁻¹`. The identity does not require `A` to be Hermitian. -/
theorem Matrix.PosDef.mul_smoother_pow_eq {n 𝕜 : Type*} [Fintype n] [DecidableEq n]
    [RCLike 𝕜] {W : Matrix n n 𝕜} (hW : W.PosDef) (A : Matrix n n 𝕜) (ν : ℕ) :
    A * (1 - W⁻¹ * A) ^ ν =
      CFC.sqrt W * (((CFC.sqrt W)⁻¹ * A * (CFC.sqrt W)⁻¹) *
        (1 - (CFC.sqrt W)⁻¹ * A * (CFC.sqrt W)⁻¹) ^ ν) * CFC.sqrt W := by
  set L := CFC.sqrt W
  set X := L⁻¹ * A * L⁻¹ with hX
  have hL := hW.isUnit_det_sqrt
  have hLX : L * X * L = A := by
    rw [hX, Matrix.mul_assoc L⁻¹ A L⁻¹, Matrix.mul_nonsing_inv_cancel_left L _ hL,
      Matrix.nonsing_inv_mul_cancel_right L _ hL]
  have hLW : L * W⁻¹ = L⁻¹ := by
    have hinv : L⁻¹ * L⁻¹ = W⁻¹ := hW.posSemidef.inv_sqrt_mul_inv_sqrt
    rw [← hinv, Matrix.mul_nonsing_inv_cancel_left L _ hL]
  have hsemi : SemiconjBy L (W⁻¹ * A) X := by
    rw [SemiconjBy, ← Matrix.mul_assoc, hLW]
    rw [hX, Matrix.nonsing_inv_mul_cancel_right L _ hL]
  have hpow := SemiconjBy.pow_right (SemiconjBy.sub_right (SemiconjBy.one_right L) hsemi) ν
  calc
    A * (1 - W⁻¹ * A) ^ ν = (L * X * L) * (1 - W⁻¹ * A) ^ ν :=
      congrArg (fun B => B * (1 - W⁻¹ * A) ^ ν) hLX.symm
    _ = L * (X * (1 - X) ^ ν) * L := by
      rw [Matrix.mul_assoc (L * X), SemiconjBy.eq hpow]
      simp only [Matrix.mul_assoc]

/-- **Smoothing for symmetric iterations** (Hackbusch, Lemma 11.48): if `W` is positive
definite, `A` is positive semidefinite and `Γ • W - A` is positive semidefinite, then the
spectral norm of the polynomial `A (I - W⁻¹ A)^ν` mapping the initial error to the residual
after `ν` smoothing steps is bounded by `‖W‖ max (η₀(ν), Γ |1 - Γ| ^ ν)`. -/
theorem Matrix.PosDef.norm_mul_smoother_pow_le_of_loewner {n 𝕜 : Type*} [Fintype n]
    [DecidableEq n] [RCLike 𝕜] {A W : Matrix n n 𝕜} (hW : W.PosDef) (hA : A.PosSemidef)
    {Γ : ℝ} (hhi : (Γ • W - A).PosSemidef) (ν : ℕ) :
    ‖A * (1 - W⁻¹ * A) ^ ν‖ ≤ ‖W‖ * max (TauCeti.richardsonEta ν) (Γ * |1 - Γ| ^ ν) := by
  let : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal
  set L := CFC.sqrt W
  set X := L⁻¹ * A * L⁻¹
  have hLherm : (L⁻¹)ᴴ = L⁻¹ := (Matrix.isHermitian_inv_sqrt W).eq
  have hX : X.PosSemidef := by
    simpa only [hLherm] using hA.mul_mul_conjTranspose_same L⁻¹
  have hWhit : L⁻¹ * W * L⁻¹ = 1 := by
    simpa only [(Matrix.isHermitian_inv_sqrt W).eq] using
      hW.inv_sqrt_mul_mul_conjTranspose_inv_sqrt
  have hUpper : (Γ • (1 : Matrix n n 𝕜) - X).PosSemidef := by
    simpa only [hLherm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      hWhit] using hhi.mul_mul_conjTranspose_same L⁻¹
  have hbound := TauCeti.norm_mul_one_sub_pow_le_of_le hX.nonneg
    (by simpa only [Algebra.algebraMap_eq_smul_one] using Matrix.le_iff.2 hUpper) ν
  have hfactor : A * (1 - W⁻¹ * A) ^ ν = L * (X * (1 - X) ^ ν) * L :=
    hW.mul_smoother_pow_eq A ν
  have hnorm : ‖L‖ * ‖L‖ = ‖W‖ := by
    rw [CFC.norm_sqrt W hW.posSemidef.nonneg]
    exact Real.mul_self_sqrt (norm_nonneg W)
  calc
    ‖A * (1 - W⁻¹ * A) ^ ν‖ = ‖L * (X * (1 - X) ^ ν) * L‖ := congrArg norm hfactor
    _ ≤ (‖L‖ * ‖X * (1 - X) ^ ν‖) * ‖L‖ :=
      norm_mul₃_le
    _ = ‖W‖ * ‖X * (1 - X) ^ ν‖ := by rw [mul_right_comm, hnorm]
    _ ≤ ‖W‖ * max (TauCeti.richardsonEta ν) (Γ * |1 - Γ| ^ ν) :=
      mul_le_mul_of_nonneg_left hbound (norm_nonneg W)
