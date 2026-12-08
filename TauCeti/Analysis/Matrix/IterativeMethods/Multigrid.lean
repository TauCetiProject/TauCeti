/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IterativeMethods.TwoGrid
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic

/-!
# The multigrid cycle and its error recursion

The multigrid method replaces the exact coarse solve of the two-grid method by `γ` recursive
cycles on the coarse level started from `0`. On a `LevelHierarchy`, one cycle at level `ℓ` for
`A_ℓ x = b` from `x` is an exact solve at the coarsest level `0`, and at a fine level `ℓ + 1`:
`ν₁` pre-smoothing steps, restriction of the residual, `γ` cycles at level `ℓ` from `0` on the
restricted residual equation, prolongation of the resulting correction, and `ν₂` post-smoothing
steps. With `γ = 1` this is the V-cycle and with `γ = 2` the W-cycle.

The multigrid iteration matrix is defined by the recursion `M₀ = 0` and
`M_{ℓ+1} = S^ν₂ (I - p_ℓ (I - M_ℓ^γ) A_ℓ⁻¹ r_ℓ A_{ℓ+1}) S^ν₁`. This file proves that it is the
error propagation matrix of the cycle: if the fine level matrices are invertible, one cycle maps
the error `x - A_ℓ⁻¹ b` to `M_ℓ (x - A_ℓ⁻¹ b)`. It also writes `M_{ℓ+1}` as the two-grid matrix
plus a perturbation through the coarse iteration matrix, the identity behind the convergence
proofs of the W-cycle and the V-cycle by perturbation of the two-grid bound.

Everything here is algebraic. The smoothing steps make sense over any ring, and the cycle over any
commutative ring; `A⁻¹` is Mathlib's `Matrix.inv`, which is `0` at a singular matrix.

## Main definitions

* `TauCeti.LevelHierarchy.smooth`: `ν` smoothing steps `x ↦ x + N_ℓ (b - A_ℓ x)` at level `ℓ`.
* `TauCeti.LevelHierarchy.multigridMatrix`: the multigrid iteration matrix `M_ℓ` with `ν₁` pre-
  and `ν₂` post-smoothing steps and `γ` coarse cycles.
* `TauCeti.LevelHierarchy.multigridIterate`: the result of one multigrid cycle at level `ℓ`.

## Main results

* `TauCeti.LevelHierarchy.smooth_sub_eq`: `ν` smoothing steps map the error with respect to any
  exact solution by `S_ℓ^ν`.
* `TauCeti.LevelHierarchy.multigridMatrix_succ_eq_twoGridMatrix_add`:
  `M_{ℓ+1} = M^TG(ν₁, ν₂) + S^ν₂ p_ℓ M_ℓ^γ A_ℓ⁻¹ r_ℓ A_{ℓ+1} S^ν₁`.
* `TauCeti.LevelHierarchy.multigridMatrix_one`: with at least one coarse cycle, the multigrid
  matrix at level `1` is the two-grid matrix.
* `TauCeti.LevelHierarchy.multigridIterate_sub_eq`: **the error recursion**. If every fine level
  matrix is invertible, one cycle maps the error `x - A_ℓ⁻¹ b` to `M_ℓ (x - A_ℓ⁻¹ b)`.
* `TauCeti.LevelHierarchy.iterate_multigridIterate_sub_eq`: `k` cycles map it to
  `M_ℓ^k (x - A_ℓ⁻¹ b)`.

## References

* Wolfgang Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, second edition,
  Applied Mathematical Sciences 95, Springer, 2016: (11.42a,b) and Theorem 11.19, p. 286.
* Susanne C. Brenner, L. Ridgway Scott, *The Mathematical Theory of Finite Element Methods*,
  third edition, Texts in Applied Mathematics 15, Springer, 2008: the kth level iteration of
  §6.3, p. 160.
-/

public section

open Matrix

namespace TauCeti

namespace LevelHierarchy

section Ring

variable {R : Type*} [Ring R] (H : LevelHierarchy R)

/-- `ν` steps of the smoother `x ↦ x + N_ℓ (b - A_ℓ x)` at level `ℓ`, started from `x`. -/
def smooth (ℓ ν : ℕ) (b x : Fin (H.size ℓ) → R) : Fin (H.size ℓ) → R :=
  (fun y ↦ y + H.N ℓ *ᵥ (b - H.A ℓ *ᵥ y))^[ν] x

@[simp]
theorem smooth_zero (ℓ : ℕ) (b x : Fin (H.size ℓ) → R) : H.smooth ℓ 0 b x = x := (rfl)

theorem smooth_succ (ℓ ν : ℕ) (b x : Fin (H.size ℓ) → R) :
    H.smooth ℓ (ν + 1) b x =
      H.smooth ℓ ν b x + H.N ℓ *ᵥ (b - H.A ℓ *ᵥ H.smooth ℓ ν b x) :=
  Function.iterate_succ_apply' _ _ _

/-- `ν` smoothing steps map the error with respect to an exact solution `z` of `A_ℓ z = b` by the
smoothing iteration matrix: `smooth ℓ ν b x - z = S_ℓ^ν (x - z)`. -/
theorem smooth_sub_eq (ℓ ν : ℕ) {b z : Fin (H.size ℓ) → R} (hz : H.A ℓ *ᵥ z = b)
    (x : Fin (H.size ℓ) → R) : H.smooth ℓ ν b x - z = H.smoother ℓ ^ ν *ᵥ (x - z) := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    rw [smooth_succ, pow_succ', ← Matrix.mulVec_mulVec, ← ih, smoother_def, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    simp only [Matrix.mulVec_sub, hz]
    abel

end Ring

section CommRing

variable {R : Type*} [CommRing R] (H : LevelHierarchy R)

/-- The multigrid iteration matrix (Hackbusch, (11.42a,b)) with `ν₁` pre-smoothing steps, `ν₂`
post-smoothing steps and `γ` coarse cycles: `M₀ = 0`, since the coarsest level is solved
exactly, and `M_{ℓ+1} = S^ν₂ (I - p_ℓ (I - M_ℓ^γ) A_ℓ⁻¹ r_ℓ A_{ℓ+1}) S^ν₁`. -/
noncomputable def multigridMatrix (ν₁ ν₂ γ : ℕ) :
    (ℓ : ℕ) → Matrix (Fin (H.size ℓ)) (Fin (H.size ℓ)) R
  | 0 => 0
  | ℓ + 1 => H.smoother (ℓ + 1) ^ ν₂ *
      (1 - H.prol ℓ * (1 - multigridMatrix ν₁ ν₂ γ ℓ ^ γ) * (H.A ℓ)⁻¹ * H.restr ℓ *
        H.A (ℓ + 1)) * H.smoother (ℓ + 1) ^ ν₁

@[simp]
theorem multigridMatrix_zero (ν₁ ν₂ γ : ℕ) : H.multigridMatrix ν₁ ν₂ γ 0 = 0 := by
  simp [multigridMatrix]

theorem multigridMatrix_succ (ν₁ ν₂ γ ℓ : ℕ) :
    H.multigridMatrix ν₁ ν₂ γ (ℓ + 1) = H.smoother (ℓ + 1) ^ ν₂ *
      (1 - H.prol ℓ * (1 - H.multigridMatrix ν₁ ν₂ γ ℓ ^ γ) * (H.A ℓ)⁻¹ * H.restr ℓ *
        H.A (ℓ + 1)) * H.smoother (ℓ + 1) ^ ν₁ := by
  simp [multigridMatrix]

/-- The multigrid matrix is the two-grid matrix perturbed through the coarse iteration matrix
(Hackbusch, Theorem 11.19):
`M_{ℓ+1} = M^TG(ν₁, ν₂) + S^ν₂ p_ℓ M_ℓ^γ A_ℓ⁻¹ r_ℓ A_{ℓ+1} S^ν₁`. -/
theorem multigridMatrix_succ_eq_twoGridMatrix_add (ν₁ ν₂ γ ℓ : ℕ) :
    H.multigridMatrix ν₁ ν₂ γ (ℓ + 1) = H.twoGridMatrix ν₁ ν₂ ℓ +
      H.smoother (ℓ + 1) ^ ν₂ * H.prol ℓ * H.multigridMatrix ν₁ ν₂ γ ℓ ^ γ * (H.A ℓ)⁻¹ *
        H.restr ℓ * H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν₁ := by
  rw [multigridMatrix_succ, twoGridMatrix_def, coarseCorrection_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

/-- With at least one coarse cycle, the multigrid matrix at level `1` is the two-grid matrix: the
cycles at the coarsest level solve exactly. -/
theorem multigridMatrix_one (ν₁ ν₂ : ℕ) {γ : ℕ} (hγ : γ ≠ 0) :
    H.multigridMatrix ν₁ ν₂ γ 1 = H.twoGridMatrix ν₁ ν₂ 0 := by
  rw [multigridMatrix_succ_eq_twoGridMatrix_add, multigridMatrix_zero, zero_pow hγ]
  simp

/-- One multigrid cycle at level `ℓ` for `A_ℓ x = b`, started from `x` (Hackbusch, Theorem 11.19;
Brenner–Scott, §6.3). At level `0` it solves exactly. At level `ℓ + 1` it applies `ν₁` smoothing
steps, restricts the residual, runs `γ` cycles at level `ℓ` from `0` on the restricted residual
equation, adds the prolongated correction and applies `ν₂` smoothing steps. -/
noncomputable def multigridIterate (ν₁ ν₂ γ : ℕ) :
    (ℓ : ℕ) → (Fin (H.size ℓ) → R) → (Fin (H.size ℓ) → R) → Fin (H.size ℓ) → R
  | 0, b, _ => (H.A 0)⁻¹ *ᵥ b
  | ℓ + 1, b, x =>
    let x₁ := H.smooth (ℓ + 1) ν₁ b x
    let d := H.restr ℓ *ᵥ (b - H.A (ℓ + 1) *ᵥ x₁)
    let e := (fun y ↦ multigridIterate ν₁ ν₂ γ ℓ d y)^[γ] 0
    H.smooth (ℓ + 1) ν₂ b (x₁ + H.prol ℓ *ᵥ e)

@[simp]
theorem multigridIterate_zero (ν₁ ν₂ γ : ℕ) (b x : Fin (H.size 0) → R) :
    H.multigridIterate ν₁ ν₂ γ 0 b x = (H.A 0)⁻¹ *ᵥ b := by
  simp [multigridIterate]

theorem multigridIterate_succ (ν₁ ν₂ γ ℓ : ℕ) (b x : Fin (H.size (ℓ + 1)) → R) :
    H.multigridIterate ν₁ ν₂ γ (ℓ + 1) b x =
      H.smooth (ℓ + 1) ν₂ b (H.smooth (ℓ + 1) ν₁ b x + H.prol ℓ *ᵥ
        (H.multigridIterate ν₁ ν₂ γ ℓ
          (H.restr ℓ *ᵥ (b - H.A (ℓ + 1) *ᵥ H.smooth (ℓ + 1) ν₁ b x)))^[γ] 0) := by
  simp [multigridIterate]

/-- **The error recursion** (Hackbusch, Theorem 11.19). If every fine level matrix is
invertible, one multigrid cycle at level `ℓ` maps the error `x - A_ℓ⁻¹ b` to
`M_ℓ (x - A_ℓ⁻¹ b)`. At the coarsest level both sides vanish, whether or not `A_0` is
invertible. -/
theorem multigridIterate_sub_eq (ν₁ ν₂ γ : ℕ) (hunit : ∀ ℓ, IsUnit (H.A (ℓ + 1))) (ℓ : ℕ)
    (b x : Fin (H.size ℓ) → R) :
    H.multigridIterate ν₁ ν₂ γ ℓ b x - (H.A ℓ)⁻¹ *ᵥ b =
      H.multigridMatrix ν₁ ν₂ γ ℓ *ᵥ (x - (H.A ℓ)⁻¹ *ᵥ b) := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have hdet : IsUnit (H.A (ℓ + 1)).det := (Matrix.isUnit_iff_isUnit_det _).mp (hunit ℓ)
    set z := (H.A (ℓ + 1))⁻¹ *ᵥ b
    have hz : H.A (ℓ + 1) *ᵥ z = b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    set x₁ := H.smooth (ℓ + 1) ν₁ b x
    set d := H.restr ℓ *ᵥ (b - H.A (ℓ + 1) *ᵥ x₁)
    -- `γ` coarse cycles from `0` return `(I - M_ℓ^γ) A_ℓ⁻¹ d`.
    have hcoarse : (H.multigridIterate ν₁ ν₂ γ ℓ d)^[γ] 0 =
        (1 - H.multigridMatrix ν₁ ν₂ γ ℓ ^ γ) *ᵥ ((H.A ℓ)⁻¹ *ᵥ d) := by
      have h := (Function.Semiconj.iterate_right (f := (· - (H.A ℓ)⁻¹ *ᵥ d)) (ih d) γ 0).trans
        (Matrix.mulVec_iterate_apply _ _ _)
      dsimp only at h
      rw [zero_sub, Matrix.mulVec_neg, sub_eq_iff_eq_add] at h
      rw [h, Matrix.sub_mulVec, Matrix.one_mulVec]
      abel
    -- The restricted residual is `-r_ℓ A_{ℓ+1} S^ν₁ (x - z)`.
    have hd : d = -((H.restr ℓ * H.A (ℓ + 1) * H.smoother (ℓ + 1) ^ ν₁) *ᵥ (x - z)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← H.smooth_sub_eq (ℓ + 1) ν₁ hz x,
        Matrix.mulVec_sub (H.A (ℓ + 1)) x₁ z, hz, ← Matrix.mulVec_neg, neg_sub]
    -- After the coarse-grid correction the error is `(I - p_ℓ (I - M_ℓ^γ) A_ℓ⁻¹ r_ℓ A_{ℓ+1}) S^ν₁`
    -- applied to `x - z`.
    have hcorr : x₁ + H.prol ℓ *ᵥ (H.multigridIterate ν₁ ν₂ γ ℓ d)^[γ] 0 - z =
        (1 - H.prol ℓ * (1 - H.multigridMatrix ν₁ ν₂ γ ℓ ^ γ) * (H.A ℓ)⁻¹ * H.restr ℓ *
          H.A (ℓ + 1)) *ᵥ (H.smoother (ℓ + 1) ^ ν₁ *ᵥ (x - z)) := by
      rw [hcoarse, hd, add_sub_right_comm, H.smooth_sub_eq (ℓ + 1) ν₁ hz]
      simp only [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← sub_eq_add_neg, ← Matrix.sub_mulVec]
      congr 1
      simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
    rw [multigridIterate_succ, H.smooth_sub_eq (ℓ + 1) ν₂ hz, hcorr, multigridMatrix_succ]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- `k` multigrid cycles at level `ℓ` map the error `x - A_ℓ⁻¹ b` to `M_ℓ^k (x - A_ℓ⁻¹ b)`, if
every fine level matrix is invertible. -/
theorem iterate_multigridIterate_sub_eq (ν₁ ν₂ γ : ℕ) (hunit : ∀ ℓ, IsUnit (H.A (ℓ + 1)))
    (ℓ k : ℕ) (b x : Fin (H.size ℓ) → R) :
    (H.multigridIterate ν₁ ν₂ γ ℓ b)^[k] x - (H.A ℓ)⁻¹ *ᵥ b =
      H.multigridMatrix ν₁ ν₂ γ ℓ ^ k *ᵥ (x - (H.A ℓ)⁻¹ *ᵥ b) :=
  (Function.Semiconj.iterate_right (f := (· - (H.A ℓ)⁻¹ *ᵥ b))
    (H.multigridIterate_sub_eq ν₁ ν₂ γ hunit ℓ b) k x).trans (Matrix.mulVec_iterate_apply _ _ _)

end CommRing

end LevelHierarchy

end TauCeti
