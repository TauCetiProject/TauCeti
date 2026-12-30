/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Prod

/-!
# Derivatives of a function of the tail times the head

For a function `φ` of `k` variables, the function `z ↦ φ (z₁, …, z_k) * z₀` of `k + 1` variables
is linear in the additional variable `z₀`. This file records that it is as smooth as `φ` and
computes its first and second derivatives. Evaluated at the basis vectors `Pi.single i 1`, with
`Fin.tail_single_zero` and `Fin.tail_single_succ`, they give its gradient and its Hessian.

## Main statements

* `ContDiff.comp_finTail_mul`: `z ↦ φ (Fin.tail z) * z 0` is `Cⁿ` when `φ` is.
* `TauCeti.fderiv_comp_finTail_mul_apply`: its first derivative.
* `TauCeti.fderiv_fderiv_comp_finTail_mul_apply`: its second derivative.
-/

public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k : ℕ} {φ : (Fin k → 𝕜) → 𝕜}

/-- `z ↦ φ (z₁, …, z_k) * z₀` is `Cⁿ` when `φ` is. -/
theorem ContDiff.comp_finTail_mul {n : WithTop ℕ∞} (hφ : ContDiff 𝕜 n φ) :
    ContDiff 𝕜 n fun z : Fin (k + 1) → 𝕜 ↦ φ (Fin.tail z) * z 0 := by
  have hτ := (Pi.compRightL 𝕜 (fun _ : Fin (k + 1) ↦ 𝕜) Fin.succ).contDiff (n := n)
  rw [Fin.coe_compRightL_succ] at hτ
  exact (hφ.comp hτ).mul (contDiff_apply 𝕜 _ 0)

namespace TauCeti

variable {z : Fin (k + 1) → 𝕜}

/-- The derivative of `z ↦ φ (z₁, …, z_k) * z₀` in the direction `v`. -/
theorem fderiv_comp_finTail_mul_apply (hφ : DifferentiableAt 𝕜 φ (Fin.tail z))
    (v : Fin (k + 1) → 𝕜) :
    fderiv 𝕜 (fun z : Fin (k + 1) → 𝕜 ↦ φ (Fin.tail z) * z 0) z v =
      φ (Fin.tail z) * v 0 + z 0 * fderiv 𝕜 φ (Fin.tail z) (Fin.tail v) := by
  have hτ := (Pi.compRightL 𝕜 (fun _ : Fin (k + 1) ↦ 𝕜) Fin.succ).hasFDerivAt (x := z)
  rw [Fin.coe_compRightL_succ] at hτ
  have h := (hφ.hasFDerivAt.comp z hτ).fun_mul (hasFDerivAt_apply 0 z)
  simp only [Function.comp_apply] at h
  simp [h.fderiv, Fin.coe_compRightL_succ]

/-- The second derivative of `z ↦ φ (z₁, …, z_k) * z₀` in the directions `v` and `w`. -/
theorem fderiv_fderiv_comp_finTail_mul_apply (hφ : ContDiffAt 𝕜 2 φ (Fin.tail z))
    (v w : Fin (k + 1) → 𝕜) :
    fderiv 𝕜 (fderiv 𝕜 fun z : Fin (k + 1) → 𝕜 ↦ φ (Fin.tail z) * z 0) z v w =
      z 0 * fderiv 𝕜 (fderiv 𝕜 φ) (Fin.tail z) (Fin.tail v) (Fin.tail w) +
        fderiv 𝕜 φ (Fin.tail z) (Fin.tail v) * w 0 +
        v 0 * fderiv 𝕜 φ (Fin.tail z) (Fin.tail w) := by
  have h := fderiv_fderiv_mul_comp_apply (φ := φ) (η := id) (y := z)
    (Pi.compRightL 𝕜 (fun _ : Fin (k + 1) ↦ 𝕜) Fin.succ)
    (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin (k + 1) ↦ 𝕜) 0)
    (by rwa [Fin.coe_compRightL_succ]) contDiff_id.contDiffAt v w
  simpa [Fin.coe_compRightL_succ, iteratedDeriv_id] using h

end TauCeti
