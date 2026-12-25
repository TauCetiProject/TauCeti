/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Matrix.OpUnitBall
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Smooth costs on the operator-norm unit ball of real matrices

Let `B ⊆ Matrix m n ℝ` be the unit ball `TauCeti.opUnitBall m n` of the Euclidean operator
norm. A cost `f` on real matrices is `TauCeti.SmoothOnOpBall f gradf L G` when, on `B`, it is
differentiable with Frobenius gradient `gradf` (`Df(A) Z = tr((gradf A)ᵀ Z)`), the gradient is
`L`-Lipschitz, and its norm is at most `G`, both for the Frobenius norm. These are the standing
hypotheses of the explicit convergence constants of first-order methods on the Stiefel manifold
whose iterates stay in `B`.

## Main results

* `TauCeti.SmoothOnOpBall.le_add_trace_add_sq_norm`: the descent lemma on `B`,
  `f A' ≤ f A + tr((gradf A)ᵀ (A' - A)) + (L / 2) ‖A' - A‖²` for `A, A' ∈ B`.
* `TauCeti.SmoothOnOpBall.le_add_trace_add_sq_norm_add_norm`: the pullback through a step of
  first order. For `X, R ∈ B` and any `Z`,
  `f R ≤ f X + tr((gradf X)ᵀ Z) + (L / 2) ‖R - X‖² + G ‖R - X - Z‖`. This is the
  estimate of Boumal, Absil and Cartis, Appendix B, (29)–(32), before the constants of a
  particular retraction are inserted.
* `TauCeti.SmoothOnOpBall.abs_sub_le`: the mean value inequality `|f A' - f A| ≤ G ‖A' - A‖`
  on `B`.
* `TauCeti.smoothOnOpBall_trace_transpose_mul`: a linear cost `A ↦ tr(Cᵀ A)` satisfies the
  hypotheses with `L = 0` and `G = ‖C‖`.

## References

* N. Boumal, P.-A. Absil and C. Cartis, *Global rates of convergence for nonconvex
  optimization on manifolds*, IMA J. Numer. Anal. 39 (2019); arXiv:1605.08101v2, Lemma 4 and
  Appendix B.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace TauCeti

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The standing hypotheses on a cost `f` on real matrices with gradient `gradf`, on the
operator-norm unit ball `B`: `f` is differentiable at every point of `B` with
`Df(A) Z = tr((gradf A)ᵀ Z)`, the gradient is `L`-Lipschitz on `B` and bounded by `G` on `B`,
both for the Frobenius norm. -/
structure SmoothOnOpBall (f : Matrix m n ℝ → ℝ) (gradf : Matrix m n ℝ → Matrix m n ℝ)
    (L G : ℝ) : Prop where
  differentiableAt : ∀ A ∈ opUnitBall m n, DifferentiableAt ℝ f A
  fderiv_apply : ∀ A ∈ opUnitBall m n, ∀ Z, fderiv ℝ f A Z = Matrix.trace ((gradf A)ᵀ * Z)
  lipschitz : ∀ A ∈ opUnitBall m n, ∀ A' ∈ opUnitBall m n,
    ‖gradf A - gradf A'‖ ≤ L * ‖A - A'‖
  norm_le : ∀ A ∈ opUnitBall m n, ‖gradf A‖ ≤ G

namespace SmoothOnOpBall

variable {f : Matrix m n ℝ → ℝ} {gradf : Matrix m n ℝ → Matrix m n ℝ} {L G : ℝ}

/-- The gradient bound is nonnegative, since `0 ∈ B`. -/
theorem bound_nonneg (hf : SmoothOnOpBall f gradf L G) : 0 ≤ G :=
  (norm_nonneg _).trans (hf.norm_le 0 zero_mem_opUnitBall)

/-- The Lipschitz constant is nonnegative when the matrices are not all zero, since then `B`
contains two distinct points. -/
theorem lipschitz_nonneg [Nonempty m] [Nonempty n] (hf : SmoothOnOpBall f gradf L G) :
    0 ≤ L := by
  obtain ⟨A, hA⟩ := exists_ne (0 : Matrix m n ℝ)
  have hnorm : ‖‖A‖⁻¹ • A‖ = 1 := norm_smul_inv_norm hA
  have h := hf.lipschitz _ (mem_opUnitBall_of_frobenius_norm_le_one hnorm.le) 0 zero_mem_opUnitBall
  rw [sub_zero, hnorm, mul_one] at h
  exact (norm_nonneg _).trans h

/-- **The descent lemma on the operator-norm unit ball.** For `A, A' ∈ B`,
`f A' ≤ f A + tr((gradf A)ᵀ (A' - A)) + (L / 2) ‖A' - A‖²`. -/
theorem le_add_trace_add_sq_norm (hf : SmoothOnOpBall f gradf L G) {A A' : Matrix m n ℝ}
    (hA : A ∈ opUnitBall m n) (hA' : A' ∈ opUnitBall m n) :
    f A' ≤ f A + Matrix.trace ((gradf A)ᵀ * (A' - A)) + L / 2 * ‖A' - A‖ ^ 2 := by
  have hseg : segment ℝ A (A + (A' - A)) ⊆ opUnitBall m n := by
    rw [add_sub_cancel]
    exact convex_opUnitBall.segment_subset hA hA'
  -- `fderiv` carries the product topology on matrices; the descent lemma is applied in the
  -- Frobenius normed space, whose topology is the same by definition, so `change` restates it.
  have h := le_add_fderiv_add_of_lipschitz (f := f) (x := A) (h := A' - A) (L := L)
    (fun y hy ↦ hf.differentiableAt y (hseg hy)) fun y hy ↦ by
      have hlip := hf.lipschitz y (hseg hy) A hA
      refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hlip) fun Z ↦ ?_
      change ‖fderiv ℝ f y Z - fderiv ℝ f A Z‖ ≤ L * ‖y - A‖ * ‖Z‖
      rw [hf.fderiv_apply y (hseg hy), hf.fderiv_apply A hA, ← Matrix.trace_sub,
        ← Matrix.sub_mul, ← Matrix.transpose_sub]
      exact (Matrix.norm_trace_mul_le_frobenius_norm _ _).trans <| by
        rw [Matrix.frobenius_norm_transpose]; gcongr
  rw [add_sub_cancel] at h
  convert h using 3
  exact (hf.fderiv_apply A hA _).symm

/-- **Pullback through a step of first order.** For `X, R ∈ B` and any `Z`,
`f R ≤ f X + tr((gradf X)ᵀ Z) + (L / 2) ‖R - X‖² + G ‖R - X - Z‖`. For `L ≥ 0` and constants
`α`, `β` such that `‖R - X‖ ≤ α ‖Z‖` and `‖R - X - Z‖ ≤ β ‖Z‖²`, this gives the bound
`f R ≤ f X + tr((gradf X)ᵀ Z) + ((L α² + 2 G β) / 2) ‖Z‖²` of Boumal, Absil and Cartis,
Appendix B, (29)–(32). -/
theorem le_add_trace_add_sq_norm_add_norm (hf : SmoothOnOpBall f gradf L G)
    {X R : Matrix m n ℝ} (hX : X ∈ opUnitBall m n) (hR : R ∈ opUnitBall m n)
    (Z : Matrix m n ℝ) :
    f R ≤ f X + Matrix.trace ((gradf X)ᵀ * Z) + L / 2 * ‖R - X‖ ^ 2 + G * ‖R - X - Z‖ := by
  have hdesc := hf.le_add_trace_add_sq_norm hX hR
  have hsplit : Matrix.trace ((gradf X)ᵀ * (R - X)) =
      Matrix.trace ((gradf X)ᵀ * Z) + Matrix.trace ((gradf X)ᵀ * (R - X - Z)) := by
    rw [← Matrix.trace_add, ← Matrix.mul_add, add_sub_cancel]
  have hrem : Matrix.trace ((gradf X)ᵀ * (R - X - Z)) ≤ G * ‖R - X - Z‖ :=
    (Real.le_norm_self _).trans <| (Matrix.norm_trace_mul_le_frobenius_norm _ _).trans <| by
      rw [Matrix.frobenius_norm_transpose]; gcongr; exact hf.norm_le X hX
  linarith

/-- **The mean value inequality on the operator-norm unit ball.** For `A, A' ∈ B`,
`|f A' - f A| ≤ G ‖A' - A‖`. -/
theorem abs_sub_le (hf : SmoothOnOpBall f gradf L G) {A A' : Matrix m n ℝ}
    (hA : A ∈ opUnitBall m n) (hA' : A' ∈ opUnitBall m n) :
    |f A' - f A| ≤ G * ‖A' - A‖ := by
  rw [← Real.norm_eq_abs]
  refine convex_opUnitBall.norm_image_sub_le_of_norm_fderiv_le
    (fun y hy ↦ hf.differentiableAt y hy) (fun y hy ↦ ?_) hA hA'
  refine ContinuousLinearMap.opNorm_le_bound _ hf.bound_nonneg fun Z ↦ ?_
  -- The goal is in the Frobenius normed space, while `fderiv` in `hf.fderiv_apply` carries the
  -- product topology on matrices; the two topologies agree by definition
  -- (`Matrix.frobeniusTopologicalSpace_eq`), so `change` restates the goal for the latter.
  change ‖fderiv ℝ f y Z‖ ≤ G * ‖Z‖
  rw [hf.fderiv_apply y hy]
  exact (Matrix.norm_trace_mul_le_frobenius_norm _ _).trans <| by
    rw [Matrix.frobenius_norm_transpose]; gcongr; exact hf.norm_le y hy

end SmoothOnOpBall

/-- A linear cost `A ↦ tr(Cᵀ A)` has constant gradient `C`, so it satisfies the standing
hypotheses with `L = 0` and `G = ‖C‖`. -/
theorem smoothOnOpBall_trace_transpose_mul (C : Matrix m n ℝ) :
    SmoothOnOpBall (fun A ↦ Matrix.trace (Cᵀ * A)) (fun _ ↦ C) 0 ‖C‖ := by
  let ℓ : Matrix m n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (Matrix.traceLinearMap n ℝ ℝ ∘ₗ mulLeftLinearMap n ℝ Cᵀ)
  have hℓ : (fun A ↦ Matrix.trace (Cᵀ * A)) = ℓ := rfl
  refine ⟨fun A _ ↦ ?_, fun A _ Z ↦ ?_, fun A _ A' _ ↦ by simp, fun A _ ↦ le_rfl⟩
  · rw [hℓ]
    exact ℓ.differentiableAt
  · rw [hℓ, ℓ.fderiv]
    rfl

end TauCeti
