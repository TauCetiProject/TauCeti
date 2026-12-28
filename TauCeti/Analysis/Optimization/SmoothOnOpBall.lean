/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.OpUnitBall
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.ContDiff

/-!
# Smooth costs on the operator-norm unit ball of real matrices

Let `B` be the operator-norm unit ball of real `m × n` matrices (`TauCeti.opUnitBall`), a convex
set containing the Stiefel manifold `{X | Xᵀ X = 1}`.

`TauCeti.SmoothOnOpBall f gradf L G` is a hypothesis on a cost `f` defined on all real `m × n`
matrices, suited to first-order methods on the Stiefel manifold whose iterates stay in `B`: on
`B`, `f` is differentiable with Frobenius gradient `gradf`, that is
`fderiv ℝ f A Z = tr ((gradf A)ᵀ Z)`, the gradient is `L`-Lipschitz and bounded by `G`, both in
the Frobenius norm. Equivalently, `f` has derivative `innerSL ℝ (gradf A)` at each `A ∈ B`
(`TauCeti.SmoothOnOpBall.hasFDerivAt`, `TauCeti.SmoothOnOpBall.of_hasFDerivAt`).

Under this hypothesis, for `A, A' ∈ B`:

* `TauCeti.SmoothOnOpBall.le_add_trace_add`: the descent lemma
  `f A' ≤ f A + tr ((gradf A)ᵀ (A' - A)) + L / 2 * ‖A' - A‖ ^ 2`;
* `TauCeti.SmoothOnOpBall.abs_sub_le`: the mean value bound `|f A' - f A| ≤ G * ‖A' - A‖`;
* `TauCeti.SmoothOnOpBall.le_add_trace_add_add`: for every `Z`,
  `f A' ≤ f A + tr ((gradf A)ᵀ Z) + L / 2 * ‖A' - A‖ ^ 2 + G * ‖A' - A - Z‖`;
* `TauCeti.SmoothOnOpBall.le_add_trace_add_mul_sq`: hence, if `‖A' - A‖ ≤ α ‖Z‖` and
  `‖A' - A - Z‖ ≤ β ‖Z‖ ^ 2`, then `f A' ≤ f A + tr ((gradf A)ᵀ Z) + (L α² / 2 + G β) ‖Z‖ ^ 2`.

These specialize the general bounds `TauCeti.le_add_apply_add_add_of_norm_sub_le` and
`TauCeti.le_add_apply_add_mul_sq_of_norm_sub_le` on the segment `[A, A']`, which lies in `B`, to
the derivative `innerSL ℝ (gradf y)`. The last statement is the second-order bound on the
pullback `f ∘ R_X` of a cost along a retraction `R`, with constant `L α² / 2 + G β`, of
N. Boumal, P.-A. Absil and C. Cartis, *Global rates of convergence for nonconvex optimization on
manifolds*, IMA J. Numer. Anal. 39 (2019), arXiv:1605.08101v2, Lemma 4 and Appendix B,
(29)–(32). Here `A = X` is a point of the manifold, `Z` a tangent vector and `A' = R_X(Z)` the
retracted step, which lies in `B` whenever it has orthonormal columns
(`TauCeti.mem_opUnitBall_of_transpose_mul_self_eq_one`). No sign condition on the constants is
needed: the hypothesis forces `0 ≤ G` (`TauCeti.SmoothOnOpBall.bound_nonneg`) and, unless every
`m × n` matrix is zero, `0 ≤ L` (`TauCeti.SmoothOnOpBall.lipschitz_nonneg`).

A linear cost `A ↦ tr (Cᵀ A)` satisfies the hypothesis with `L = 0` and `G = ‖C‖`
(`TauCeti.smoothOnOpBall_trace_transpose_mul`).

Matrices carry the Frobenius norm of `Matrix.Norms.Frobenius`, and no second matrix norm
instance is opened.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace TauCeti

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The standing hypotheses on a cost `f` on real `m × n` matrices: at every point `A` of the
operator-norm unit ball `B`, `f` is differentiable with Frobenius gradient `gradf A`, that is
`fderiv ℝ f A Z = tr ((gradf A)ᵀ Z)`, and on `B` the gradient is `L`-Lipschitz and bounded by `G`,
both in the Frobenius norm. -/
structure SmoothOnOpBall (f : Matrix m n ℝ → ℝ) (gradf : Matrix m n ℝ → Matrix m n ℝ)
    (L G : ℝ) : Prop where
  /-- `f` is differentiable at every point of the operator-norm unit ball. -/
  differentiableAt : ∀ A ∈ opUnitBall m n, DifferentiableAt ℝ f A
  /-- `gradf A` is the gradient of `f` at `A` for the trace pairing. -/
  fderiv_apply : ∀ A ∈ opUnitBall m n, ∀ Z, fderiv ℝ f A Z = trace ((gradf A)ᵀ * Z)
  /-- The gradient is `L`-Lipschitz on the operator-norm unit ball. -/
  lipschitz : ∀ A ∈ opUnitBall m n, ∀ A' ∈ opUnitBall m n, ‖gradf A - gradf A'‖ ≤ L * ‖A - A'‖
  /-- The gradient is bounded by `G` on the operator-norm unit ball. -/
  norm_le : ∀ A ∈ opUnitBall m n, ‖gradf A‖ ≤ G

namespace SmoothOnOpBall

variable {f : Matrix m n ℝ → ℝ} {gradf : Matrix m n ℝ → Matrix m n ℝ} {L G : ℝ}

/-- On the operator-norm unit ball, `f` has derivative the Frobenius inner product with the
gradient. -/
theorem hasFDerivAt (hf : SmoothOnOpBall f gradf L G) {A : Matrix m n ℝ}
    (hA : A ∈ opUnitBall m n) : HasFDerivAt f (innerSL ℝ (gradf A)) A := by
  have h := (hf.differentiableAt A hA).hasFDerivAt
  -- `fderiv` carries the entrywise topology of matrices and `innerSL` the topology of the
  -- Frobenius norm. They agree only after unfolding instances
  -- (`Matrix.frobeniusTopologicalSpace_eq` is `rfl`), so this equation, and its use in `rw`, are
  -- checked up to that unfolding.
  have e : fderiv ℝ f A = innerSL ℝ (gradf A) := by
    ext Z
    rw [hf.fderiv_apply A hA]
    exact (frobenius_real_inner_eq_trace_transpose_mul _ _).symm
  rw [e] at h
  exact h

/-- A cost with derivative `innerSL ℝ (gradf A)`, the Frobenius inner product with `gradf A`, at
each point `A` of the operator-norm unit ball, whose gradient is `L`-Lipschitz and bounded by `G`
there, satisfies `SmoothOnOpBall f gradf L G`. -/
theorem of_hasFDerivAt (hf : ∀ A ∈ opUnitBall m n, HasFDerivAt f (innerSL ℝ (gradf A)) A)
    (hL : ∀ A ∈ opUnitBall m n, ∀ A' ∈ opUnitBall m n, ‖gradf A - gradf A'‖ ≤ L * ‖A - A'‖)
    (hG : ∀ A ∈ opUnitBall m n, ‖gradf A‖ ≤ G) : SmoothOnOpBall f gradf L G where
  differentiableAt A hA := (hf A hA).differentiableAt
  fderiv_apply A hA Z := by
    -- As in `SmoothOnOpBall.hasFDerivAt`, the two sides of `e` carry the entrywise and the
    -- Frobenius topology, which agree after unfolding instances.
    have e : fderiv ℝ f A = innerSL ℝ (gradf A) := (hf A hA).fderiv
    rw [e]
    exact frobenius_real_inner_eq_trace_transpose_mul _ _
  lipschitz := hL
  norm_le := hG

/-- The gradient bound `G` is nonnegative, since `0` lies in the operator-norm unit ball. -/
theorem bound_nonneg (hf : SmoothOnOpBall f gradf L G) : 0 ≤ G :=
  (norm_nonneg _).trans (hf.norm_le 0 zero_mem_opUnitBall)

/-- The Lipschitz constant `L` is nonnegative as soon as some real `m × n` matrix is nonzero: a
nonzero multiple of it then lies in the operator-norm unit ball, together with its negative. -/
theorem lipschitz_nonneg (hf : SmoothOnOpBall f gradf L G) {Z : Matrix m n ℝ} (hZ : Z ≠ 0) :
    0 ≤ L := by
  set c := ‖(toEuclideanLin Z).toContinuousLinearMap‖
  have hc : 0 < c := norm_pos_iff.mpr (by simpa using hZ)
  have hA : c⁻¹ • Z ∈ opUnitBall m n := by
    rw [mem_opUnitBall, map_smul, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_cancel₀ hc.ne']
  have hA0 : c⁻¹ • Z ≠ 0 := smul_ne_zero (inv_ne_zero hc.ne') hZ
  have h := hf.lipschitz _ hA _ (neg_mem_opUnitBall.mpr hA)
  have hpos : 0 < ‖c⁻¹ • Z - -(c⁻¹ • Z)‖ := norm_pos_iff.mpr fun h0 ↦ hA0 (by
    rw [sub_neg_eq_add, ← two_smul ℝ] at h0
    exact (smul_eq_zero.mp h0).resolve_left two_ne_zero)
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) hpos

/-- On the segment from `A` to `A'` in the operator-norm unit ball, the hypotheses of the general
descent lemmas hold for the derivative `innerSL ℝ (gradf y)`. -/
private theorem descent_hyps (hf : SmoothOnOpBall f gradf L G) {A A' : Matrix m n ℝ}
    (hA : A ∈ opUnitBall m n) (hA' : A' ∈ opUnitBall m n) :
    (∀ y ∈ segment ℝ A (A + (A' - A)),
      HasFDerivWithinAt f (innerSL ℝ (gradf y)) (segment ℝ A (A + (A' - A))) y) ∧
    ∀ y ∈ segment ℝ A (A + (A' - A)),
      ‖innerSL ℝ (gradf y) - innerSL ℝ (gradf A)‖ ≤ L * ‖y - A‖ := by
  have hseg : segment ℝ A (A + (A' - A)) ⊆ opUnitBall m n := by
    rw [add_sub_cancel]
    exact convex_opUnitBall.segment_subset hA hA'
  refine ⟨fun y hy ↦ (hf.hasFDerivAt (hseg hy)).hasFDerivWithinAt, fun y hy ↦ ?_⟩
  rw [← map_sub, innerSL_apply_norm]
  exact hf.lipschitz y (hseg hy) A hA

/-- **The pullback bound along a step that stays in the operator-norm unit ball.** For `A, A'` in
the ball and any matrix `Z`,
`f A' ≤ f A + tr ((gradf A)ᵀ Z) + L / 2 * ‖A' - A‖ ^ 2 + G * ‖A' - A - Z‖`. -/
theorem le_add_trace_add_add (hf : SmoothOnOpBall f gradf L G) {A A' : Matrix m n ℝ}
    (hA : A ∈ opUnitBall m n) (hA' : A' ∈ opUnitBall m n) (Z : Matrix m n ℝ) :
    f A' ≤ f A + trace ((gradf A)ᵀ * Z) + L / 2 * ‖A' - A‖ ^ 2 + G * ‖A' - A - Z‖ := by
  obtain ⟨hD, hL⟩ := hf.descent_hyps hA hA'
  have h := le_add_apply_add_add_of_norm_sub_le hD hL
    ((innerSL_apply_norm _ _).trans_le (hf.norm_le A hA)) Z
  rwa [add_sub_cancel, innerSL_apply_apply, frobenius_real_inner_eq_trace_transpose_mul] at h

/-- **The descent lemma on the operator-norm unit ball.** For `A, A'` in the ball,
`f A' ≤ f A + tr ((gradf A)ᵀ (A' - A)) + L / 2 * ‖A' - A‖ ^ 2`. -/
theorem le_add_trace_add (hf : SmoothOnOpBall f gradf L G) {A A' : Matrix m n ℝ}
    (hA : A ∈ opUnitBall m n) (hA' : A' ∈ opUnitBall m n) :
    f A' ≤ f A + trace ((gradf A)ᵀ * (A' - A)) + L / 2 * ‖A' - A‖ ^ 2 := by
  simpa using hf.le_add_trace_add_add hA hA' (A' - A)

/-- **The mean value bound on the operator-norm unit ball.** For `A, A'` in the ball,
`|f A' - f A| ≤ G * ‖A' - A‖`. -/
theorem abs_sub_le (hf : SmoothOnOpBall f gradf L G) {A A' : Matrix m n ℝ}
    (hA : A ∈ opUnitBall m n) (hA' : A' ∈ opUnitBall m n) :
    |f A' - f A| ≤ G * ‖A' - A‖ := by
  rw [← Real.norm_eq_abs]
  exact convex_opUnitBall.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun B ↦ innerSL ℝ (gradf B)) (fun B hB ↦ (hf.hasFDerivAt hB).hasFDerivWithinAt)
    (fun B hB ↦ (innerSL_apply_norm _ _).trans_le (hf.norm_le B hB)) hA hA'

/-- **The pullback constant from first- and second-order retraction bounds.** Let `A, A'` lie in
the operator-norm unit ball, and let `Z` be a matrix with `‖A' - A‖ ≤ α * ‖Z‖` and
`‖A' - A - Z‖ ≤ β * ‖Z‖ ^ 2`. Then
`f A' ≤ f A + tr ((gradf A)ᵀ Z) + (L * α ^ 2 / 2 + G * β) * ‖Z‖ ^ 2`. -/
theorem le_add_trace_add_mul_sq (hf : SmoothOnOpBall f gradf L G)
    {A A' Z : Matrix m n ℝ} {α β : ℝ} (hA : A ∈ opUnitBall m n) (hA' : A' ∈ opUnitBall m n)
    (hα : ‖A' - A‖ ≤ α * ‖Z‖) (hβ : ‖A' - A - Z‖ ≤ β * ‖Z‖ ^ 2) :
    f A' ≤ f A + trace ((gradf A)ᵀ * Z) + (L * α ^ 2 / 2 + G * β) * ‖Z‖ ^ 2 := by
  rcases eq_or_ne Z 0 with rfl | hZ
  · rw [norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at hα
    simp [hα]
  obtain ⟨hD, hL⟩ := hf.descent_hyps hA hA'
  have h := le_add_apply_add_mul_sq_of_norm_sub_le hD hL (hf.lipschitz_nonneg hZ)
    ((innerSL_apply_norm _ _).trans_le (hf.norm_le A hA)) hα hβ
  rwa [add_sub_cancel, innerSL_apply_apply, frobenius_real_inner_eq_trace_transpose_mul] at h

end SmoothOnOpBall

/-- A linear cost `A ↦ tr (Cᵀ A)` satisfies `SmoothOnOpBall` with gradient `C`, Lipschitz
constant `0` and gradient bound `‖C‖`. -/
theorem smoothOnOpBall_trace_transpose_mul (C : Matrix m n ℝ) :
    SmoothOnOpBall (fun A ↦ trace (Cᵀ * A)) (fun _ ↦ C) 0 ‖C‖ :=
  .of_hasFDerivAt (fun A _ ↦ hasFDerivAt_trace_transpose_mul C A) (fun _ _ _ _ ↦ by simp)
    fun _ _ ↦ le_rfl

end TauCeti
