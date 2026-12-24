/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Smooth costs on the operator-norm unit ball of real matrices

Let `B` be the set of real `m × n` matrices of Euclidean operator norm at most one
(`TauCeti.opUnitBall`). It is convex, it is symmetric, and it contains every matrix with
orthonormal columns, so it contains the Stiefel manifold `{X | Xᵀ X = 1}` together with all
segments between its points.

`TauCeti.SmoothOnOpBall f gradf L G` is a hypothesis on a cost `f` defined on all real `m × n`
matrices, suited to first-order methods on the Stiefel manifold whose iterates stay in `B`: on
`B`, `f` is differentiable with Frobenius gradient `gradf`, that is
`fderiv ℝ f A Z = tr ((gradf A)ᵀ Z)`, the gradient is `L`-Lipschitz and bounded by `G`, both in
the Frobenius norm.

Under this hypothesis, for `A, A' ∈ B`:

* `TauCeti.SmoothOnOpBall.le_add_trace_add`: the descent lemma
  `f A' ≤ f A + tr ((gradf A)ᵀ (A' - A)) + L / 2 * ‖A' - A‖ ^ 2`, from the general
  `TauCeti.le_add_apply_add_of_norm_sub_le` on the segment `[A, A']`, which lies in `B`;
* `TauCeti.SmoothOnOpBall.abs_sub_le`: the mean value bound `|f A' - f A| ≤ G * ‖A' - A‖`;
* `TauCeti.SmoothOnOpBall.le_add_trace_add_add`: for every `Z`,
  `f A' ≤ f A + tr ((gradf A)ᵀ Z) + L / 2 * ‖A' - A‖ ^ 2 + G * ‖A' - A - Z‖`;
* `TauCeti.SmoothOnOpBall.le_add_trace_add_mul_sq`: hence, if `‖A' - A‖ ≤ α ‖Z‖` and
  `‖A' - A - Z‖ ≤ β ‖Z‖ ^ 2`, then `f A' ≤ f A + tr ((gradf A)ᵀ Z) + (L α² / 2 + G β) ‖Z‖ ^ 2`.

The last statement is the second-order bound on the pullback `f ∘ R_X` of a cost along a
retraction `R`, with constant `L α² / 2 + G β`, of N. Boumal, P.-A. Absil and C. Cartis, *Global
rates of convergence for nonconvex optimization on manifolds*, IMA J. Numer. Anal. 39 (2019),
arXiv:1605.08101v2, Lemma 4 and Appendix B, (29)–(32). Here `A = X` is a point of the manifold,
`Z` a tangent vector and `A' = R_X(Z)` the retracted step, which lies in `B` whenever it has
orthonormal columns (`TauCeti.mem_opUnitBall_of_transpose_mul_self_eq_one`). No sign condition
on the constants is needed: the hypothesis forces `0 ≤ G` (`TauCeti.SmoothOnOpBall.bound_nonneg`)
and, unless every `m × n` matrix is zero, `0 ≤ L` (`TauCeti.SmoothOnOpBall.lipschitz_nonneg`).

A linear cost `A ↦ tr (Cᵀ A)` satisfies the hypothesis with `L = 0` and `G = ‖C‖`
(`TauCeti.smoothOnOpBall_trace_transpose_mul`).

The operator norm of a matrix `A` is `‖(toEuclideanLin A).toContinuousLinearMap‖`, the right side
of Mathlib's `Matrix.l2_opNorm_def`; matrices otherwise carry the Frobenius norm of
`Matrix.Norms.Frobenius`, and no second matrix norm instance is opened.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius InnerProductSpace

namespace TauCeti

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The unit ball of the Euclidean operator norm, `{A | ‖A‖_op ≤ 1}`, in the real `m × n`
matrices. -/
def opUnitBall (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    Set (Matrix m n ℝ) :=
  {A | ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤ 1}

theorem mem_opUnitBall {A : Matrix m n ℝ} :
    A ∈ opUnitBall m n ↔ ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤ 1 :=
  Iff.rfl

@[simp]
theorem zero_mem_opUnitBall : (0 : Matrix m n ℝ) ∈ opUnitBall m n := by
  simp [mem_opUnitBall]

@[simp]
theorem neg_mem_opUnitBall {A : Matrix m n ℝ} : -A ∈ opUnitBall m n ↔ A ∈ opUnitBall m n := by
  simp only [mem_opUnitBall, map_neg, norm_neg]

/-- The operator-norm unit ball is convex. -/
theorem convex_opUnitBall : Convex ℝ (opUnitBall m n) := by
  intro A hA B hB a b ha hb hab
  rw [mem_opUnitBall, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
  calc _ ≤ ‖a • (toEuclideanLin A).toContinuousLinearMap‖ +
        ‖b • (toEuclideanLin B).toContinuousLinearMap‖ := norm_add_le _ _
    _ = a * ‖(toEuclideanLin A).toContinuousLinearMap‖ +
        b * ‖(toEuclideanLin B).toContinuousLinearMap‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (mem_opUnitBall.mp hA) ha)
        (mul_le_mul_of_nonneg_left (mem_opUnitBall.mp hB) hb)
    _ = 1 := by rw [mul_one, mul_one, hab]

/-- A real matrix with orthonormal columns lies in the operator-norm unit ball. -/
theorem mem_opUnitBall_of_transpose_mul_self_eq_one {X : Matrix m n ℝ} (hX : Xᵀ * X = 1) :
    X ∈ opUnitBall m n := by
  have hX' : Xᴴ * X = 1 := by rwa [conjTranspose_eq_transpose_of_trivial]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, LinearMap.coe_toContinuousLinearMap', ← coe_toEuclideanLinearIsometry hX',
    LinearIsometry.norm_map]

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
private theorem hasFDerivAt (hf : SmoothOnOpBall f gradf L G) {A : Matrix m n ℝ}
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

/-- **The descent lemma on the operator-norm unit ball.** For `A, A'` in the ball,
`f A' ≤ f A + tr ((gradf A)ᵀ (A' - A)) + L / 2 * ‖A' - A‖ ^ 2`. -/
theorem le_add_trace_add (hf : SmoothOnOpBall f gradf L G) {A A' : Matrix m n ℝ}
    (hA : A ∈ opUnitBall m n) (hA' : A' ∈ opUnitBall m n) :
    f A' ≤ f A + trace ((gradf A)ᵀ * (A' - A)) + L / 2 * ‖A' - A‖ ^ 2 := by
  have hseg : segment ℝ A (A + (A' - A)) ⊆ opUnitBall m n := by
    rw [add_sub_cancel]
    exact convex_opUnitBall.segment_subset hA hA'
  have h := le_add_apply_add_of_norm_sub_le (f := f) (x := A) (h := A' - A) (L := L)
    (D := fun y ↦ innerSL ℝ (gradf y)) (fun y hy ↦ (hf.hasFDerivAt (hseg hy)).hasFDerivWithinAt)
    (fun y hy ↦ by
      rw [← map_sub, innerSL_apply_norm]
      exact hf.lipschitz y (hseg hy) A hA)
  rwa [add_sub_cancel, innerSL_apply_apply, frobenius_real_inner_eq_trace_transpose_mul] at h

/-- **The mean value bound on the operator-norm unit ball.** For `A, A'` in the ball,
`|f A' - f A| ≤ G * ‖A' - A‖`. -/
theorem abs_sub_le (hf : SmoothOnOpBall f gradf L G) {A A' : Matrix m n ℝ}
    (hA : A ∈ opUnitBall m n) (hA' : A' ∈ opUnitBall m n) :
    |f A' - f A| ≤ G * ‖A' - A‖ := by
  rw [← Real.norm_eq_abs]
  exact convex_opUnitBall.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun B ↦ innerSL ℝ (gradf B)) (fun B hB ↦ (hf.hasFDerivAt hB).hasFDerivWithinAt)
    (fun B hB ↦ (innerSL_apply_norm _ _).trans_le (hf.norm_le B hB)) hA hA'

/-- **The pullback bound along a step that stays in the operator-norm unit ball.** For `A, A'` in
the ball and any matrix `Z`,
`f A' ≤ f A + tr ((gradf A)ᵀ Z) + L / 2 * ‖A' - A‖ ^ 2 + G * ‖A' - A - Z‖`. -/
theorem le_add_trace_add_add (hf : SmoothOnOpBall f gradf L G) {A A' : Matrix m n ℝ}
    (hA : A ∈ opUnitBall m n) (hA' : A' ∈ opUnitBall m n) (Z : Matrix m n ℝ) :
    f A' ≤ f A + trace ((gradf A)ᵀ * Z) + L / 2 * ‖A' - A‖ ^ 2 + G * ‖A' - A - Z‖ := by
  have hrem : trace ((gradf A)ᵀ * (A' - A - Z)) ≤ G * ‖A' - A - Z‖ := by
    rw [← frobenius_real_inner_eq_trace_transpose_mul]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hf.norm_le A hA) (norm_nonneg _))
  have hsplit : trace ((gradf A)ᵀ * (A' - A)) =
      trace ((gradf A)ᵀ * Z) + trace ((gradf A)ᵀ * (A' - A - Z)) := by
    rw [← trace_add, ← Matrix.mul_add, add_sub_cancel]
  linarith [hf.le_add_trace_add hA hA']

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
  have hL := hf.lipschitz_nonneg hZ
  have h₁ : L / 2 * ‖A' - A‖ ^ 2 ≤ L / 2 * (α * ‖Z‖) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hα 2) (by positivity)
  have h₂ : G * ‖A' - A - Z‖ ≤ G * (β * ‖Z‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hβ hf.bound_nonneg
  linarith [hf.le_add_trace_add_add hA hA' Z]

end SmoothOnOpBall

omit [DecidableEq n] in
/-- A linear cost `A ↦ tr (Cᵀ A)` has derivative the Frobenius inner product with `C`. -/
private theorem hasFDerivAt_trace_transpose_mul (C A : Matrix m n ℝ) :
    HasFDerivAt (fun A : Matrix m n ℝ ↦ trace (Cᵀ * A)) (innerSL ℝ C) A := by
  simp_rw [← frobenius_real_inner_eq_trace_transpose_mul]
  exact (innerSL ℝ C).hasFDerivAt

/-- A linear cost `A ↦ tr (Cᵀ A)` satisfies `SmoothOnOpBall` with gradient `C`, Lipschitz
constant `0` and gradient bound `‖C‖`. -/
theorem smoothOnOpBall_trace_transpose_mul (C : Matrix m n ℝ) :
    SmoothOnOpBall (fun A ↦ trace (Cᵀ * A)) (fun _ ↦ C) 0 ‖C‖ where
  differentiableAt A _ := (hasFDerivAt_trace_transpose_mul C A).differentiableAt
  fderiv_apply A _ Z := by
    -- As in `SmoothOnOpBall.hasFDerivAt`, the two sides of `e` carry the entrywise and the
    -- Frobenius topology, which agree after unfolding instances.
    have e : fderiv ℝ (fun A : Matrix m n ℝ ↦ trace (Cᵀ * A)) A = innerSL ℝ C :=
      (hasFDerivAt_trace_transpose_mul C A).fderiv
    rw [e]
    exact frobenius_real_inner_eq_trace_transpose_mul _ _
  lipschitz _ _ _ _ := by simp
  norm_le _ _ := le_rfl

end TauCeti
