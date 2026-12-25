/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.Polar.Rectangular
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Polar.Stiefel.Distance
import TauCeti.Analysis.Matrix.Polar.Stiefel.Remainder
import TauCeti.Analysis.Matrix.SingularValues

/-!
# The pullback constant of the Stiefel polar retraction

A cost `f` on real `m × n` matrices is smooth on the operator-norm unit ball
`B = {A | ‖A‖_op ≤ 1}` with constants `L` and `G` (`TauCeti.SmoothOnOpBall f gradf L G`) when at
every point of `B` it has gradient `gradf A` for the Frobenius inner product, that is
`Df(A) Z = tr ((gradf A)ᵀ Z)`, the gradient is `L`-Lipschitz on `B` and bounded by `G` there, both
in the Frobenius norm. The ball `B` contains every matrix with orthonormal columns. The structure
can equally be built from `fderiv` (`TauCeti.SmoothOnOpBall.of_fderiv`), and it gives back
differentiability and the formula for `fderiv` (`TauCeti.SmoothOnOpBall.differentiableAt`,
`TauCeti.SmoothOnOpBall.fderiv_apply`). Its constants are nonnegative
(`TauCeti.SmoothOnOpBall.norm_bound_nonneg`, and `TauCeti.SmoothOnOpBall.lipschitz_nonneg` when
there is a row and a column).

For such a cost, a matrix `X` with orthonormal columns and a tangent step `Z` at `X`
(`Xᵀ Z + Zᵀ X = 0`), with `R` the polar factor of `X + Z`,

`f R ≤ f X + tr ((gradf X)ᵀ Z) + ((L + G) / 2) ‖Z‖²`

(`TauCeti.SmoothOnOpBall.apply_polarFactor_add_le_of_tangent`). This is the pullback bound of
Boumal, Absil and Cartis with an explicit constant: their argument gives `L α² / 2 + G β` from
`‖R - X‖ ≤ α ‖Z‖` and `‖R - X - Z‖ ≤ β ‖Z‖²`, and for the polar retraction `α = 1` and `β = 1 / 2`
(`Matrix.frobenius_norm_polarFactor_add_sub_le_of_tangent`,
`Matrix.frobenius_norm_polarFactor_add_sub_sub_le_of_tangent`). The proof applies the descent
lemma on the segment from `X` to `R`, which lies in the convex set `B`. A linear cost
`A ↦ tr (Cᵀ A)` satisfies the hypotheses with `L = 0` and `G = ‖C‖`
(`TauCeti.smoothOnOpBall_trace_transpose_mul`).

## References

* N. Boumal, P.-A. Absil and C. Cartis, *Global rates of convergence for nonconvex optimization on
  manifolds*, IMA J. Numer. Anal. 39 (2019), Lemma 4 and Appendix B.
* N. Boumal, *An Introduction to Optimization on Smooth Manifolds*, §7.3, for the polar
  retraction.
-/

public section

open scoped Matrix.Norms.Frobenius
open Matrix

namespace TauCeti

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The closed unit ball of the Euclidean operator norm on real `m × n` matrices. -/
def opUnitBall (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] : Set (Matrix m n ℝ) :=
  {A | ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤ 1}

/-- Membership in the operator-norm unit ball. -/
@[simp]
theorem mem_opUnitBall {A : Matrix m n ℝ} :
    A ∈ opUnitBall m n ↔ ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤ 1 :=
  Iff.rfl

/-- The zero matrix lies in the operator-norm unit ball. -/
theorem zero_mem_opUnitBall : (0 : Matrix m n ℝ) ∈ opUnitBall m n := by
  simp

/-- The operator-norm unit ball is convex. -/
theorem convex_opUnitBall : Convex ℝ (opUnitBall m n) := by
  have h : opUnitBall m n =
      (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ toEuclideanLin.toLinearMap) ⁻¹'
        Metric.closedBall (0 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) 1 := by
    ext A
    simp
  rw [h]
  exact (convex_closedBall _ _).linear_preimage _

/-- A matrix with orthonormal columns lies in the operator-norm unit ball. -/
theorem mem_opUnitBall_of_transpose_mul_self_eq_one {X : Matrix m n ℝ} (hX : Xᵀ * X = 1) :
    X ∈ opUnitBall m n := by
  have hX' : Xᴴ * X = 1 := by rwa [conjTranspose_eq_transpose_of_trivial]
  rw [mem_opUnitBall, ← toEuclideanLinearIsometry_toLinearMap hX']
  exact (toEuclideanLinearIsometry hX').norm_toContinuousLinearMap_le

/-- A cost `f` on real matrices is smooth on the operator-norm unit ball with constants `L` and
`G`: at every point `A` of the ball it has gradient `gradf A` for the Frobenius inner product, so
that `Df(A) Z = tr ((gradf A)ᵀ Z)`, and on the ball this gradient is `L`-Lipschitz and bounded by
`G`, both in the Frobenius norm. -/
structure SmoothOnOpBall (f : Matrix m n ℝ → ℝ) (gradf : Matrix m n ℝ → Matrix m n ℝ)
    (L G : ℝ) : Prop where
  /-- At each point of the ball, `gradf A` is the Frobenius gradient of `f`. -/
  hasGradientAt : ∀ A ∈ opUnitBall m n, HasGradientAt f (gradf A) A
  /-- The gradient is `L`-Lipschitz on the ball. -/
  lipschitz : ∀ A ∈ opUnitBall m n, ∀ A' ∈ opUnitBall m n, ‖gradf A - gradf A'‖ ≤ L * ‖A - A'‖
  /-- The gradient is bounded by `G` on the ball. -/
  norm_le : ∀ A ∈ opUnitBall m n, ‖gradf A‖ ≤ G

/-- A linear cost `A ↦ tr (Cᵀ A)` is smooth on the operator-norm unit ball, with constant gradient
`C`, Lipschitz constant `0` and gradient bound `‖C‖`. -/
theorem smoothOnOpBall_trace_transpose_mul (C : Matrix m n ℝ) :
    SmoothOnOpBall (fun A ↦ (Cᵀ * A).trace) (fun _ ↦ C) 0 ‖C‖ where
  hasGradientAt A _ := by
    have h : (fun A ↦ (Cᵀ * A).trace) = fun A ↦ inner ℝ C A := by
      ext A
      rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial]
    rw [h]
    exact hasGradientAt_inner_const_left C A
  lipschitz _ _ _ _ := by simp
  norm_le _ _ := le_rfl

namespace SmoothOnOpBall

variable {f : Matrix m n ℝ → ℝ} {gradf : Matrix m n ℝ → Matrix m n ℝ} {L G : ℝ}

/-- A cost is smooth on the operator-norm unit ball as soon as it is differentiable at every point
of the ball, with derivative `Z ↦ tr ((gradf A)ᵀ Z)` there, and its gradient `gradf` is
`L`-Lipschitz and bounded by `G` on the ball. -/
theorem of_fderiv (hd : ∀ A ∈ opUnitBall m n, DifferentiableAt ℝ f A)
    (hD : ∀ A ∈ opUnitBall m n, ∀ Z, fderiv ℝ f A Z = ((gradf A)ᵀ * Z).trace)
    (lipschitz : ∀ A ∈ opUnitBall m n, ∀ A' ∈ opUnitBall m n,
      ‖gradf A - gradf A'‖ ≤ L * ‖A - A'‖)
    (norm_le : ∀ A ∈ opUnitBall m n, ‖gradf A‖ ≤ G) :
    SmoothOnOpBall f gradf L G where
  hasGradientAt A hA := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hd A hA).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun Z ↦ ?_)
    rw [hD A hA Z, ← conjTranspose_eq_transpose_of_trivial,
      ← frobenius_inner_eq_trace_conjTranspose_mul]
    -- the derivative of `f` is taken for the product topology and `toDual` for the Frobenius
    -- topology, which agree by `rfl` (`Matrix.frobeniusTopologicalSpace_eq`)
    rfl
  lipschitz := lipschitz
  norm_le := norm_le

/-- A cost that is smooth on the operator-norm unit ball is differentiable at its points. -/
theorem differentiableAt (hf : SmoothOnOpBall f gradf L G) {A : Matrix m n ℝ}
    (hA : A ∈ opUnitBall m n) : DifferentiableAt ℝ f A :=
  -- the gradient gives differentiability for the Frobenius topology and the goal is for the
  -- product topology on matrices, which agree by `rfl` (`Matrix.frobeniusTopologicalSpace_eq`)
  (hf.hasGradientAt A hA).differentiableAt

/-- The derivative of `f` at a point of the ball is the trace pairing with the gradient. -/
theorem fderiv_apply (hf : SmoothOnOpBall f gradf L G) {A : Matrix m n ℝ}
    (hA : A ∈ opUnitBall m n) (Z : Matrix m n ℝ) :
    fderiv ℝ f A Z = ((gradf A)ᵀ * Z).trace := by
  have h := (hf.hasGradientAt A hA).fderiv_apply (y := Z)
  rw [frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_eq_transpose_of_trivial] at h
  -- `h` is stated for the Frobenius topology and the goal for the product topology on matrices,
  -- which agree by `rfl` (`Matrix.frobeniusTopologicalSpace_eq`).
  exact h

/-- The gradient bound `G` of a cost smooth on the operator-norm unit ball is nonnegative. -/
theorem norm_bound_nonneg (hf : SmoothOnOpBall f gradf L G) : 0 ≤ G :=
  (norm_nonneg _).trans (hf.norm_le 0 zero_mem_opUnitBall)

/-- The Lipschitz constant `L` of a cost smooth on the operator-norm unit ball is nonnegative as
soon as there is a nonzero matrix `A`. -/
theorem lipschitz_nonneg_of_ne_zero (hf : SmoothOnOpBall f gradf L G) {A : Matrix m n ℝ}
    (hA₀ : A ≠ 0) : 0 ≤ L := by
  -- `A`, scaled to operator norm `1`, is a nonzero matrix in the ball
  set c := ‖(toEuclideanLin A).toContinuousLinearMap‖
  have hc : 0 < c := norm_pos_iff.2
    (LinearMap.toContinuousLinearMap.map_ne_zero_iff.2 (toEuclideanLin.map_ne_zero_iff.2 hA₀))
  have hB : c⁻¹ • A ∈ opUnitBall m n := by
    rw [mem_opUnitBall, map_smul, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le),
      inv_mul_cancel₀ hc.ne']
  have h := (norm_nonneg _).trans (hf.lipschitz _ hB 0 zero_mem_opUnitBall)
  rw [sub_zero] at h
  exact nonneg_of_mul_nonneg_left h (norm_pos_iff.2 (smul_ne_zero (inv_ne_zero hc.ne') hA₀))

/-- The Lipschitz constant `L` of a cost smooth on the operator-norm unit ball is nonnegative when
there is at least one row and one column. -/
theorem lipschitz_nonneg [Nonempty m] [Nonempty n] (hf : SmoothOnOpBall f gradf L G) : 0 ≤ L :=
  -- the all-ones matrix is nonzero
  hf.lipschitz_nonneg_of_ne_zero (A := Matrix.of fun _ _ ↦ 1) fun h ↦
    one_ne_zero (congrFun (congrFun h (Classical.arbitrary m)) (Classical.arbitrary n))

/-- **The pullback constant of the polar retraction.** If `f` is smooth on the operator-norm
unit ball with constants `L` and `G`, `X` has orthonormal columns and `Z` is tangent at `X`, then
`f (U_(X+Z)) ≤ f X + tr ((gradf X)ᵀ Z) + ((L + G) / 2) ‖Z‖²` in the Frobenius norm. -/
theorem apply_polarFactor_add_le_of_tangent (hf : SmoothOnOpBall f gradf L G)
    {X Z : Matrix m n ℝ} (hX : Xᵀ * X = 1) (hZ : Xᵀ * Z + Zᵀ * X = 0) :
    f (X + Z).polarFactor ≤ f X + ((gradf X)ᵀ * Z).trace + (L + G) / 2 * ‖Z‖ ^ 2 := by
  set R := (X + Z).polarFactor
  have hXB := mem_opUnitBall_of_transpose_mul_self_eq_one hX
  have hseg : segment ℝ X (X + (R - X)) ⊆ opUnitBall m n := by
    rw [add_sub_cancel]
    exact convex_opUnitBall.segment_subset hXB (mem_opUnitBall_of_transpose_mul_self_eq_one
      (X.transpose_polarFactor_add_mul_self_eq_one_of_tangent hX hZ))
  -- the descent lemma on the segment from `X` to `R`
  have hdesc := le_add_apply_add_of_norm_sub_le (f := f) (L := L)
    (D := fun y ↦ InnerProductSpace.toDual ℝ _ (gradf y))
    (fun y hy ↦ (hf.hasGradientAt y (hseg hy)).hasFDerivAt.hasFDerivWithinAt)
    (fun y hy ↦ by
      rw [← map_sub, LinearIsometryEquiv.norm_map]
      exact hf.lipschitz y (hseg hy) X hXB)
  rw [add_sub_cancel, InnerProductSpace.toDual_apply_apply] at hdesc
  -- the first-order term: the pairing with `Z`, plus the pairing with the quadratic remainder
  have hsplit : inner ℝ (gradf X) (R - X) =
      ((gradf X)ᵀ * Z).trace + inner ℝ (gradf X) (R - X - Z) := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← frobenius_inner_eq_trace_conjTranspose_mul,
      ← inner_add_right, add_sub_cancel]
  have hG : 0 ≤ G := hf.norm_bound_nonneg
  have hrem : inner ℝ (gradf X) (R - X - Z) ≤ G * (‖Z‖ ^ 2 / 2) :=
    (real_inner_le_norm _ _).trans (mul_le_mul (hf.norm_le X hXB)
      (X.frobenius_norm_polarFactor_add_sub_sub_le_of_tangent hX hZ) (norm_nonneg _) hG)
  -- the second-order term: `‖R - X‖ ≤ ‖Z‖`, and `0 ≤ L` unless there are no columns
  have hsq : L / 2 * ‖R - X‖ ^ 2 ≤ L / 2 * ‖Z‖ ^ 2 := by
    have hcard : ‖X‖ ^ 2 = Fintype.card n :=
      frobenius_norm_sq_eq_card_of_conjTranspose_mul_self_eq_one hX
    rcases Nat.eq_zero_or_pos (Fintype.card n) with h₀ | hpos
    · rw [X.frobenius_norm_polarFactor_add_sub_sq_of_tangent hX hZ,
        Z.frobenius_norm_sq_eq_sum_sq_singularValues_of_min_le (min_le_right _ _), h₀]
      simp
    · have hX₀ : X ≠ 0 := by
        rintro rfl
        rw [norm_zero, zero_pow two_ne_zero] at hcard
        exact hpos.ne (by exact_mod_cast hcard)
      have hL : 0 ≤ L := hf.lipschitz_nonneg_of_ne_zero hX₀
      gcongr
      exact X.frobenius_norm_polarFactor_add_sub_le_of_tangent hX hZ
  linarith

end SmoothOnOpBall

end TauCeti
