/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Basic
public import TauCeti.Analysis.Matrix.Scatter

import TauCeti.Analysis.InnerProductSpace.Frame.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Least squares with an intercept

Let `x : κ → E` be finitely many points of a real inner product space and `t : κ → ℝ` real
targets. Fitting the affine function `v ↦ ⟪w, v⟫ + w₀` to the data by least squares means
minimizing the residual sum of squares `∑ᵢ (⟪w, xᵢ⟫ + w₀ - tᵢ) ^ 2` over all pairs `(w, w₀)`.
This file characterizes the minimizers.

The objective is the squared residual norm of the linear map `(w, w₀) ↦ (⟪w, xᵢ⟫ + w₀)ᵢ`, so its
minimizers are the least-squares solutions of that map in the sense of
`LinearMap.IsLeastSquares`, and they are described by the orthogonality of the residual to the
range (`LinearMap.isLeastSquares_iff_sub_mem_orthogonal_range`). Written out, this gives the
*normal equations*: the residuals `rᵢ = ⟪w, xᵢ⟫ + w₀ - tᵢ` satisfy `∑ᵢ rᵢ = 0` and
`∑ᵢ rᵢ • xᵢ = 0`.

For a nonempty sample with mean `m` and target mean `tbar`, the first normal equation says that
the intercept is `w₀ = tbar - ⟪w, m⟫`, so the fitted affine function passes through `(m, tbar)`, and
the second then becomes the centred equation `S w = ∑ᵢ tᵢ • (xᵢ - m)`, where `S` is the centred
scatter operator `TauCeti.centeredScatter` of the points. When the points lie in a Euclidean
space and their scatter matrix `TauCeti.scatterMatrix` is invertible, which for this positive
semidefinite matrix means positive definite, this determines the minimizer:
`w = S⁻¹ ∑ᵢ tᵢ • (xᵢ - m)`.

This is the form in which least squares enters Fisher's linear discriminant: with suitably coded
two-class targets the least-squares direction is a multiple of Fisher's direction (Bishop,
§4.1.5).

## Main statements

* `TauCeti.forall_sum_sq_inner_add_sub_le_iff`: `(w, w₀)` minimizes the residual sum of squares
  if and only if the normal equations `∑ᵢ rᵢ = 0` and `∑ᵢ rᵢ • xᵢ = 0` hold.
* `TauCeti.forall_sum_sq_inner_add_sub_le_iff_centeredScatter`: for a nonempty sample, `(w, w₀)`
  is a minimizer if and only if `w₀ = tbar - ⟪w, m⟫` and `centeredScatter ℝ x w = ∑ᵢ tᵢ • (xᵢ - m)`.
* `TauCeti.forall_sum_sq_inner_add_sub_le_iff_of_det_ne_zero`: for points of
  `EuclideanSpace ℝ d` with invertible (equivalently, positive definite) scatter matrix `S`, the
  unique minimizer is `w = S⁻¹ ∑ᵢ tᵢ • (xᵢ - m)`, `w₀ = tbar - ⟪w, m⟫`.

## References

* C. M. Bishop, *Pattern Recognition and Machine Learning*, Springer, 2006, §4.1.5,
  (4.31)–(4.38), pp. 189–190.
-/

public section

open Finset Matrix
open scoped RealInnerProductSpace

namespace TauCeti

variable {κ E : Type*} [Fintype κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The design map `(w, w₀) ↦ (⟪w, xᵢ⟫ + w₀)ᵢ` of the affine least-squares problem: the analysis
map of the points, plus that of the constant family `1` on the intercept. -/
private noncomputable def interceptDesign (x : κ → E) : E × ℝ →ₗ[ℝ] EuclideanSpace ℝ κ :=
  (analysisMap ℝ x).coprod (analysisMap ℝ fun _ : κ ↦ (1 : ℝ))

omit [Fintype κ] in
private theorem interceptDesign_apply (x : κ → E) (p : E × ℝ) (i : κ) :
    interceptDesign x p i = ⟪p.1, x i⟫ + p.2 := by
  simp [interceptDesign, real_inner_comm]

/-- The residual sum of squares of `(w, w₀)` is the squared distance from the targets to the
value of the design map. -/
private theorem norm_sub_interceptDesign_sq (x : κ → E) (t : κ → ℝ) (p : E × ℝ) :
    ‖WithLp.toLp 2 t - interceptDesign x p‖ ^ 2 = ∑ i, (⟪p.1, x i⟫ + p.2 - t i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [PiLp.sub_apply, interceptDesign_apply, sub_sq_comm]

/-- **Normal equations of least squares with an intercept.** The pair `(w, w₀)` minimizes the
residual sum of squares `∑ᵢ (⟪w, xᵢ⟫ + w₀ - tᵢ) ^ 2` if and only if its residuals
`rᵢ = ⟪w, xᵢ⟫ + w₀ - tᵢ` satisfy `∑ᵢ rᵢ = 0` and `∑ᵢ rᵢ • xᵢ = 0`. -/
theorem forall_sum_sq_inner_add_sub_le_iff (x : κ → E) (t : κ → ℝ) (w : E) (w₀ : ℝ) :
    (∀ (v : E) (v₀ : ℝ),
        ∑ i, (⟪w, x i⟫ + w₀ - t i) ^ 2 ≤ ∑ i, (⟪v, x i⟫ + v₀ - t i) ^ 2) ↔
      ∑ i, (⟪w, x i⟫ + w₀ - t i) = 0 ∧ ∑ i, (⟪w, x i⟫ + w₀ - t i) • x i = 0 := by
  set r : κ → ℝ := fun i ↦ ⟪w, x i⟫ + w₀ - t i with hr
  have hls : (∀ (v : E) (v₀ : ℝ), ∑ i, r i ^ 2 ≤ ∑ i, (⟪v, x i⟫ + v₀ - t i) ^ 2) ↔
      (interceptDesign x).IsLeastSquares (WithLp.toLp 2 t) (w, w₀) := by
    simp only [LinearMap.isLeastSquares_def, Prod.forall]
    refine forall₂_congr fun v v₀ ↦ ?_
    rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero,
      norm_sub_interceptDesign_sq, norm_sub_interceptDesign_sq]
  -- Pairing the residual with the value of the design map at `(v, v₀)`.
  have hpair (v : E) (v₀ : ℝ) :
      ⟪interceptDesign x (v, v₀), WithLp.toLp 2 t - interceptDesign x (w, w₀)⟫ =
        -(⟪v, ∑ i, r i • x i⟫ + v₀ * ∑ i, r i) := by
    have hρ : WithLp.toLp 2 t - interceptDesign x (w, w₀) = WithLp.toLp 2 (-r) := by
      ext i
      simp [interceptDesign_apply, hr]
    rw [hρ, interceptDesign, LinearMap.coprod_apply, inner_add_left, real_inner_comm,
      ← inner_synthesisMap_left, real_inner_comm (WithLp.toLp 2 (-r)), ← inner_synthesisMap_left,
      synthesisMap_apply, synthesisMap_apply]
    simp only [Pi.neg_apply, neg_smul, sum_neg_distrib, real_inner_comm v, inner_neg_right,
      smul_eq_mul, mul_one, RCLike.inner_apply, conj_trivial, mul_neg, neg_add_rev]
    ring
  -- The residual is orthogonal to the range exactly when it pairs to zero with every value
  -- `⟪v, xᵢ⟫ + v₀` of the design map.
  have horth : (∀ (v : E) (v₀ : ℝ), ⟪v, ∑ i, r i • x i⟫ + v₀ * ∑ i, r i = 0) ↔
      (interceptDesign x).IsLeastSquares (WithLp.toLp 2 t) (w, w₀) := by
    rw [LinearMap.isLeastSquares_iff_sub_mem_orthogonal_range, Submodule.mem_orthogonal]
    simp only [LinearMap.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
    simp only [Prod.forall, hpair, neg_eq_zero]
  rw [hls, ← horth]
  refine ⟨fun h ↦ ?_, fun h v v₀ ↦ by rw [h.1, h.2, inner_zero_right, mul_zero, add_zero]⟩
  have h₁ : ∑ i, r i = 0 := by simpa using h 0 1
  refine ⟨h₁, ?_⟩
  simpa [h₁] using h (∑ i, r i • x i) 0

variable [Nonempty κ]

/-- **Least squares with an intercept, centred form.** For a nonempty sample with mean
`m = finiteMean ℝ x` and target mean `tbar = finiteMean ℝ t`, the pair `(w, w₀)` minimizes the
residual sum of squares `∑ᵢ (⟪w, xᵢ⟫ + w₀ - tᵢ) ^ 2` if and only if `w₀ = tbar - ⟪w, m⟫` and
`w` solves `S w = ∑ᵢ tᵢ • (xᵢ - m)` for the centred scatter operator `S` of the points. -/
theorem forall_sum_sq_inner_add_sub_le_iff_centeredScatter (x : κ → E) (t : κ → ℝ) (w : E)
    (w₀ : ℝ) :
    (∀ (v : E) (v₀ : ℝ),
        ∑ i, (⟪w, x i⟫ + w₀ - t i) ^ 2 ≤ ∑ i, (⟪v, x i⟫ + v₀ - t i) ^ 2) ↔
      w₀ = finiteMean ℝ t - ⟪w, finiteMean ℝ x⟫ ∧
        centeredScatter ℝ x w = ∑ i, t i • (x i - finiteMean ℝ x) := by
  set m := finiteMean ℝ x with hm
  set tbar := finiteMean ℝ t
  have hn : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hxs : ∑ i, x i = (Fintype.card κ : ℝ) • m := sum_eq_card_smul_finiteMean (R := ℝ) x
  have hts : ∑ i, t i = (Fintype.card κ : ℝ) * tbar := by
    rw [sum_eq_card_smul_finiteMean (R := ℝ) t, smul_eq_mul]
  have hdev : ∑ i, (x i - m) = 0 := sum_sub_finiteMean x
  -- The first normal equation is `card κ * (⟪w, m⟫ + w₀ - tbar) = 0`.
  have hsum : ∑ i, (⟪w, x i⟫ + w₀ - t i) = (Fintype.card κ : ℝ) * (⟪w, m⟫ + w₀ - tbar) := by
    rw [sum_sub_distrib, sum_add_distrib, ← inner_sum, hxs, hts, real_inner_smul_right,
      sum_const, card_univ, nsmul_eq_mul]
    ring
  have hr0_iff : ∑ i, (⟪w, x i⟫ + w₀ - t i) = 0 ↔ w₀ = tbar - ⟪w, m⟫ := by
    rw [hsum, mul_eq_zero_iff_left hn, sub_eq_zero, eq_sub_iff_add_eq']
  rw [forall_sum_sq_inner_add_sub_le_iff, hr0_iff]
  refine and_congr_right fun hw₀ ↦ ?_
  -- Given the intercept, the residuals are `⟪w, xᵢ - m⟫ - (tᵢ - tbar)` and sum to `0`, so the
  -- second normal equation may be centred at `m`.
  have hr0 : ∑ i, (⟪w, x i⟫ + w₀ - t i) = 0 := hr0_iff.mpr hw₀
  have hres (i : κ) : ⟪w, x i⟫ + w₀ - t i = ⟪w, x i - m⟫ - (t i - tbar) := by
    rw [inner_sub_right]
    linarith
  have key : ∑ i, (⟪w, x i⟫ + w₀ - t i) • x i =
      centeredScatter ℝ x w - ∑ i, t i • (x i - m) := by
    have hcentre : ∑ i, (⟪w, x i⟫ + w₀ - t i) • x i =
        ∑ i, (⟪w, x i⟫ + w₀ - t i) • (x i - m) := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, hr0, zero_smul, sub_zero]
    rw [hcentre, centeredScatter_apply, ← hm]
    simp only [hres, sub_smul, sum_sub_distrib, ← smul_sum, hdev, smul_zero, sub_zero,
      real_inner_comm w]
  rw [key, sub_eq_zero]

/-- **Least squares with an intercept, explicit minimizer.** For a nonempty sample of points of
`EuclideanSpace ℝ d` whose scatter matrix `S` is invertible (equivalently positive definite,
since `S` is positive semidefinite), with mean `m` and target mean `tbar`, the pair `(w, w₀)`
minimizes the residual sum of squares `∑ᵢ (⟪w, xᵢ⟫ + w₀ - tᵢ) ^ 2` if and only if
`w = S⁻¹ ∑ᵢ tᵢ • (xᵢ - m)` and `w₀ = tbar - ⟪w, m⟫`. In particular the minimizer is unique. -/
theorem forall_sum_sq_inner_add_sub_le_iff_of_det_ne_zero {d : Type*} [Fintype d]
    [DecidableEq d] (x : κ → EuclideanSpace ℝ d) (t : κ → ℝ) (hdet : (scatterMatrix x).det ≠ 0)
    (w : EuclideanSpace ℝ d) (w₀ : ℝ) :
    (∀ (v : EuclideanSpace ℝ d) (v₀ : ℝ),
        ∑ i, (⟪w, x i⟫ + w₀ - t i) ^ 2 ≤ ∑ i, (⟪v, x i⟫ + v₀ - t i) ^ 2) ↔
      w = (scatterMatrix x)⁻¹.toEuclideanLin (∑ i, t i • (x i - finiteMean ℝ x)) ∧
        w₀ = finiteMean ℝ t - ⟪w, finiteMean ℝ x⟫ := by
  rw [forall_sum_sq_inner_add_sub_le_iff_centeredScatter, and_comm,
    ← toEuclideanCLM_scatterMatrix, toEuclideanCLM_apply, ← toEuclideanCLE_apply _ hdet,
    ← toEuclideanCLE_symm_apply _ hdet, ContinuousLinearEquiv.eq_symm_apply]

end TauCeti
