/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.SkewSymmetric.Basic
import TauCeti.Analysis.InnerProductSpace.TwoDim

/-!
# Complex structures of a Euclidean plane

Let `f` be a skew-symmetric map of a two-dimensional real inner product space with
`f (f y) = -y`, that is an orthogonal complex structure of the plane. For a nonzero vector `x`, the
pair `(x, f x)` is an orthogonal frame, and the two-form `⟪f a, b⟫` is the determinant of the
components of `a` and `b` in it:

`‖x‖² ⟪f a, b⟫ = ⟪x, a⟫ ⟪f x, b⟫ - ⟪x, b⟫ ⟪f x, a⟫`

(`TauCeti.norm_sq_mul_inner_apply_of_skew_of_sq_neg_id`), which also holds for `x = 0`. For the
quarter turn of an oriented plane, where `⟪f a, b⟫` is the area form, this is Mathlib's
`Orientation.inner_mul_areaForm_sub`; here no orientation is chosen, which suits a field of
complex structures on the fibres of a vector bundle. On the
fibres of a Hermitian line, with `f = J` and `x = α` a section, this rewrites the wedge product of
the differential `ds = 2 ⟪α, ∇α⟫` of `s = |α|²` with the phase form `τ = ⟪J α, ∇α⟫ / s` as
`(ds ∧ τ)(v, w) = 2 ⟪J ∇_v α, ∇_w α⟫`
(`CovariantDerivative.IsHermitianLine.cutoffCurrent_apply_pair`).

## Main results

* `TauCeti.norm_sq_mul_inner_apply_of_skew_of_sq_neg_id`: the two-form `⟪f a, b⟫` in the frame
  `(x, f x)`.
-/

public section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A complex structure of a Euclidean plane in the frame of a vector.** Let `f` be a
skew-symmetric map of a two-dimensional real inner product space with `f (f y) = -y`. For every
vector `x`, `‖x‖² ⟪f a, b⟫ = ⟪x, a⟫ ⟪f x, b⟫ - ⟪x, b⟫ ⟪f x, a⟫`: the two-form `⟪f a, b⟫` is read
off from the components of `a` and `b` in the orthogonal frame `(x, f x)`. -/
theorem norm_sq_mul_inner_apply_of_skew_of_sq_neg_id (hE : Module.finrank ℝ E = 2) {f : E → E}
    (hf : ∀ x y, inner ℝ (f x) y = -inner ℝ x (f y)) (hsq : ∀ x, f (f x) = -x) (x a b : E) :
    ‖x‖ ^ 2 * inner ℝ (f a) b =
      inner ℝ x a * inner ℝ (f x) b - inner ℝ x b * inner ℝ (f x) a := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  -- For a unit vector `u`, `(u, f u)` is an orthonormal basis of the plane; `⟪f a, b⟫ = -⟪a, f b⟫`
  -- and `a` expands in it.
  have key : ∀ u : E, ‖u‖ = 1 →
      inner ℝ (f a) b = inner ℝ u a * inner ℝ (f u) b - inner ℝ u b * inner ℝ (f u) a := by
    intro u hu
    have ha := Orthonormal.eq_inner_smul_add_inner_smul
      (orthonormal_self_apply_of_skew_of_sq_neg_id hf hsq hu) hE a
    rw [hf]
    conv_lhs => rw [ha]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_apply_apply_of_skew_of_sq_neg_id hf hsq, real_inner_comm b u]
    linear_combination -inner ℝ u a * hf u b
  -- A skew-symmetric map is homogeneous, so `f` sends `x / ‖x‖` to `f x / ‖x‖`.
  have hsmul : ∀ (c : ℝ) y, f (c • y) = c • f y := fun c y ↦ ext_inner_right ℝ fun z ↦ by
    rw [hf, inner_smul_left, inner_smul_left, hf, RCLike.conj_to_real, mul_neg]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [key (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]), hsmul]
  simp only [real_inner_smul_left]
  field_simp

end TauCeti
