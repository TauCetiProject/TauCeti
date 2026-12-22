/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Lorentzian.Minkowski
public import TauCeti.Geometry.Manifold.Lorentzian.Null.DoubleFoliation
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Optical functions on Minkowski space

On Minkowski space `ℝ × E`, with metric `-dt² + ⟪dx, dx⟫`, the gradient of a function with
differential `(s, y) ↦ a s + ⟪b, y⟫` is `(-a, b)`, and `g⁻¹(du, du) = -a² + ‖b‖²`.

* For a unit vector `e` the function `t - ⟪e, x⟫` is optical on the whole space, and the null
  hyperplanes `{t = ⟪e, x⟫ + c}` have the future-directed null normal `(1, e)`. The hyperplanes
  `{t = c}` and `{⟪e, x⟫ = c}` are not null: `g⁻¹(dt, dt) = -1`, and the differential of `⟪e, x⟫`
  has square `1`.
* The retarded time `t - ‖x‖` is optical on `{x ≠ 0}`. Its levels, translates in time of the future
  light cone `{t = ‖x‖, x ≠ 0}`, have the future-directed null normal `(1, x / ‖x‖)`.
* With the advanced time `t + ‖x‖` it forms a double null foliation of `{x ≠ 0}`, with
  `g⁻¹(du, dw) = -2`. The common levels are the round spheres
  `{(t, x) | t = (a + b) / 2, ‖x‖ = (b - a) / 2}`.

## Main results

* `TauCeti.Manifold.gradient_minkowskiMetric_of_hasFDerivAt`: the gradient on Minkowski space.
* `TauCeti.Manifold.isOpticalFunctionOn_fst_sub_inner` and
  `TauCeti.Manifold.isOpticalFunctionOn_fst_sub_norm`: null planes and light cones.
* `TauCeti.Manifold.isDoubleNullFoliationOn_fst_sub_norm_fst_add_norm`: the double null foliation
  of the complement of the time axis.
-/

public section

noncomputable section

open Set
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric LorentzianMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ∞ω}

/-- **The gradient on Minkowski space.** A function whose differential at `p` is
`(s, y) ↦ a s + ⟪b, y⟫` has gradient `(-a, b)` at `p`. -/
theorem gradient_minkowskiMetric_of_hasFDerivAt {u : ℝ × E → ℝ} {p : ℝ × E} {a : ℝ} {b : E}
    {φ : ℝ × E →L[ℝ] ℝ} (hu : HasFDerivAt u φ p) (hφ : ∀ v : ℝ × E, φ v = a * v.1 + ⟪b, v.2⟫_ℝ) :
    (minkowskiMetric E k).val.gradient u p = ((-a, b) : ℝ × E) := by
  refine ((minkowskiMetric E k).val.eq_gradient_iff.mpr fun w ↦ ?_).symm
  rw [val_apply, mvfderiv_eq_fderiv_apply, hu.fderiv]
  -- Read the tangent vector `w` as an element of `ℝ × E`.
  have key (v : ℝ × E) : minkowskiForm E (-a, b) v = φ v := by simp [hφ]
  exact (minkowskiMetric_apply p _ w).trans (key w)

/-- The pairing of two vectors `(a, b)`, `(a', b')` for the Minkowski metric. -/
private theorem minkowskiMetric_apply_mk (p : ℝ × E) (v w : ℝ × E) :
    (minkowskiMetric E k).val p v w = -(v.1 * w.1) + ⟪v.2, w.2⟫_ℝ := by
  rw [val_apply]
  exact (minkowskiMetric_apply p v w).trans (minkowskiForm_apply v w)

/-! ### Null planes -/

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_fst_sub_inner (e : E) (p : ℝ × E) :
    HasFDerivAt (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ)
      (ContinuousLinearMap.fst ℝ ℝ E - (innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ E)) p :=
  hasFDerivAt_fst.sub ((innerSL ℝ e).hasFDerivAt.comp p hasFDerivAt_snd)

/-- The gradient of `t - ⟪e, x⟫` on Minkowski space is `-(1, e)`. -/
theorem gradient_fst_sub_inner (e : E) (p : ℝ × E) :
    (minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) p =
      ((-1, -e) : ℝ × E) :=
  gradient_minkowskiMetric_of_hasFDerivAt (hasFDerivAt_fst_sub_inner e p) fun v ↦ by
    simp [sub_eq_add_neg]

/-- **Null planes.** For a unit vector `e`, the function `t - ⟪e, x⟫` is optical on Minkowski
space. -/
theorem isOpticalFunctionOn_fst_sub_inner {e : E} (he : ‖e‖ = 1) :
    (minkowskiMetric E k).val.IsOpticalFunctionOn (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) univ where
  isOpen := isOpen_univ
  contMDiffOn := (contDiff_fst.sub (contDiff_const.inner ℝ contDiff_snd)).contMDiff.contMDiffOn
  mvfderiv_ne_zero p _ := by
    rw [ne_eq, ← (minkowskiMetric E k).val.gradient_eq_zero_iff, gradient_fst_sub_inner]
    exact fun h ↦ neg_ne_zero.mpr one_ne_zero (congrArg Prod.fst h)
  eikonal p _ := by
    rw [gradient_fst_sub_inner, minkowskiMetric_apply_mk]
    simp [he]

/-- The null normal `(1, e)` of the planes `{t = ⟪e, x⟫ + c}`, for a unit vector `e`, is
future-directed. -/
theorem isFutureCausal_neg_gradient_fst_sub_inner {e : E} (he : ‖e‖ = 1) (p : ℝ × E) :
    (minkowskiTimeOrientation E k).IsFutureCausal
      (-(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) p) := by
  rw [gradient_fst_sub_inner, isFutureCausal_minkowskiTimeOrientation_iff]
  -- Read the tangent vector `(1, e)` as an element of `ℝ × E`.
  have key : ‖(-(-1, -e) : ℝ × E).2‖ ≤ (-(-1, -e) : ℝ × E).1 ∧ (-(-1, -e) : ℝ × E) ≠ 0 := by
    simp [he]
  exact key

/-- The hyperplanes `{t = c}` are not null: `g⁻¹(dt, dt) = -1`. -/
theorem minkowskiMetric_apply_gradient_fst (p : ℝ × E) :
    (minkowskiMetric E k).val p ((minkowskiMetric E k).val.gradient Prod.fst p)
      ((minkowskiMetric E k).val.gradient Prod.fst p) = -1 := by
  rw [gradient_minkowskiMetric_of_hasFDerivAt (a := 1) (b := 0) hasFDerivAt_fst (by simp),
    minkowskiMetric_apply_mk]
  simp

/-- For a unit vector `e` the hyperplanes `{⟪e, x⟫ = c}` are not null: the differential of
`⟪e, x⟫` has square `1`. -/
theorem minkowskiMetric_apply_gradient_inner {e : E} (he : ‖e‖ = 1) (p : ℝ × E) :
    (minkowskiMetric E k).val p
      ((minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ ⟪e, q.2⟫_ℝ) p)
      ((minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ ⟪e, q.2⟫_ℝ) p) = 1 := by
  have h : HasFDerivAt (fun q : ℝ × E ↦ ⟪e, q.2⟫_ℝ)
      ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ ℝ E)) p :=
    (innerSL ℝ e).hasFDerivAt.comp p hasFDerivAt_snd
  rw [gradient_minkowskiMetric_of_hasFDerivAt (a := 0) (b := e) h (by simp),
    minkowskiMetric_apply_mk]
  simp [he]

/-! ### Light cones -/

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_norm_snd {p : ℝ × E} (hp : p.2 ≠ 0) :
    HasFDerivAt (fun q : ℝ × E ↦ ‖q.2‖)
      ((innerSL ℝ (‖p.2‖⁻¹ • p.2)).comp (ContinuousLinearMap.snd ℝ ℝ E)) p := by
  have h : HasFDerivAt (fun x : E ↦ ‖x‖) (innerSL ℝ (‖p.2‖⁻¹ • p.2)) p.2 := by
    have h2 := (hasStrictFDerivAt_norm_sq p.2).hasFDerivAt.sqrt (by simpa using hp)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h2
    refine h2.congr_fderiv ?_
    ext v
    simp only [smul_apply, coe_innerSL_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat]
    field_simp
  exact h.comp p hasFDerivAt_snd

/-- The gradient of the retarded time `t - ‖x‖` on Minkowski space is `-(1, x / ‖x‖)`. -/
theorem gradient_fst_sub_norm {p : ℝ × E} (hp : p.2 ≠ 0) :
    (minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ‖q.2‖) p =
      ((-1, -(‖p.2‖⁻¹ • p.2)) : ℝ × E) :=
  gradient_minkowskiMetric_of_hasFDerivAt (hasFDerivAt_fst.sub (hasFDerivAt_norm_snd hp))
    fun v ↦ by simp [sub_eq_add_neg, real_inner_smul_left]

/-- The gradient of the advanced time `t + ‖x‖` on Minkowski space is `(-1, x / ‖x‖)`. -/
theorem gradient_fst_add_norm {p : ℝ × E} (hp : p.2 ≠ 0) :
    (minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 + ‖q.2‖) p =
      ((-1, ‖p.2‖⁻¹ • p.2) : ℝ × E) :=
  gradient_minkowskiMetric_of_hasFDerivAt (hasFDerivAt_fst.add (hasFDerivAt_norm_snd hp))
    fun v ↦ by simp [real_inner_smul_left]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem isOpen_setOf_snd_ne_zero : IsOpen {p : ℝ × E | p.2 ≠ 0} :=
  isOpen_ne_fun continuous_snd continuous_const

/-- **Light cones.** The retarded time `t - ‖x‖` is optical on the complement of the time axis of
Minkowski space. -/
theorem isOpticalFunctionOn_fst_sub_norm :
    (minkowskiMetric E k).val.IsOpticalFunctionOn (fun q : ℝ × E ↦ q.1 - ‖q.2‖)
      {p | p.2 ≠ 0} where
  isOpen := isOpen_setOf_snd_ne_zero
  contMDiffOn := ContDiffOn.contMDiffOn fun _ hp ↦
    (contDiffAt_fst.sub (contDiffAt_snd.norm ℝ hp)).contDiffWithinAt
  mvfderiv_ne_zero p hp := by
    rw [ne_eq, ← (minkowskiMetric E k).val.gradient_eq_zero_iff, gradient_fst_sub_norm hp]
    exact fun h ↦ neg_ne_zero.mpr one_ne_zero (congrArg Prod.fst h)
  eikonal p hp := by
    rw [gradient_fst_sub_norm hp, minkowskiMetric_apply_mk]
    simp only [mul_neg, neg_mul, one_mul, neg_neg, inner_neg_left, inner_neg_right]
    have hn : ‖‖p.2‖⁻¹ • p.2‖ = 1 := norm_smul_inv_norm hp
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num

/-- The advanced time `t + ‖x‖` is optical on the complement of the time axis of Minkowski
space. -/
theorem isOpticalFunctionOn_fst_add_norm :
    (minkowskiMetric E k).val.IsOpticalFunctionOn (fun q : ℝ × E ↦ q.1 + ‖q.2‖)
      {p | p.2 ≠ 0} where
  isOpen := isOpen_setOf_snd_ne_zero
  contMDiffOn := ContDiffOn.contMDiffOn fun _ hp ↦
    (contDiffAt_fst.add (contDiffAt_snd.norm ℝ hp)).contDiffWithinAt
  mvfderiv_ne_zero p hp := by
    rw [ne_eq, ← (minkowskiMetric E k).val.gradient_eq_zero_iff, gradient_fst_add_norm hp]
    exact fun h ↦ neg_ne_zero.mpr one_ne_zero (congrArg Prod.fst h)
  eikonal p hp := by
    rw [gradient_fst_add_norm hp, minkowskiMetric_apply_mk]
    simp only [mul_neg, neg_mul, one_mul, neg_neg]
    have hn : ‖‖p.2‖⁻¹ • p.2‖ = 1 := norm_smul_inv_norm hp
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num

/-- The null normal `(1, x / ‖x‖)` of the light cones `{t = ‖x‖ + c, x ≠ 0}` is
future-directed. -/
theorem isFutureCausal_neg_gradient_fst_sub_norm {p : ℝ × E} (hp : p.2 ≠ 0) :
    (minkowskiTimeOrientation E k).IsFutureCausal
      (-(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ‖q.2‖) p) := by
  rw [gradient_fst_sub_norm hp, isFutureCausal_minkowskiTimeOrientation_iff]
  -- Read the tangent vector `(1, e)` as an element of `ℝ × E`.
  have key (e : E) (he : ‖e‖ = 1) :
      ‖(-(-1, -e) : ℝ × E).2‖ ≤ (-(-1, -e) : ℝ × E).1 ∧ (-(-1, -e) : ℝ × E) ≠ 0 := by
    simp [he]
  exact key _ (norm_smul_inv_norm hp)

/-- For the retarded time `u = t - ‖x‖` and the advanced time `w = t + ‖x‖`,
`g⁻¹(du, dw) = -2`. -/
theorem minkowskiMetric_apply_gradient_fst_sub_norm_fst_add_norm {p : ℝ × E} (hp : p.2 ≠ 0) :
    (minkowskiMetric E k).val p
      ((minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ‖q.2‖) p)
      ((minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 + ‖q.2‖) p) = -2 := by
  rw [gradient_fst_sub_norm hp, gradient_fst_add_norm hp, minkowskiMetric_apply_mk]
  simp only [mul_neg, neg_mul, one_mul, neg_neg, inner_neg_left]
  have hn : ‖‖p.2‖⁻¹ • p.2‖ = 1 := norm_smul_inv_norm hp
  rw [real_inner_self_eq_norm_sq, hn]
  norm_num

/-- **The double null foliation of Minkowski space** by the retarded and the advanced time, on the
complement of the time axis. -/
theorem isDoubleNullFoliationOn_fst_sub_norm_fst_add_norm :
    (minkowskiMetric E k).val.IsDoubleNullFoliationOn (fun q : ℝ × E ↦ q.1 - ‖q.2‖)
      (fun q ↦ q.1 + ‖q.2‖) {p | p.2 ≠ 0} :=
  ⟨isOpticalFunctionOn_fst_sub_norm, isOpticalFunctionOn_fst_add_norm, fun p hp ↦ by
    rw [minkowskiMetric_apply_gradient_fst_sub_norm_fst_add_norm hp]
    norm_num⟩

/-- The common levels of the retarded and the advanced time are round spheres in slices of
constant time: `t - ‖x‖ = a` and `t + ‖x‖ = b` say that `t = (a + b) / 2` and
`‖x‖ = (b - a) / 2`. -/
example (p : ℝ × E) (a b : ℝ) :
    p.1 - ‖p.2‖ = a ∧ p.1 + ‖p.2‖ = b ↔ p.1 = (a + b) / 2 ∧ ‖p.2‖ = (b - a) / 2 := by
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

end TauCeti.Manifold
