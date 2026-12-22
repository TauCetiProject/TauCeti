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
* `TauCeti.Manifold.isOpticalFunctionOn_fst_sub`: `t - f(x)` is optical where the spatial gradient
  of `f` has norm one.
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

/-! ### Functions with a unit spatial gradient -/

section FstSub

variable {f : E → ℝ}

omit [FiniteDimensional ℝ E] in
private theorem hasFDerivAt_fst_sub {p : ℝ × E} {b : E} (hf : HasFDerivAt f (innerSL ℝ b) p.2) :
    HasFDerivAt (fun q : ℝ × E ↦ q.1 - f q.2)
      (ContinuousLinearMap.fst ℝ ℝ E - (innerSL ℝ b).comp (ContinuousLinearMap.snd ℝ ℝ E)) p :=
  hasFDerivAt_fst.sub (hf.comp p hasFDerivAt_snd)

/-- If `f` has gradient `b` at `x`, the gradient of `t - f(x)` on Minkowski space is `-(1, b)`. -/
theorem gradient_fst_sub {p : ℝ × E} {b : E} (hf : HasFDerivAt f (innerSL ℝ b) p.2) :
    (minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - f q.2) p = ((-1, -b) : ℝ × E) :=
  gradient_minkowskiMetric_of_hasFDerivAt (hasFDerivAt_fst_sub hf) fun v ↦ by
    simp [sub_eq_add_neg]

/-- **Optical functions `t - f(x)`.** If `f` is `C¹` on an open set `V` of `E`, with a gradient
`b x` of norm one at every `x ∈ V`, then `t - f(x)` is optical on `ℝ × V`. -/
theorem isOpticalFunctionOn_fst_sub {V : Set E} {b : E → E} (hV : IsOpen V)
    (hf : ContDiffOn ℝ 1 f V) (hfb : ∀ x ∈ V, HasFDerivAt f (innerSL ℝ (b x)) x)
    (hb : ∀ x ∈ V, ‖b x‖ = 1) :
    (minkowskiMetric E k).val.IsOpticalFunctionOn (fun q : ℝ × E ↦ q.1 - f q.2)
      {p | p.2 ∈ V} where
  isOpen := hV.preimage continuous_snd
  contMDiffOn :=
    (contDiff_fst.contDiffOn.sub (hf.comp contDiff_snd.contDiffOn fun _ hp ↦ hp)).contMDiffOn
  mvfderiv_ne_zero p hp := by
    rw [ne_eq, ← (minkowskiMetric E k).val.gradient_eq_zero_iff, gradient_fst_sub (hfb p.2 hp)]
    exact fun h ↦ neg_ne_zero.mpr one_ne_zero (congrArg Prod.fst h)
  eikonal p hp := by
    rw [gradient_fst_sub (hfb p.2 hp), minkowskiMetric_apply_mk, inner_neg_neg,
      real_inner_self_eq_norm_sq, hb p.2 hp]
    norm_num

/-- If `f` has a gradient `b` of norm one at `x`, the null normal `(1, b)` of the levels of
`t - f(x)` is future-directed. -/
theorem isFutureCausal_neg_gradient_fst_sub {p : ℝ × E} {b : E}
    (hf : HasFDerivAt f (innerSL ℝ b) p.2) (hb : ‖b‖ = 1) :
    (minkowskiTimeOrientation E k).IsFutureCausal
      (-(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - f q.2) p) := by
  rw [gradient_fst_sub hf, isFutureCausal_minkowskiTimeOrientation_iff]
  -- Read the tangent vector `(1, b)` as an element of `ℝ × E`.
  have key : ‖(-(-1, -b) : ℝ × E).2‖ ≤ (-(-1, -b) : ℝ × E).1 ∧ (-(-1, -b) : ℝ × E) ≠ 0 := by
    simp [hb]
  exact key

end FstSub

/-! ### Null planes -/

/-- The gradient of `t - ⟪e, x⟫` on Minkowski space is `-(1, e)`. -/
theorem gradient_fst_sub_inner (e : E) (p : ℝ × E) :
    (minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) p =
      ((-1, -e) : ℝ × E) :=
  gradient_fst_sub (f := fun x ↦ ⟪e, x⟫_ℝ) (innerSL ℝ e).hasFDerivAt

/-- **Null planes.** For a unit vector `e`, the function `t - ⟪e, x⟫` is optical on Minkowski
space. -/
theorem isOpticalFunctionOn_fst_sub_inner {e : E} (he : ‖e‖ = 1) :
    (minkowskiMetric E k).val.IsOpticalFunctionOn (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) univ :=
  -- The set `{p | p.2 ∈ univ}` is `univ` by definition.
  isOpticalFunctionOn_fst_sub (f := fun x ↦ ⟪e, x⟫_ℝ) (b := fun _ ↦ e) isOpen_univ
    (contDiff_const.inner ℝ contDiff_id).contDiffOn (fun _ _ ↦ (innerSL ℝ e).hasFDerivAt)
    fun _ _ ↦ he

/-- The null normal `(1, e)` of the planes `{t = ⟪e, x⟫ + c}`, for a unit vector `e`, is
future-directed. -/
theorem isFutureCausal_neg_gradient_fst_sub_inner {e : E} (he : ‖e‖ = 1) (p : ℝ × E) :
    (minkowskiTimeOrientation E k).IsFutureCausal
      (-(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ⟪e, q.2⟫_ℝ) p) :=
  isFutureCausal_neg_gradient_fst_sub (f := fun x ↦ ⟪e, x⟫_ℝ) (innerSL ℝ e).hasFDerivAt he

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
/-- Away from `0` the norm has gradient `x / ‖x‖`. -/
private theorem hasFDerivAt_norm {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ ‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x := by
  have h2 := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by simpa using hx)
  simp only [Real.sqrt_sq (norm_nonneg _)] at h2
  refine h2.congr_fderiv ?_
  ext v
  simp only [smul_apply, coe_innerSL_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp

omit [FiniteDimensional ℝ E] in
/-- Away from `0` the negative of the norm has gradient `-x / ‖x‖`. -/
private theorem hasFDerivAt_neg_norm {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ -‖y‖) (innerSL ℝ (-(‖x‖⁻¹ • x))) x := by
  rw [map_neg]
  exact (hasFDerivAt_norm hx).neg

omit [FiniteDimensional ℝ E] in
private theorem norm_inv_norm_smul {x : E} (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 :=
  norm_smul_inv_norm hx

/-- The gradient of the retarded time `t - ‖x‖` on Minkowski space is `-(1, x / ‖x‖)`. -/
theorem gradient_fst_sub_norm {p : ℝ × E} (hp : p.2 ≠ 0) :
    (minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ‖q.2‖) p =
      ((-1, -(‖p.2‖⁻¹ • p.2)) : ℝ × E) :=
  gradient_fst_sub (f := fun x ↦ ‖x‖) (hasFDerivAt_norm hp)

/-- The gradient of the advanced time `t + ‖x‖` on Minkowski space is `(-1, x / ‖x‖)`. -/
theorem gradient_fst_add_norm {p : ℝ × E} (hp : p.2 ≠ 0) :
    (minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 + ‖q.2‖) p =
      ((-1, ‖p.2‖⁻¹ • p.2) : ℝ × E) := by
  simpa only [sub_neg_eq_add, neg_neg] using
    gradient_fst_sub (k := k) (f := fun x ↦ -‖x‖) (hasFDerivAt_neg_norm hp)

/-- **Light cones.** The retarded time `t - ‖x‖` is optical on the complement of the time axis of
Minkowski space. -/
theorem isOpticalFunctionOn_fst_sub_norm :
    (minkowskiMetric E k).val.IsOpticalFunctionOn (fun q : ℝ × E ↦ q.1 - ‖q.2‖)
      {p | p.2 ≠ 0} :=
  isOpticalFunctionOn_fst_sub (f := fun x ↦ ‖x‖) (V := {x | x ≠ 0}) isOpen_ne
    (fun _ hx ↦ (contDiffAt_norm ℝ hx).contDiffWithinAt) (fun _ hx ↦ hasFDerivAt_norm hx)
    fun _ hx ↦ norm_inv_norm_smul hx

/-- The advanced time `t + ‖x‖` is optical on the complement of the time axis of Minkowski
space. -/
theorem isOpticalFunctionOn_fst_add_norm :
    (minkowskiMetric E k).val.IsOpticalFunctionOn (fun q : ℝ × E ↦ q.1 + ‖q.2‖)
      {p | p.2 ≠ 0} := by
  simpa only [sub_neg_eq_add, mem_ofPred_eq] using
    isOpticalFunctionOn_fst_sub (k := k) (f := fun x ↦ -‖x‖) (V := {x | x ≠ 0}) isOpen_ne
      (fun _ hx ↦ (contDiffAt_norm ℝ hx).neg.contDiffWithinAt) (fun _ hx ↦ hasFDerivAt_neg_norm hx)
      fun _ hx ↦ (norm_neg _).trans (norm_inv_norm_smul hx)

/-- The null normal `(1, x / ‖x‖)` of the light cones `{t = ‖x‖ + c, x ≠ 0}` is
future-directed. -/
theorem isFutureCausal_neg_gradient_fst_sub_norm {p : ℝ × E} (hp : p.2 ≠ 0) :
    (minkowskiTimeOrientation E k).IsFutureCausal
      (-(minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ‖q.2‖) p) :=
  isFutureCausal_neg_gradient_fst_sub (f := fun x ↦ ‖x‖) (hasFDerivAt_norm hp)
    (norm_inv_norm_smul hp)

/-- For the retarded time `u = t - ‖x‖` and the advanced time `w = t + ‖x‖`,
`g⁻¹(du, dw) = -2`. -/
theorem minkowskiMetric_apply_gradient_fst_sub_norm_fst_add_norm {p : ℝ × E} (hp : p.2 ≠ 0) :
    (minkowskiMetric E k).val p
      ((minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 - ‖q.2‖) p)
      ((minkowskiMetric E k).val.gradient (fun q : ℝ × E ↦ q.1 + ‖q.2‖) p) = -2 := by
  rw [gradient_fst_sub_norm hp, gradient_fst_add_norm hp, minkowskiMetric_apply_mk, inner_neg_left,
    real_inner_self_eq_norm_sq, norm_inv_norm_smul hp]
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
