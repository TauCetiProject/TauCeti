/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Euclidean.EulerQuadrilateral
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.InnerProductSpace.RelativeNormBound
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# Smooth functions

A function `f` is `K`-smooth (`TauCeti.LipschitzSmoothWith 𝕜 K f`) when it is differentiable and
its first-order Taylor remainder satisfies
`‖f y - f x - fderiv 𝕜 f x (y - x)‖ ≤ K / 2 * dist x y ^ 2` for all `x` and `y`.
The definition, with its name and field names, is adapted from Christoph Spiegel's
[Mathlib PR #39574](https://github.com/leanprover-community/mathlib4/pull/39574),
copyright (c) 2026 Christoph Spiegel, licensed under Apache 2.0.

On a real inner product space, a differentiable function is `K`-smooth exactly when its derivative
is `K`-Lipschitz. No convexity is needed, and the constant is the same in both directions.

For a real function on a real Hilbert space, smoothness gives the quadratic upper and lower bounds
in terms of the gradient, the sufficient decrease of a step along a direction and of a gradient
step, and the bound `‖∇ f x‖ ^ 2 ≤ 2 * K * (f x - m)` for a function bounded below by `m`.

## Main definitions

* `TauCeti.LipschitzSmoothWith`: `K`-smooth functions.

## Main statements

* `TauCeti.LipschitzSmoothWith.mono`, `TauCeti.LipschitzSmoothWith.add`,
  `TauCeti.LipschitzSmoothWith.const_smul`: monotonicity in `K`, sums and scalar multiples.
* `TauCeti.lipschitzSmoothWith_const`, `ContinuousAffineMap.lipschitzSmoothWith`: constant
  functions and continuous affine maps are `0`-smooth.
* `ContinuousLinearMap.lipschitzSmoothWith_inner_self_div_two`: the quadratic form
  `x ↦ ⟪A x, x⟫ / 2` is `‖A‖₊`-smooth.
* `TauCeti.lipschitzSmoothWith_mul_norm_sq_add`: the quadratic `a / 2 * ‖x‖ ^ 2 + c` is
  `‖a‖₊`-smooth.
* `TauCeti.LipschitzSmoothWith.of_lipschitzWith_fderiv`,
  `TauCeti.LipschitzSmoothWith.of_lipschitzWith_gradient`: a differentiable function with a
  `K`-Lipschitz derivative (or gradient) is `K`-smooth.
* `TauCeti.LipschitzSmoothWith.of_hasFDerivAt_innerSL`: the same for a function whose derivative is
  the inner product with a `K`-Lipschitz vector field, on a real inner product space.
* `TauCeti.LipschitzSmoothWith.norm_fderiv_sq_le`: `‖fderiv ℝ f x‖ ^ 2 ≤ 2 * K * (f x - m)` for a
  `K`-smooth function bounded below by `m`, on a real normed space.
* `TauCeti.LipschitzSmoothWith.lipschitzWith_fderiv`: conversely, on a real inner product space
  the derivative of a `K`-smooth function is `K`-Lipschitz.
* `TauCeti.LipschitzSmoothWith.lipschitzWith_gradient`: the gradient of a real `K`-smooth function
  on a real Hilbert space is `K`-Lipschitz.
* `TauCeti.lipschitzSmoothWith_iff_lipschitzWith_fderiv` (on a real inner product space),
  `TauCeti.lipschitzSmoothWith_iff_lipschitzWith_gradient` (on a real Hilbert space): the
  resulting characterizations of `K`-smooth functions.
* `TauCeti.LipschitzSmoothWith.le_add_inner_gradient_add`,
  `TauCeti.LipschitzSmoothWith.add_inner_gradient_sub_le`: the two quadratic bounds
  `f x + ⟪∇ f x, y - x⟫ - K / 2 * ‖y - x‖ ^ 2 ≤ f y ≤ f x + ⟪∇ f x, y - x⟫ + K / 2 * ‖y - x‖ ^ 2`.
* `TauCeti.LipschitzSmoothWith.apply_sub_smul_le`: the upper bound along a direction `d`,
  `f (x - η • d) ≤ f x - η * ⟪∇ f x, d⟫ + K * η ^ 2 / 2 * ‖d‖ ^ 2` for every real `η`.
* `TauCeti.LipschitzSmoothWith.apply_sub_smul_le_of_mul_norm_sq_le`: sufficient decrease along a
  direction `d` with `p * ‖d‖ ^ 2 ≤ ⟪∇ f x, d⟫`, for `0 ≤ η` with `η * K ≤ p`.
* `TauCeti.LipschitzSmoothWith.apply_sub_smul_gradient_le`: sufficient decrease,
  `f (x - η • ∇ f x) ≤ f x - η * (1 - K * η / 2) * ‖∇ f x‖ ^ 2` for every real `η`.
* `TauCeti.LipschitzSmoothWith.norm_gradient_sq_le`: if `m ≤ f y` for all `y`, then
  `‖∇ f x‖ ^ 2 ≤ 2 * K * (f x - m)`.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Lemma 1.2.3 and
  (1.2.19).
-/

public section

open InnerProductSpace
open scoped NNReal InnerProductSpace Gradient

namespace TauCeti

/-- `f` is `K`-smooth: it is differentiable, and its first-order Taylor remainder at `x` is at
most `K / 2 * dist x y ^ 2` at every `y`. The name and the field names follow Mathlib PR #39574. -/
structure LipschitzSmoothWith (𝕜 : Type*) [NontriviallyNormedField 𝕜] {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    (K : ℝ≥0) (f : F → G) : Prop where
  /-- A `K`-smooth function is differentiable. -/
  differentiable : Differentiable 𝕜 f
  /-- The first-order Taylor remainder is at most `K / 2 * dist x y ^ 2`. -/
  fderiv_norm_le : ∀ x y, ‖f y - f x - fderiv 𝕜 f x (y - x)‖ ≤ K / 2 * dist x y ^ 2

section NormedSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F G : Type*}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- A `K`-smooth function is `K'`-smooth for every `K' ≥ K`. -/
theorem LipschitzSmoothWith.mono {K K' : ℝ≥0} {f : F → G} (hf : LipschitzSmoothWith 𝕜 K f)
    (hK : K ≤ K') : LipschitzSmoothWith 𝕜 K' f where
  differentiable := hf.differentiable
  fderiv_norm_le x y := (hf.fderiv_norm_le x y).trans <| by
    have hK' : (K : ℝ) ≤ K' := hK
    gcongr

/-- A constant function is `0`-smooth. -/
theorem lipschitzSmoothWith_const (c : G) : LipschitzSmoothWith 𝕜 0 (fun _ : F ↦ c) where
  differentiable := differentiable_const c
  fderiv_norm_le x y := by simp

/-- The sum of a `K₁`-smooth and a `K₂`-smooth function is `(K₁ + K₂)`-smooth. -/
theorem LipschitzSmoothWith.add {K₁ K₂ : ℝ≥0} {f₁ f₂ : F → G} (h₁ : LipschitzSmoothWith 𝕜 K₁ f₁)
    (h₂ : LipschitzSmoothWith 𝕜 K₂ f₂) : LipschitzSmoothWith 𝕜 (K₁ + K₂) (f₁ + f₂) where
  differentiable := h₁.differentiable.add h₂.differentiable
  fderiv_norm_le x y := by
    rw [fderiv_add (h₁.differentiable x) (h₂.differentiable x)]
    calc ‖(f₁ + f₂) y - (f₁ + f₂) x - (fderiv 𝕜 f₁ x + fderiv 𝕜 f₂ x) (y - x)‖
        = ‖(f₁ y - f₁ x - fderiv 𝕜 f₁ x (y - x)) + (f₂ y - f₂ x - fderiv 𝕜 f₂ x (y - x))‖ := by
          congr 1
          simp only [Pi.add_apply, add_apply]
          abel
      _ ≤ K₁ / 2 * dist x y ^ 2 + K₂ / 2 * dist x y ^ 2 :=
          (norm_add_le _ _).trans (add_le_add (h₁.fderiv_norm_le x y) (h₂.fderiv_norm_le x y))
      _ = (K₁ + K₂ : ℝ≥0) / 2 * dist x y ^ 2 := by push_cast; ring

/-- A scalar multiple `c • f` of a `K`-smooth function is `(‖c‖₊ * K)`-smooth. -/
theorem LipschitzSmoothWith.const_smul {K : ℝ≥0} {f : F → G} (hf : LipschitzSmoothWith 𝕜 K f)
    (c : 𝕜) : LipschitzSmoothWith 𝕜 (‖c‖₊ * K) (c • f) where
  differentiable := hf.differentiable.const_smul c
  fderiv_norm_le x y := by
    rw [fderiv_const_smul (hf.differentiable x) c]
    calc ‖(c • f) y - (c • f) x - (c • fderiv 𝕜 f x) (y - x)‖
        = ‖c‖ * ‖f y - f x - fderiv 𝕜 f x (y - x)‖ := by
          rw [← norm_smul]
          congr 1
          simp only [Pi.smul_apply, smul_sub, smul_apply]
      _ ≤ ‖c‖ * (K / 2 * dist x y ^ 2) := by gcongr; exact hf.fderiv_norm_le x y
      _ = (‖c‖₊ * K : ℝ≥0) / 2 * dist x y ^ 2 := by push_cast; ring

end NormedSpace

section RealNormedSpace

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- A differentiable function whose derivative is `K`-Lipschitz is `K`-smooth. -/
theorem LipschitzSmoothWith.of_lipschitzWith_fderiv {K : ℝ≥0} {f : E → G}
    (hd : Differentiable ℝ f) (hL : LipschitzWith K (fderiv ℝ f)) : LipschitzSmoothWith ℝ K f where
  differentiable := hd
  fderiv_norm_le x y := by
    -- Apply the real-valued bound to `g ∘ f` for a norming functional `g` of the remainder.
    obtain ⟨g, hg, hgv⟩ := exists_dual_vector'' ℝ (f y - f x - fderiv ℝ f x (y - x))
    have h := abs_sub_sub_apply_le_of_norm_sub_le (f := g ∘ f) (x := x) (h := y - x) (L := K)
      (D := fun z ↦ g.comp (fderiv ℝ f z))
      (fun z _ ↦ (g.hasFDerivAt.comp z (hd z).hasFDerivAt).hasFDerivWithinAt) fun z _ ↦ by
        rw [← ContinuousLinearMap.comp_sub]
        simpa only [one_mul, dist_eq_norm_sub] using
          (hL.lipschitzOnWith (s := Set.univ)).norm_clm_comp_sub_le hg (Set.mem_univ z)
            (Set.mem_univ x)
    rw [add_sub_cancel, ← dist_eq_norm_sub' x y] at h
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ← map_sub, hgv,
      RCLike.ofReal_real_eq_id, id_eq, abs_norm] using h

/-- **The derivative bound at a lower bound.** If a real `K`-smooth function on a real normed space
is bounded below by `m`, then `‖fderiv ℝ f x‖ ^ 2 ≤ 2 * K * (f x - m)`. In particular for `K = 0`
the derivative vanishes. -/
theorem LipschitzSmoothWith.norm_fderiv_sq_le {K : ℝ≥0} {f : E → ℝ} {m : ℝ}
    (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (x : E) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ 2 * K * (f x - m) := by
  have h0 : 0 ≤ 2 * K * (f x - m) := mul_nonneg (by positivity) (sub_nonneg.2 (hm x))
  refine (Real.le_sqrt (norm_nonneg _) h0).1 <|
    (fderiv ℝ f x).opNorm_le_bound (Real.sqrt_nonneg _) fun v ↦ ?_
  rw [Real.norm_eq_abs, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul h0]
  refine Real.abs_le_sqrt ?_
  -- Along `v` the quadratic upper bound is a quadratic in `η` that stays nonnegative, so its
  -- discriminant is nonpositive.
  have hd := discrim_le_zero (a := K / 2 * ‖v‖ ^ 2) (b := fderiv ℝ f x v) (c := f x - m) fun η ↦ by
    have h := (le_abs_self _).trans (hf.fderiv_norm_le x (x + η • v))
    simp only [add_sub_cancel_left, map_smul, smul_eq_mul, dist_self_add_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs] at h
    linear_combination hm (x + η • v) + h
  rw [discrim] at hd
  linear_combination hd

end RealNormedSpace

section RealInnerProductSpace

variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G] {K : ℝ≥0} {f : E → G}

/-- A real function whose derivative at every `x` is the inner product with `g x`, for a
`K`-Lipschitz map `g`, is `K`-smooth. The space need not be complete. -/
theorem LipschitzSmoothWith.of_hasFDerivAt_innerSL {f : E → ℝ} {g : E → E}
    (hf : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hg : LipschitzWith K g) :
    LipschitzSmoothWith ℝ K f := by
  refine .of_lipschitzWith_fderiv (fun x ↦ (hf x).differentiableAt) ?_
  rw [funext fun x ↦ (hf x).fderiv]
  exact ((InnerProductSpace.toDualMap ℝ E).isometry.lipschitzWith_iff K).2 hg

open EuclideanGeometry in
/-- For a `K`-smooth function on a real inner product space, the derivatives at `x` and `y`
satisfy `‖(fderiv ℝ f x - fderiv ℝ f y) w‖ ≤ K / 2 * (‖w‖ ^ 2 + ‖x - y‖ ^ 2)`. -/
private theorem LipschitzSmoothWith.norm_fderiv_sub_apply_le (hf : LipschitzSmoothWith ℝ K f)
    (x y w : E) :
    ‖(fderiv ℝ f x - fderiv ℝ f y) w‖ ≤ K / 2 * (‖w‖ ^ 2 + ‖x - y‖ ^ 2) := by
  -- Compare the Taylor expansions at `x` and `y` at the two points `z, z' = m ± w / 2`, with `m`
  -- the midpoint of `x` and `y`. The parallelogram law for the quadrilateral `x z y z'` evaluates
  -- the sum of the four bounds.
  set z := (2⁻¹ : ℝ) • (x + y + w)
  set z' := (2⁻¹ : ℝ) • (x + y - w)
  have hzz : w = z - z' := by simp only [z, z']; module
  have hz : dist x z ^ 2 + dist z y ^ 2 + dist y z' ^ 2 + dist z' x ^ 2 =
      dist x y ^ 2 + dist z z' ^ 2 :=
    (dist_sq_add_dist_sq_add_dist_sq_add_dist_sq_eq_dist_sq_add_dist_sq_iff_midpoint_eq
      x z y z').2 (by simp only [midpoint_eq_smul_add, invOf_eq_inv, z, z']; module)
  rw [dist_comm z y, dist_comm z' x, dist_eq_norm z z', ← hzz, dist_eq_norm x y] at hz
  have hw : (fderiv ℝ f x - fderiv ℝ f y) w =
      ((f z' - f x - fderiv ℝ f x (z' - x)) - (f z' - f y - fderiv ℝ f y (z' - y))) -
        ((f z - f x - fderiv ℝ f x (z - x)) - (f z - f y - fderiv ℝ f y (z - y))) := by
    rw [hzz, sub_apply]
    simp only [map_sub]
    abel
  rw [hw]
  refine (norm_sub_le_of_le
    (norm_sub_le_of_le (hf.fderiv_norm_le x z') (hf.fderiv_norm_le y z'))
    (norm_sub_le_of_le (hf.fderiv_norm_le x z) (hf.fderiv_norm_le y z))).trans_eq ?_
  linear_combination K / 2 * hz

/-- **The derivative of a `K`-smooth function is `K`-Lipschitz.** This holds on every real inner
product space, for functions valued in any real normed space, with no convexity hypothesis. -/
theorem LipschitzSmoothWith.lipschitzWith_fderiv (hf : LipschitzSmoothWith ℝ K f) :
    LipschitzWith K (fderiv ℝ f) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y ↦ ?_
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have hd : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv ↦ ?_
  -- Rescale the unit direction `v` to the length of `x - y`.
  have h := hf.norm_fderiv_sub_apply_le x y (‖x - y‖ • v)
  simp only [map_smul, norm_smul_of_nonneg (norm_nonneg _), hv, mul_one] at h
  refine le_of_mul_le_mul_left ?_ hd
  linear_combination h

/-- A function on a real inner product space is `K`-smooth if and only if it is differentiable
with `K`-Lipschitz derivative. -/
theorem lipschitzSmoothWith_iff_lipschitzWith_fderiv :
    LipschitzSmoothWith ℝ K f ↔ Differentiable ℝ f ∧ LipschitzWith K (fderiv ℝ f) :=
  ⟨fun hf ↦ ⟨hf.differentiable, hf.lipschitzWith_fderiv⟩,
    fun hf ↦ .of_lipschitzWith_fderiv hf.1 hf.2⟩

end RealInnerProductSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {f : E → ℝ}

/-- A differentiable real function on a real Hilbert space whose gradient is `K`-Lipschitz is
`K`-smooth. -/
theorem LipschitzSmoothWith.of_lipschitzWith_gradient (hd : Differentiable ℝ f)
    (hL : LipschitzWith K (∇ f)) : LipschitzSmoothWith ℝ K f :=
  of_lipschitzWith_fderiv hd <| by simpa using (toDual ℝ E).lipschitzWith.comp hL

/-- The gradient of a `K`-smooth function on a real Hilbert space is `K`-Lipschitz. No convexity
is assumed. -/
theorem LipschitzSmoothWith.lipschitzWith_gradient (hf : LipschitzSmoothWith ℝ K f) :
    LipschitzWith K (∇ f) := by
  rw [← (toDual ℝ E).isometry.lipschitzWith_iff, toDual_comp_gradient]
  exact hf.lipschitzWith_fderiv

/-- A real function on a real Hilbert space is `K`-smooth if and only if it is differentiable
with `K`-Lipschitz gradient. -/
theorem lipschitzSmoothWith_iff_lipschitzWith_gradient :
    LipschitzSmoothWith ℝ K f ↔ Differentiable ℝ f ∧ LipschitzWith K (∇ f) :=
  ⟨fun hf ↦ ⟨hf.differentiable, hf.lipschitzWith_gradient⟩,
    fun hf ↦ .of_lipschitzWith_gradient hf.1 hf.2⟩

/-- The Taylor remainder bound of a `K`-smooth function in gradient form:
`|f y - f x - ⟪∇ f x, y - x⟫| ≤ K / 2 * ‖y - x‖ ^ 2`. -/
theorem LipschitzSmoothWith.abs_sub_sub_inner_gradient_le (hf : LipschitzSmoothWith ℝ K f)
    (x y : E) : |f y - f x - ⟪∇ f x, y - x⟫_ℝ| ≤ K / 2 * ‖y - x‖ ^ 2 := by
  have h := hf.fderiv_norm_le x y
  rwa [← toDual_gradient, toDual_apply_apply, Real.norm_eq_abs, dist_eq_norm_sub'] at h

/-- **The quadratic upper bound.** A `K`-smooth function lies below its tangent paraboloids:
`f y ≤ f x + ⟪∇ f x, y - x⟫ + K / 2 * ‖y - x‖ ^ 2`. -/
theorem LipschitzSmoothWith.le_add_inner_gradient_add (hf : LipschitzSmoothWith ℝ K f)
    (x y : E) : f y ≤ f x + ⟪∇ f x, y - x⟫_ℝ + K / 2 * ‖y - x‖ ^ 2 := by
  linarith [(abs_le.1 (hf.abs_sub_sub_inner_gradient_le x y)).2]

/-- **The quadratic lower bound.** A `K`-smooth function lies above the paraboloids
`y ↦ f x + ⟪∇ f x, y - x⟫ - K / 2 * ‖y - x‖ ^ 2`. -/
theorem LipschitzSmoothWith.add_inner_gradient_sub_le (hf : LipschitzSmoothWith ℝ K f)
    (x y : E) : f x + ⟪∇ f x, y - x⟫_ℝ - K / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  linarith [(abs_le.1 (hf.abs_sub_sub_inner_gradient_le x y)).1]

/-- **The quadratic upper bound along a direction.** For a `K`-smooth function, every direction
`d` and every real step `η`,
`f (x - η • d) ≤ f x - η * ⟪∇ f x, d⟫ + K * η ^ 2 / 2 * ‖d‖ ^ 2`. -/
theorem LipschitzSmoothWith.apply_sub_smul_le (hf : LipschitzSmoothWith ℝ K f) (x d : E)
    (η : ℝ) : f (x - η • d) ≤ f x - η * ⟪∇ f x, d⟫_ℝ + K * η ^ 2 / 2 * ‖d‖ ^ 2 := by
  have h := hf.le_add_inner_gradient_add x (x - η • d)
  simp only [sub_sub_cancel_left, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs] at h
  linear_combination h

/-- **Sufficient decrease along a direction.** Let `f` be `K`-smooth, `0 ≤ η` with `η * K ≤ p`,
and let `d` be a direction with `p * ‖d‖ ^ 2 ≤ ⟪∇ f x, d⟫`. Then the step `x - η • d` satisfies
`f (x - η • d) ≤ f x - η / 2 * ⟪∇ f x, d⟫`. -/
theorem LipschitzSmoothWith.apply_sub_smul_le_of_mul_norm_sq_le (hf : LipschitzSmoothWith ℝ K f)
    {p η : ℝ} (hη : 0 ≤ η) (hηK : η * K ≤ p) {x d : E} (hd : p * ‖d‖ ^ 2 ≤ ⟪∇ f x, d⟫_ℝ) :
    f (x - η • d) ≤ f x - η / 2 * ⟪∇ f x, d⟫_ℝ := by
  have h := hf.apply_sub_smul_le x d η
  have h₁ : η * K * ‖d‖ ^ 2 ≤ p * ‖d‖ ^ 2 := mul_le_mul_of_nonneg_right hηK (sq_nonneg _)
  have h₂ : 0 ≤ η / 2 * (⟪∇ f x, d⟫_ℝ - η * K * ‖d‖ ^ 2) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-- **Sufficient decrease.** For a `K`-smooth function and every real step `η`, the gradient
step satisfies `f (x - η • ∇ f x) ≤ f x - η * (1 - K * η / 2) * ‖∇ f x‖ ^ 2`. -/
theorem LipschitzSmoothWith.apply_sub_smul_gradient_le (hf : LipschitzSmoothWith ℝ K f) (x : E)
    (η : ℝ) : f (x - η • ∇ f x) ≤ f x - η * (1 - K * η / 2) * ‖∇ f x‖ ^ 2 := by
  have h := hf.apply_sub_smul_le x (∇ f x) η
  rw [real_inner_self_eq_norm_sq] at h
  linear_combination h

/-- **The gradient bound at a lower bound.** If a `K`-smooth function is bounded below by `m`,
then `‖∇ f x‖ ^ 2 ≤ 2 * K * (f x - m)`. In particular for `K = 0` the gradient vanishes. -/
theorem LipschitzSmoothWith.norm_gradient_sq_le {m : ℝ} (hf : LipschitzSmoothWith ℝ K f)
    (hm : ∀ y, m ≤ f y) (x : E) : ‖∇ f x‖ ^ 2 ≤ 2 * K * (f x - m) := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact hf.norm_fderiv_sq_le hm x

open Real in
/-- For a `K`-smooth function bounded below by `m`, the gap `f y - m` at the expansion point
`y` controls the linear term in the Taylor bound for `|f y - f x|`. -/
theorem LipschitzSmoothWith.abs_sub_le_sqrt_mul {m : ℝ}
    (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ z, m ≤ f z) (x y : E) :
    |f y - f x| ≤ √(2 * K) * √(f y - m) * ‖y - x‖ + K / 2 * ‖y - x‖ ^ 2 := by
  have hg : ‖∇ f y‖ ≤ √(2 * K) * √(f y - m) := by
    rw [← sqrt_mul (by positivity)]
    exact le_sqrt_of_sq_le (hf.norm_gradient_sq_le hm y)
  rw [abs_sub_comm, norm_sub_rev]
  calc
    _ ≤ |⟪∇ f y, x - y⟫_ℝ| + |f x - f y - ⟪∇ f y, x - y⟫_ℝ| :=
      by simpa using abs_add_le ⟪∇ f y, x - y⟫_ℝ (f x - f y - ⟪∇ f y, x - y⟫_ℝ)
    _ ≤ _ := add_le_add ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hg (norm_nonneg _))) (hf.abs_sub_sub_inner_gradient_le y x)

end InnerProductSpace

end TauCeti

/-- A continuous affine map is `0`-smooth. -/
theorem ContinuousAffineMap.lipschitzSmoothWith {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (f : F →ᴬ[𝕜] G) : TauCeti.LipschitzSmoothWith 𝕜 0 f where
  differentiable := f.differentiable
  fderiv_norm_le x y := by
    simp [f.fderiv, ← vsub_eq_sub, f.contLinear_apply_vsub]

/-- The quadratic form `x ↦ ⟪A x, x⟫ / 2` of a continuous linear map `A`, symmetric or not, is
`‖A‖₊`-smooth. For symmetric `A` on a real Hilbert space its gradient at `x` is `A x`
(`LinearMap.IsSymmetric.hasGradientAt_inner_apply_self_div_two`). -/
theorem ContinuousLinearMap.lipschitzSmoothWith_inner_self_div_two {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : E →L[ℝ] E) :
    TauCeti.LipschitzSmoothWith ℝ ‖A‖₊ fun x ↦ ⟪A x, x⟫_ℝ / 2 := by
  have hd (x : E) := (A.hasFDerivAt.inner ℝ (hasFDerivAt_id x)).mul_const (2⁻¹ : ℝ)
  simp only [id_eq, ← div_eq_mul_inv] at hd
  refine ⟨fun x ↦ (hd x).differentiableAt, fun x y ↦ ?_⟩
  -- The remainder is the form itself at `y - x`.
  have hr : ⟪A y, y⟫_ℝ / 2 - ⟪A x, x⟫_ℝ / 2 - fderiv ℝ (fun x ↦ ⟪A x, x⟫_ℝ / 2) x (y - x) =
      ⟪A (y - x), y - x⟫_ℝ / 2 := by
    rw [(hd x).fderiv]
    simp only [smul_apply, comp_apply, prod_apply, map_sub, id_apply, fderivInnerCLM_apply,
      inner_sub_right, inner_sub_left, smul_eq_mul]
    ring
  have h := TauCeti.norm_inner_le_mul_norm_sq_of_norm_le (𝕜 := ℝ) (A.le_opNorm (y - x))
  rw [hr, norm_div, Real.norm_ofNat, dist_eq_norm_sub', coe_nnNorm]
  linear_combination h / 2

namespace TauCeti

/-- The quadratic `a / 2 * ‖x‖ ^ 2 + c` is `‖a‖₊`-smooth on every real inner product space. -/
theorem lipschitzSmoothWith_mul_norm_sq_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a c : ℝ) :
    LipschitzSmoothWith ℝ ‖a‖₊ fun x : E ↦ a / 2 * ‖x‖ ^ 2 + c := by
  have hA : ‖a • ContinuousLinearMap.id ℝ E‖₊ ≤ ‖a‖₊ :=
    (nnNorm_smul_le a _).trans <| mul_le_of_le_one_right (by positivity) <|
      ContinuousLinearMap.nnNorm_id_le
  have h := (((a • ContinuousLinearMap.id ℝ E).lipschitzSmoothWith_inner_self_div_two).mono
    hA).add (lipschitzSmoothWith_const (𝕜 := ℝ) (F := E) c)
  rw [add_zero] at h
  convert h using 1
  funext x
  simp only [Pi.add_apply, smul_apply, ContinuousLinearMap.id_apply,
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

end TauCeti
