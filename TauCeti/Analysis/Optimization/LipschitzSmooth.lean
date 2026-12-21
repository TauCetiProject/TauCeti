/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.Algebra.ContinuousAffineMap
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Smooth functions

A function `f` is `K`-smooth (`TauCeti.LipschitzSmoothWith 𝕜 K f`) when it is differentiable and
its first-order Taylor remainder satisfies
`‖f y - f x - fderiv 𝕜 f x (y - x)‖ ≤ K / 2 * dist x y ^ 2` for all `x` and `y`.
The definition, with its name and field names, is adapted from Christoph Spiegel's
[Mathlib PR #39574](https://github.com/leanprover-community/mathlib4/pull/39574),
copyright (c) 2026 Christoph Spiegel, licensed under Apache 2.0.

For a real function on a real Hilbert space, this gives the quadratic upper and lower bounds in
terms of the gradient, the sufficient decrease of a step along a direction and of a gradient
step, and the bound `‖∇ f x‖ ^ 2 ≤ 2 * K * (f x - m)` for a function bounded below by `m`.

## Main definitions

* `TauCeti.LipschitzSmoothWith`: `K`-smooth functions.

## Main statements

* `TauCeti.LipschitzSmoothWith.mono`, `TauCeti.LipschitzSmoothWith.add`,
  `TauCeti.LipschitzSmoothWith.const_smul`: monotonicity in `K`, sums and scalar multiples.
* `TauCeti.lipschitzSmoothWith_const`, `ContinuousAffineMap.lipschitzSmoothWith`: constant
  functions and continuous affine maps are `0`-smooth.
* `TauCeti.LipschitzSmoothWith.of_lipschitzWith_fderiv`,
  `TauCeti.LipschitzSmoothWith.of_lipschitzWith_gradient`: a differentiable function with a
  `K`-Lipschitz derivative (or gradient) is `K`-smooth.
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
        refine (g.opNorm_comp_le _).trans ?_
        rw [← dist_eq_norm_sub, ← dist_eq_norm_sub]
        exact (mul_le_of_le_one_left dist_nonneg hg).trans (hL.dist_le_mul z x)
    rw [add_sub_cancel, ← dist_eq_norm_sub' x y] at h
    simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, ← map_sub, hgv,
      RCLike.ofReal_real_eq_id, id_eq, abs_norm] using h

end RealNormedSpace

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {f : E → ℝ}

/-- A differentiable real function on a real Hilbert space whose gradient is `K`-Lipschitz is
`K`-smooth. -/
theorem LipschitzSmoothWith.of_lipschitzWith_gradient (hd : Differentiable ℝ f)
    (hL : LipschitzWith K (∇ f)) : LipschitzSmoothWith ℝ K f :=
  of_lipschitzWith_fderiv hd <| by simpa using (toDual ℝ E).lipschitzWith.comp hL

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
  -- Sufficient decrease and the lower bound give a quadratic in `η` that is nonnegative for
  -- every `η`, so its discriminant is nonpositive.
  have hd := discrim_le_zero (a := K / 2 * ‖∇ f x‖ ^ 2) (b := -‖∇ f x‖ ^ 2) (c := f x - m)
    fun η ↦ by linear_combination hm (x - η • ∇ f x) + hf.apply_sub_smul_gradient_le x η
  rw [discrim] at hd
  rcases (sq_nonneg ‖∇ f x‖).eq_or_lt with h0 | hpos
  · rw [← h0]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (hm x))
  · exact le_of_mul_le_mul_left (by linear_combination hd) hpos

end InnerProductSpace

end TauCeti

/-- A continuous affine map is `0`-smooth. -/
theorem ContinuousAffineMap.lipschitzSmoothWith {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] (f : F →ᴬ[𝕜] G) : TauCeti.LipschitzSmoothWith 𝕜 0 f where
  differentiable := f.differentiable
  fderiv_norm_le x y := by
    simp [f.fderiv, ← vsub_eq_sub, f.contLinear_apply_vsub]
