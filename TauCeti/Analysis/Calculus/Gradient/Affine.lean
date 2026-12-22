/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.MulAction
import TauCeti.Analysis.Calculus.Gradient

/-!
# Gradients under translations and scalings of the variable

For a scalar function `f` on a Hilbert space, composing with a translation of the variable
translates the gradient, and composing with the scaling `y ↦ c • y` scales the gradient by
`conj c` and evaluates it at `c • x`. These are the gradient forms of Mathlib's
`fderiv_comp_add_right`, `fderiv_comp_sub` and `fderiv_comp_smul`, and like them they need no
differentiability hypothesis: both sides vanish where `f` is not differentiable.

Together with the homogeneity `TauCeti.gradient_const_smul` they give the gradient of a rescaled
function `y ↦ c f (a • (y - b))`, the form in which a problem instance is moved to a prescribed
starting point and scale.

## Main statements

* `TauCeti.gradient_comp_add_right`: `∇ (fun y ↦ f (y + a)) x = ∇ f (x + a)`.
* `TauCeti.gradient_comp_sub`: `∇ (fun y ↦ f (y - a)) x = ∇ f (x - a)`.
* `TauCeti.gradient_comp_smul`: `∇ (fun y ↦ f (c • y)) x = conj c • ∇ f (c • x)`.
* `TauCeti.gradient_comp_smul_sub_left`:
  `∇ (fun y ↦ f (a • (b - y))) x = -(conj a • ∇ f (a • (b - x)))`.
* `TauCeti.gradient_mul_comp_smul_sub`:
  `∇ (fun y ↦ c * f (a • (y - b))) x = (conj c * conj a) • ∇ f (a • (x - b))`.
* `LipschitzWith.gradient_sq_mul_comp_inv_smul_sub`: over `ℝ`, the rescaling
  `y ↦ s² φ(s⁻¹ (y - x₀))` keeps the Lipschitz constant of the gradient.
-/

public section

open InnerProductSpace
open scoped ComplexConjugate Gradient NNReal

namespace TauCeti

variable {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [CompleteSpace F]

/-- Translating the variable translates the gradient: `∇ (fun y ↦ f (y + a)) x = ∇ f (x + a)`.
No differentiability hypothesis is needed. -/
theorem gradient_comp_add_right (f : F → 𝕜) (a x : F) :
    ∇ (fun y ↦ f (y + a)) x = ∇ f (x + a) := by
  rw [gradient, gradient, fderiv_comp_add_right]

/-- Translating the variable translates the gradient: `∇ (fun y ↦ f (y - a)) x = ∇ f (x - a)`.
No differentiability hypothesis is needed. -/
theorem gradient_comp_sub (f : F → 𝕜) (a x : F) :
    ∇ (fun y ↦ f (y - a)) x = ∇ f (x - a) := by
  rw [gradient, gradient, fderiv_comp_sub]

/-- Scaling the variable by `c` scales the gradient by `conj c`:
`∇ (fun y ↦ f (c • y)) x = conj c • ∇ f (c • x)`. Over `ℝ` the conjugation is the identity. No
differentiability hypothesis is needed. -/
theorem gradient_comp_smul (c : 𝕜) (f : F → 𝕜) (x : F) :
    ∇ (fun y ↦ f (c • y)) x = conj c • ∇ f (c • x) := by
  apply (toDual 𝕜 F).injective
  rw [toDual_gradient, fderiv_comp_smul, map_smulₛₗ, toDual_gradient, RCLike.conj_conj]

/-- Translating the variable by `-b` and then scaling it by `-a` scales the gradient by `-conj a`:
`∇ (fun y ↦ f (a • (b - y))) x = -(conj a • ∇ f (a • (b - x)))`. Over `ℝ` the conjugation is the
identity. No differentiability hypothesis is needed. -/
theorem gradient_comp_smul_sub_left (a : 𝕜) (f : F → 𝕜) (b x : F) :
    ∇ (fun y ↦ f (a • (b - y))) x = -(conj a • ∇ f (a • (b - x))) := by
  have h (y : F) : a • (b - y) = (-a) • (y - b) := by
    rw [neg_smul, ← smul_neg, neg_sub]
  simp_rw [h]
  rw [gradient_comp_sub (fun z ↦ f ((-a) • z)), gradient_comp_smul, map_neg, neg_smul]

/-- **The gradient of a rescaled function.** The gradient of `y ↦ c f (a • (y - b))` at `x` is
`(conj c * conj a) • ∇ f (a • (x - b))`. Over `ℝ` the conjugations are the identity. No
differentiability hypothesis is needed. -/
theorem gradient_mul_comp_smul_sub (c a : 𝕜) (f : F → 𝕜) (b x : F) :
    ∇ (fun y ↦ c * f (a • (y - b))) x = (conj c * conj a) • ∇ f (a • (x - b)) := by
  have h : (fun y ↦ c * f (a • (y - b))) = c • fun y ↦ f (a • (y - b)) := by
    ext y
    rw [Pi.smul_apply, smul_eq_mul]
  rw [h, gradient_const_smul, gradient_comp_sub (fun z ↦ f (a • z)), gradient_comp_smul,
    smul_smul]

/-- **Rescaling keeps the Lipschitz constant of the gradient.** If `∇ φ` is `L`-Lipschitz, so is
the gradient of `y ↦ s² φ(s⁻¹ (y - x₀))`, for every `s` and `x₀`. -/
theorem _root_.LipschitzWith.gradient_sq_mul_comp_inv_smul_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} {L : ℝ≥0}
    (hφ : LipschitzWith L (∇ φ)) (s : ℝ) (x₀ : E) :
    LipschitzWith L (∇ fun y ↦ s ^ 2 * φ (s⁻¹ • (y - x₀))) := by
  refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
  simp only [gradient_mul_comp_smul_sub, conj_trivial, sq, mul_self_mul_inv]
  rw [dist_smul₀, Real.norm_eq_abs]
  calc |s| * dist (∇ φ (s⁻¹ • (y - x₀))) (∇ φ (s⁻¹ • (y' - x₀))) ≤
        |s| * (L * dist (s⁻¹ • (y - x₀)) (s⁻¹ • (y' - x₀))) := by
        gcongr
        exact hφ.dist_le_mul _ _
    _ = |s * s⁻¹| * (L * dist y y') := by
        rw [dist_smul₀, dist_sub_right, Real.norm_eq_abs, abs_mul]
        ring
    _ ≤ L * dist y y' := by
        rcases eq_or_ne s 0 with rfl | hs
        · simp [mul_nonneg L.coe_nonneg dist_nonneg]
        · rw [mul_inv_cancel₀ hs, abs_one, one_mul]

end TauCeti
