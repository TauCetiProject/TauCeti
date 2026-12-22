/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
import TauCeti.Analysis.Convex.Function.Uniform
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Uniform and strong monotonicity of subgradients

Subgradients of a uniformly convex real function support its uniform modulus, even where the
function is not differentiable. Consequently the subgradient relation is uniformly monotone.
For a quadratic modulus, this gives tangent paraboloids and strong monotonicity.
For the inner product pairing and positive modulus, its inverse is Lipschitz. Applied to
conjugate gradients, this gives the smoothness estimate dual to strong convexity.

See R. T. Rockafellar, *Convex Analysis*, §26, and L. C. Evans, *Partial Differential
Equations*, 2nd ed., §3.3.3.
-/

public section

open Set
open scoped InnerProductSpace

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [AddCommMonoid F] [Module ℝ F] {H : E → ℝ} {φ : ℝ → ℝ} {θ : ℝ}

/-- A subgradient of a uniformly convex function supports the same modulus.
No sign or monotonicity condition on the modulus, or differentiability, is required. -/
theorem _root_.UniformConvexOn.add_add_le_of_mem_subdifferential
    (hH : UniformConvexOn univ φ H) (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {x : E} {p : F}
    (hp : p ∈ subdifferential B (fun z ↦ (H z : EReal)) x) (y : E) :
    H x + B (y - x) p + φ ‖y - x‖ ≤ H y := by
  have htilt : UniformConvexOn univ φ (fun z ↦ H z - B z p) := by
    have ht := hH.sub
      ((B.flip p).concaveOn convex_univ).uniformConcaveOn_zero
    have heq : H - ⇑(B.flip p) = (fun z ↦ H z - B z p) := by
      ext z
      simp [LinearMap.flip_apply]
    simpa only [add_zero, heq] using ht
  have hmin := (mem_subdifferential_coe_iff_isMinOn_sub B H).1 hp
  have h := htilt.add_le_of_isMinOn (mem_univ x) hmin (mem_univ y)
  simp only [map_sub, LinearMap.sub_apply] at h ⊢
  rw [norm_sub_rev] at h
  linarith

/-- The subgradient relation of a uniformly convex function is uniformly monotone, with
twice the function's modulus, for an arbitrary bilinear pairing. -/
theorem _root_.UniformConvexOn.le_apply_sub_of_mem_subdifferential
    (hH : UniformConvexOn univ φ H) (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {x y : E} {p q : F}
    (hp : p ∈ subdifferential B (fun z ↦ (H z : EReal)) x)
    (hq : q ∈ subdifferential B (fun z ↦ (H z : EReal)) y) :
    2 * φ ‖x - y‖ ≤ B (x - y) p - B (x - y) q := by
  have hxy := hH.add_add_le_of_mem_subdifferential B hp y
  have hyx := hH.add_add_le_of_mem_subdifferential B hq x
  rw [← neg_sub x y, map_neg, LinearMap.neg_apply, norm_neg] at hxy
  linarith

/-- A subgradient of a strongly convex function supports a paraboloid with the same modulus.
The modulus may be negative, and no differentiability is required. -/
theorem _root_.StrongConvexOn.add_add_le_of_mem_subdifferential
    (hH : StrongConvexOn univ θ H) (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {x : E} {p : F}
    (hp : p ∈ subdifferential B (fun z ↦ (H z : EReal)) x) (y : E) :
    H x + B (y - x) p + θ / 2 * ‖y - x‖ ^ 2 ≤ H y :=
  UniformConvexOn.add_add_le_of_mem_subdifferential hH B hp y

/-- The subgradient relation of a strongly convex function is strongly monotone, for an
arbitrary bilinear pairing. -/
theorem _root_.StrongConvexOn.le_apply_sub_of_mem_subdifferential
    (hH : StrongConvexOn univ θ H) (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) {x y : E} {p q : F}
    (hp : p ∈ subdifferential B (fun z ↦ (H z : EReal)) x)
    (hq : q ∈ subdifferential B (fun z ↦ (H z : EReal)) y) :
    θ * ‖x - y‖ ^ 2 ≤ B (x - y) p - B (x - y) q := by
  convert UniformConvexOn.le_apply_sub_of_mem_subdifferential hH B hp hq using 1
  ring

end TauCeti

open TauCeti in
/-- For positive strong convexity modulus, the inverse subgradient relation for the inner
product is Lipschitz with constant `1 / θ`. -/
theorem StrongConvexOn.norm_sub_le_div_of_mem_subdifferential
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : E → ℝ} {θ : ℝ}
    (hH : StrongConvexOn univ θ H) (hθ : 0 < θ) {x y p q : E}
    (hp : p ∈ subdifferential (innerₗ E) (fun z ↦ (H z : EReal)) x)
    (hq : q ∈ subdifferential (innerₗ E) (fun z ↦ (H z : EReal)) y) :
    ‖x - y‖ ≤ ‖p - q‖ / θ := by
  have h := hH.le_apply_sub_of_mem_subdifferential (innerₗ E) hp hq
  simp only [innerₗ_apply_apply, ← inner_sub_right] at h
  have hb := h.trans (real_inner_le_norm (x - y) (p - q))
  rw [le_div_iff₀ hθ]
  by_cases hxy : x = y
  · simp [hxy, norm_nonneg]
  · have hn : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    apply (mul_le_mul_iff_right₀ hn).1
    nlinarith only [hb]
