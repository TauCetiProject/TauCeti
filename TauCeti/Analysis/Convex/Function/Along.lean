/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Strong.InnerProductSpace
public import TauCeti.Analysis.Convex.Along

import TauCeti.Analysis.Convex.Function.Uniform

/-!
# Convexity along segments and rays

Strict convexity gives strict increase along rays from a minimizer.
The real-to-extended-real embedding preserves strong convexity along affine segments.
-/

public section

open Set

/-- Along any nonconstant ray from a minimizer, a strictly convex function is strictly
increasing for as long as the ray stays in its domain. -/
theorem StrictConvexOn.strictMonoOn_add_smul_of_isMinOn {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {s : Set E} {f : E → 𝕜} {x v : E}
    (hf : StrictConvexOn 𝕜 s f) (hx : x ∈ s) (hmin : IsMinOn f s x) (hv : v ≠ 0) :
    StrictMonoOn (fun t : 𝕜 ↦ f (x + t • v)) {t | 0 ≤ t ∧ x + t • v ∈ s} := by
  intro a ha b hb hab
  have hb' : 0 < b := ha.1.trans_lt hab
  have hne : x ≠ x + b • v := by simp [hb'.ne', hv]
  rcases ha.1.eq_or_lt with rfl | ha'
  · simp only [zero_smul, add_zero]
    exact lt_of_not_ge fun h ↦ hne (hf.eq_of_isMinOn hmin
      (fun _ hy ↦ h.trans (hmin hy)) hx hb.2)
  have hseg : x + a • v ∈ openSegment 𝕜 x (x + b • v) := by
    have ht : a / b ∈ Ioo (0 : 𝕜) 1 := ⟨div_pos ha' hb', (div_lt_one hb').2 hab⟩
    simpa only [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul,
      div_mul_cancel₀ _ hb'.ne', add_comm] using
      lineMap_mem_openSegment 𝕜 x (x + b • v) ht
  simpa only [max_eq_right (hmin hb.2)] using hf.lt_on_openSegment hx hb.2 hne hseg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {f : E → ℝ} {μ : ℝ} {x y : E}

/-- The real-to-extended-real embedding of a strongly convex function is convex along
the affine segment between any two points in its domain, with the same modulus. -/
theorem StrongConvexOn.convexAlong_lineMap (hf : StrongConvexOn s μ f) (hx : x ∈ s) (hy : y ∈ s) :
    TauCeti.ConvexAlong μ (fun z ↦ (f z : EReal)) (AffineMap.lineMap x y) := by
  rw [TauCeti.convexAlong_def]
  intro t ht
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  have hbound : f (AffineMap.lineMap x y t) ≤
      (1 - t) * f x + t * f y - μ / 2 * t * (1 - t) * dist x y ^ 2 := by
    rw [dist_eq_norm]
    convert UniformConvexOn.map_lineMap_le hf hx hy ht using 1
    ring
  exact_mod_cast hbound
