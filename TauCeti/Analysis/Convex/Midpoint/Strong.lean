/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Normed.Affine.AddTorsor
import TauCeti.Analysis.Convex.Midpoint.Basic

/-!
# Strong convexity from midpoints

A function `f` on a convex set `s` of a real normed space is `m`-strongly convex when it satisfies
the inequality of strong convexity at midpoints,
`f (midpoint x y) ≤ (f x + f y) / 2 - m / 8 * ‖x - y‖ ^ 2` for all `x, y ∈ s`, and is upper
semicontinuous on `s`. For `m = 0` this is Jensen's theorem on midpoint convex functions. The
criterion suits functions of a norm that does not come from an inner product, for which `f` minus
a multiple of the squared norm need not be convex.

## Main results

* `Convex.strongConvexOn_of_midpoint`: the criterion.

## Provenance

Adapted from LMLExplore (https://github.com/LeanMachineLearning/LMLExplore), commit
`cfea14054091173f5a8178327b47a4b3918f5b0e`, Apache 2.0, Copyright (c) 2026 LMLExplore contributors:
file `LMLExplore/Analysis/Convex/Strong.lean`, declaration `Convex.strongConvexOn_of_midpoint`.
-/

public section

open Set

/-- **Strong convexity from midpoints.** On a convex set `s`, an upper semicontinuous function `f`
with `f (midpoint x y) ≤ (f x + f y) / 2 - m / 8 * ‖x - y‖ ^ 2` for all `x, y ∈ s` is `m`-strongly
convex. -/
theorem Convex.strongConvexOn_of_midpoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {f : E → ℝ} {m : ℝ} (hs : Convex ℝ s) (hf : UpperSemicontinuousOn f s)
    (h : ∀ x ∈ s, ∀ y ∈ s, f (midpoint ℝ x y) ≤ (f x + f y) / 2 - m / 8 * ‖x - y‖ ^ 2) :
    StrongConvexOn s m f := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  -- On the segment from `x` to `y`, subtracting `m / 2 * ‖x - y‖ ^ 2 * t ^ 2` leaves a midpoint
  -- convex function of the parameter `t`.
  have hmaps : MapsTo (AffineMap.lineMap x y) (Icc (0 : ℝ) 1) s := fun _ ht ↦
    hs.lineMap_mem hx hy ht
  have key := TauCeti.le_chord_of_midpoint
    (g := fun t ↦ f (AffineMap.lineMap x y t) + -(m / 2 * ‖x - y‖ ^ 2 * t ^ 2))
    ((hf.comp AffineMap.lineMap_continuous.continuousOn hmaps).add
      (Continuous.continuousOn (by fun_prop)).upperSemicontinuousOn)
    (fun t ht u hu ↦ ?_) (t := b) ⟨hb, by linarith⟩
  · rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_module,
      ← eq_sub_of_add_eq hab] at key
    obtain rfl : a = 1 - b := by linarith
    simp only [smul_eq_mul]
    linarith
  · have hmid := h _ (hmaps ht) _ (hmaps hu)
    rw [← AffineMap.map_midpoint, ← dist_eq_norm, _root_.dist_lineMap_lineMap, mul_pow,
      Real.dist_eq, sq_abs, dist_eq_norm, TauCeti.midpoint_eq_add_div_two] at hmid
    rw [TauCeti.midpoint_eq_add_div_two]
    linarith
