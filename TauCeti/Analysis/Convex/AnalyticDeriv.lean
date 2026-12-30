/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Derivatives of real analytic convex functions

If the derivative of a real analytic convex function takes the same value at two distinct
points, it is constant between them. Analytic uniqueness extends that equality to the whole
line, so the function is affine. A lower bound then forces the slope to be zero.

The strict increase criterion gives strict convexity via
`StrictMono.strictConvexOn_univ_of_deriv`.

The motivating length calculation treats a transverse curve under a simple cuff twist.
[Public transverse length calculation][transverse-length]. A separate calculation uses
strict increase of the derivative to prove strict convexity in the original cosine coordinate.
[Public cosine-coordinate calculation][cosine-coordinate].

[transverse-length]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Teichmuller/OriginalAngularTransverseMinimum.lean#L32-L56
[cosine-coordinate]: https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Auxiliary/Analysis/CoshArcoshStrictConvexity.lean#L87-L104
-/

public section

open Filter Set
open scoped Topology

/-- A non-affine real analytic convex function on the real line has a strictly increasing
derivative. -/
theorem ConvexOn.strictMono_deriv_of_analyticOnNhd_of_not_affine {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ univ f) (hf : AnalyticOnNhd ℝ f univ)
    (hna : ¬ ∃ m a : ℝ, f = fun x ↦ m * x + a) : StrictMono (deriv f) := by
  have hd := differentiableOn_univ.mp hf.differentiableOn
  have hmono := monotoneOn_univ.mp (hconv.monotoneOn_deriv fun z _ ↦ hd z)
  intro x y hxy
  refine lt_of_le_of_ne (hmono hxy.le) fun heq ↦ ?_
  obtain ⟨z, hxz, hzy⟩ := exists_between hxy
  have hlocal : deriv f =ᶠ[𝓝 z] (fun _ ↦ deriv f x) :=
    eventually_of_mem (Ioo_mem_nhds hxz hzy) fun _ ht ↦
      hmono.eq_of_ge_of_le heq ht.1.le ht.2.le
  have hderiv := hf.deriv.eq_of_eventuallyEq analyticOnNhd_const hlocal
  obtain ⟨a, haff⟩ := isOpen_univ.exists_eq_add_of_deriv_eq (g := (deriv f x * ·))
    isPreconnected_univ hd.differentiableOn
    ((differentiable_const _).mul differentiable_id).differentiableOn
    (fun t _ ↦ (congrFun hderiv t).trans (deriv_const_mul_id _).symm)
  exact hna ⟨deriv f x, a, (eqOn_univ _ _).mp haff⟩

/-- A nonconstant real analytic convex function on the real line that is bounded below has a
strictly increasing derivative. -/
theorem ConvexOn.strictMono_deriv_of_analyticOnNhd_of_bddBelow {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ univ f) (hf : AnalyticOnNhd ℝ f univ)
    (hb : BddBelow (range f)) (hnc : ¬ f.IsConst) : StrictMono (deriv f) := by
  apply hconv.strictMono_deriv_of_analyticOnNhd_of_not_affine hf
  rintro ⟨m, a, rfl⟩
  have hm : m ≠ 0 := fun hzero ↦ hnc (Function.IsConst.of_forall_eq a (by simp [hzero]))
  have hsurj : Function.Surjective (fun t ↦ m * t + a) :=
    ((AddGroup.addRight_bijective a).comp (mulLeft_bijective₀ m hm)).surjective
  exact not_bddBelow_univ (hsurj.range_eq ▸ hb)
