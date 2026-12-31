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
import Mathlib.Analysis.Convex.Deriv

/-!
# Derivatives of real analytic convex functions

If the derivative of a real analytic convex function takes the same value at two distinct
points, the secant bounds force the function to be affine between them. Analytic uniqueness
extends the affine formula to the whole convex set. On the real line, a lower bound forces
an affine function to have zero slope.

The strict increase criterion gives strict convexity via `StrictMonoOn.strictConvexOn_of_deriv`
or, on the real line, `StrictMono.strictConvexOn_univ_of_deriv`.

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

/-- A real function that is convex on `S`, analytic near each point of `S`, and non-affine on `S`
has a strictly increasing derivative on `S`. -/
theorem ConvexOn.strictMonoOn_deriv_of_analyticOnNhd_of_not_affine {S : Set ℝ} {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ S f) (hf : AnalyticOnNhd ℝ f S)
    (hna : ¬ ∃ m a : ℝ, EqOn f (fun x ↦ m * x + a) S) : StrictMonoOn (deriv f) S := by
  have hd : ∀ t ∈ S, DifferentiableAt ℝ f t := fun t ht ↦ (hf t ht).differentiableAt
  have hmono := hconv.monotoneOn_deriv hd
  intro x hx y hy hxy
  refine lt_of_le_of_ne (hmono hx hy hxy.le) fun heq ↦ ?_
  have hsub : Ioo x y ⊆ S := Ioo_subset_Icc_self.trans (hconv.1.ordConnected.out hx hy)
  obtain ⟨z, hxz, hzy⟩ := exists_between hxy
  refine hna ⟨deriv f x, f x - deriv f x * x, hf.eqOn_of_preconnected_of_eventuallyEq
    ((analyticOnNhd_const.mul analyticOnNhd_id).add analyticOnNhd_const) hconv.1.isPreconnected
    (hsub ⟨hxz, hzy⟩) ?_⟩
  refine eventually_of_mem (Ioo_mem_nhds hxz hzy) fun t ht ↦ ?_
  have htS := hsub ht
  have hslope : slope f x t = deriv f x := by
    refine le_antisymm ?_ (hconv.deriv_le_slope hx htS ht.1 (hd x hx))
    calc
      slope f x t ≤ deriv f t := hconv.slope_le_deriv hx htS ht.1 (hd t htS)
      _ ≤ deriv f y := hmono htS hy ht.2.le
      _ = deriv f x := heq.symm
  calc
    f t = (t - x) • slope f x t +ᵥ f x := (sub_smul_slope_vadd f x t).symm
    _ = deriv f x * t + (f x - deriv f x * x) := by
      rw [hslope, smul_eq_mul, vadd_eq_add]
      ring

/-- A nonconstant real analytic convex function on the real line that is bounded below has a
strictly increasing derivative. -/
theorem ConvexOn.strictMono_deriv_of_analyticOnNhd_of_bddBelow {f : ℝ → ℝ}
    (hconv : ConvexOn ℝ univ f) (hf : AnalyticOnNhd ℝ f univ)
    (hb : BddBelow (range f)) (hnc : ¬ f.IsConst) : StrictMono (deriv f) := by
  refine strictMonoOn_univ.mp (hconv.strictMonoOn_deriv_of_analyticOnNhd_of_not_affine hf ?_)
  rintro ⟨m, a, haff⟩
  obtain rfl := (eqOn_univ _ _).mp haff
  have hm : m ≠ 0 := fun hzero ↦ hnc (Function.IsConst.of_forall_eq a (by simp [hzero]))
  have hsurj : Function.Surjective (fun t ↦ m * t + a) :=
    ((AddGroup.addRight_bijective a).comp (mulLeft_bijective₀ m hm)).surjective
  exact not_bddBelow_univ (hsurj.range_eq ▸ hb)
