/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import TauCeti.Analysis.LocallyConvex.WeakIntegral.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalAverage
import TauCeti.Analysis.LocallyConvex.Polynormable
import TauCeti.MeasureTheory.Integral.WeakIntegralConvex

/-!
# Weak integrals of curves and closed convex sets

Let `E` be a locally convex space over `𝕜 = ℝ` or `ℂ` and let `z` be the weak integral from `a` to
`b` of a curve `γ` with values in a closed convex set `C`. If `a ≠ b`, then the mean
`(b - a)⁻¹ • z` lies in `C`. In particular `z` lies in
`(b - a) • closedConvexHull 𝕜 (γ '' [[a, b]])`. Convexity over `𝕜` is for the order
`ComplexOrder`, whose nonnegative elements are the nonnegative reals, so it is convexity over `ℝ`,
and no real structure on `E` is needed to state it.

The curve need not be continuous, but its composites with the continuous linear functionals must be
integrable, as they are for a continuous curve (`ContinuousOn.intervalIntegrable_strongDual_apply`).
The corresponding statement for functions on a probability space is
`Convex.mem_of_forall_strongDual_apply_eq_integral`.

## Main results

* `TauCeti.HasWeakIntervalIntegral.inv_smul_mem`: the mean of `γ` lies in `C`.
* `TauCeti.HasWeakIntervalIntegral.mem_smul_closedConvexHull_image`: the weak integral lies in
  `(b - a) • closedConvexHull 𝕜 (γ '' [[a, b]])`.

## References

* H. Glöckner and K.-H. Neeb, *Infinite-dimensional Lie groups*, arXiv:2602.12362, 2026,
  Exercise 1.1.3(d).
-/

public section

open MeasureTheory Set
open scoped ComplexOrder Interval Pointwise

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [PolynormableSpace 𝕜 E] {γ : ℝ → E} {a b : ℝ} {z : E}

/-- Let `z` be the weak integral from `a` to `b ≠ a` of a curve whose values between `a` and `b` lie
almost everywhere in a closed convex set `C`. Then the mean `(b - a)⁻¹ • z` lies in `C`. -/
theorem HasWeakIntervalIntegral.inv_smul_mem (h : HasWeakIntervalIntegral 𝕜 γ a b z) (hab : a ≠ b)
    (hγ : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ t)) volume a b)
    {C : Set E} (hC : Convex 𝕜 C) (hCc : IsClosed C) (hγC : ∀ᵐ t, t ∈ Ι a b → γ t ∈ C) :
    (((b - a)⁻¹ : ℝ) : 𝕜) • z ∈ C := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  have := PolynormableSpace.continuousSMul 𝕜 E
  let : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have : LocallyConvexSpace ℝ E :=
    locallyConvexSpace_RCLike_iff.mp (PolynormableSpace.toLocallyConvexSpace 𝕜 E)
  refine (convex_RCLike_iff_convex_real.mp hC).mem_of_forall_strongDual_apply_eq_setAverage
    (𝕜 := 𝕜) (μ := volume) (t := Ι a b) (f := γ) hCc ?_ ?_
    ((ae_restrict_iff' measurableSet_uIoc).2 hγC) (fun φ ↦ (hγ φ).def') fun φ ↦ ?_
  · simpa [sub_eq_zero] using hab.symm
  · simp
  · rw [map_smul, h.strongDual_apply_eq φ, interval_average_eq, smul_eq_mul,
      RCLike.real_smul_eq_coe_mul]

/-- The weak integral of `γ` from `a` to `b` lies in `(b - a) • closedConvexHull 𝕜 (γ '' [[a, b]])`.
The space is Hausdorff so that the weak integral is `0` for `a = b`. -/
theorem HasWeakIntervalIntegral.mem_smul_closedConvexHull_image [T0Space E]
    (h : HasWeakIntervalIntegral 𝕜 γ a b z)
    (hγ : ∀ φ : StrongDual 𝕜 E, IntervalIntegrable (fun t ↦ φ (γ t)) volume a b) :
    z ∈ ((b - a : ℝ) : 𝕜) • closedConvexHull 𝕜 (γ '' [[a, b]]) := by
  rcases eq_or_ne a b with rfl | hab
  · rw [h.unique (hasWeakIntervalIntegral_same γ a)]
    exact ⟨γ a, subset_closedConvexHull (mem_image_of_mem γ left_mem_uIcc), by simp⟩
  · rw [mem_smul_set_iff_inv_smul_mem₀ (by simpa [sub_eq_zero] using hab.symm), ← RCLike.ofReal_inv]
    exact h.inv_smul_mem hab hγ convex_closedConvexHull isClosed_closedConvexHull <|
      .of_forall fun t ht ↦ subset_closedConvexHull (mem_image_of_mem γ (uIoc_subset_uIcc ht))

end TauCeti
