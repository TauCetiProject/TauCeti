/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Numerics.Interval.Box

import TauCeti.Analysis.Calculus.MeanValue.Coordinates

/-!
# Interval mean value theorems for scalar functions

For real-valued functions on a finite coordinate space, the mean value theorem writes a difference
as a sum of derivative values times coordinate differences. On a box, the derivative values form a
point of the derivative-enclosure box.

Let `ι` be finite and let `f : (ι → ℝ) → ℝ` have the derivative `A x` within a convex set `K` at
every `x ∈ K`. If the values `A x (Pi.single i 1)` at the points `x ∈ K` lie in the intervals `D i`,
then for `x, y ∈ K` there are `a i ∈ D i` with `f x - f y = ∑ aᵢ (xᵢ - yᵢ)`. When `f` is
differentiable at `x` and `A x` is its derivative there, `A x (Pi.single i 1)` is the partial
derivative `∂ᵢf(x)`. Only a derivative within `K` is assumed, so `f` need not be differentiable as
a map on all of `ι → ℝ`: on `K = [0, 1]`, the absolute value has the derivative `1` within `K` at
`0`.

The forms for maps `(ι → ℝ) → κ → ℝ`, with the coefficients in an interval matrix, and the
consequences for nonsingular interval Jacobians are in `TauCeti.Numerics.Interval.MeanValue.Matrix`.

## Main results

* `Convex.exists_forall_mem_and_sub_eq_sum_mul`: the scalar mean value theorem on a convex set.
* `TauCeti.exists_mem_box_sub_eq_sum_mul`: its specialization to a box, with the coefficients in
  the derivative-enclosure box.

## References

* S. M. Rump, *Verification methods: rigorous results using floating-point arithmetic*,
  Acta Numerica 19 (2010), 287–449, (13.1), p. 373.
* math-convex-analysis, commit `9b561c9`, `ConvexAnalysis/IntervalNewton.lean`,
  `ConvexAnalysis.isSlopeEnclosure_matrixIcc_of_hasFDerivWithinAt`, Apache-2.0. Its proof applies
  the mean value theorem to each component of a map with a derivative within a convex set; the
  scalar theorem here is that step for one component, with the coefficients in intervals rather
  than read from the rows of an interval matrix.
-/

public section

/-- **Mean value theorem on a convex set.** Let `f` have the derivative `A x` within a convex set
`K` at every `x ∈ K`, with `A x (Pi.single i 1) ∈ D i` for every `x ∈ K` and every `i`. Then for
`x, y ∈ K`, `f x - f y = ∑ aᵢ (xᵢ - yᵢ)` for some `a` with `a i ∈ D i` for every `i`. -/
theorem Convex.exists_forall_mem_and_sub_eq_sum_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} {K : Set (ι → ℝ)}
    {D : ι → NonemptyInterval ℝ} (hK : Convex ℝ K) (hf : ∀ x ∈ K, HasFDerivWithinAt f (A x) K x)
    (hD : ∀ x ∈ K, ∀ i, A x (Pi.single i 1) ∈ D i) {x y : ι → ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ a : ι → ℝ, (∀ i, a i ∈ D i) ∧ f x - f y = ∑ i, a i * (x i - y i) := by
  have hseg := hK.segment_subset hy hx
  obtain ⟨z, hz, h⟩ := TauCeti.exists_mem_segment_sub_eq_sum_apply_single_mul
    fun z hz ↦ (hf z (hseg hz)).mono hseg
  exact ⟨fun i ↦ A z (Pi.single i 1), hD z (hseg hz), h⟩

namespace TauCeti

/-- **Mean value theorem on a box.** Let `f` have the derivative `A x` within the box `X` at every
point `x` of the box, with `A x (Pi.single i 1) ∈ D i` for every such `x` and every `i`. Then for
`x, y` in the box, `f x - f y = ∑ aᵢ (xᵢ - yᵢ)` for some `a` in the box `D`. -/
theorem exists_mem_box_sub_eq_sum_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {A : (ι → ℝ) → (ι → ℝ) →L[ℝ] ℝ} {X D : ι → NonemptyInterval ℝ}
    (hf : ∀ x ∈ box X, HasFDerivWithinAt f (A x) (box X) x)
    (hD : ∀ x ∈ box X, ∀ i, A x (Pi.single i 1) ∈ D i) {x y : ι → ℝ}
    (hx : x ∈ box X) (hy : y ∈ box X) :
    ∃ a ∈ box D, f x - f y = ∑ i, a i * (x i - y i) := by
  obtain ⟨a, ha, hfa⟩ := (convex_box X).exists_forall_mem_and_sub_eq_sum_mul hf hD hx hy
  exact ⟨a, mem_box.mpr ha, hfa⟩

end TauCeti
