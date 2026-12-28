/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Star

/-!
# The closed upper and lower halves of the thrice-punctured sphere

The real axis cuts the thrice-punctured sphere `ℂ ∖ {0, 1}` into its closed upper half
`{0 ≤ im z}` and its closed lower half `{im z ≤ 0}`. In `ℂ`, each is a closed half-plane with the
two punctures `0` and `1` removed from its boundary line. Both are described at once as the set
`{w | (w ≠ 0 ∧ w ≠ 1) ∧ 0 ≤ ε · im w}` for a real `ε ≠ 0`: `ε = 1` gives the upper half and
`ε = -1` the lower one.

Such a set is star-convex about the point `ε · i`, because a segment from `ε · i` leaves the real
axis at once and so meets neither puncture. Each half is therefore contractible, which is what
the computation of the loop at infinity and the triviality of complex vector bundles along
`ℂ ∖ {0, 1}` use.

## Main declarations

* `TauCeti.ThricePuncturedSphere.starConvex_setOf_mul_im`: the half `0 ≤ ε · im w` of
  `ℂ ∖ {0, 1}` is star-convex about `ε · i`.
* `TauCeti.ThricePuncturedSphere.mul_I_mem_setOf_mul_im`: the centre `ε · i` lies in it.
-/

public section

open Complex

namespace TauCeti.ThricePuncturedSphere

/-- The closed half-plane `0 ≤ ε · im z` of `ℂ`, with the punctures `0` and `1` removed from its
boundary line, is star-convex about `ε · i`. -/
theorem starConvex_setOf_mul_im {ε : ℝ} (hε : ε ≠ 0) :
    StarConvex ℝ (ε * I) {w : ℂ | (w ≠ 0 ∧ w ≠ 1) ∧ 0 ≤ ε * w.im} := by
  rintro w ⟨⟨hw₀, hw₁⟩, hw⟩ a b ha hb hab
  have him : (a • (ε * I) + b • w).im = a * ε + b * w.im := by simp
  -- a point of the segment on the real axis is its endpoint `w`
  have key {c : ℂ} (hc : c.im = 0) (h : a • (ε * I) + b • w = c) : w = c := by
    have hsum : a * ε ^ 2 + b * (ε * w.im) = 0 := by
      have := congrArg (fun z : ℂ ↦ ε * z.im) h
      simp only [him, hc, mul_zero] at this
      linear_combination this
    have ha₀ : a * ε ^ 2 = 0 := by nlinarith [mul_nonneg hb hw, mul_nonneg ha (sq_nonneg ε)]
    have ha₀' : a = 0 := by simpa [hε] using ha₀
    obtain rfl : b = 1 := by linarith
    simpa [ha₀'] using h
  refine ⟨⟨fun h ↦ hw₀ (key (by simp) h), fun h ↦ hw₁ (key (by simp) h)⟩, ?_⟩
  rw [him]
  nlinarith [mul_nonneg hb hw, mul_nonneg ha (sq_nonneg ε)]

/-- The centre `ε · i` of the closed half-plane `0 ≤ ε · im z` of `ℂ ∖ {0, 1}` lies in it. -/
theorem mul_I_mem_setOf_mul_im {ε : ℝ} (hε : ε ≠ 0) :
    (ε * I : ℂ) ∈ {w : ℂ | (w ≠ 0 ∧ w ≠ 1) ∧ 0 ≤ ε * w.im} := by
  refine ⟨⟨by simpa using hε, fun h ↦ hε (by simpa using congrArg im h)⟩, ?_⟩
  simpa using mul_self_nonneg ε

end TauCeti.ThricePuncturedSphere
