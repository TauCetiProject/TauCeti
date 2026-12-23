/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.ComplexMethod.Basic

/-!
# Checks for the complex method of the couple `(ℂ, ℂ)`

The couple `(ℂ, ℂ)` with equal norms, `TauCeti.CompatibleCouple.refl ℂ ℂ`, pins down the norms of
the intersection, the sum and the complex interpolation spaces, and the boundary condition on
admissible functions.

* **Intersection and sum.** The element `1` has norm `1` in the intersection, whose norm is the
  maximum of the two endpoint norms (`TauCeti.CompatibleCouple.norm_refl_inter`), and norm `1` in
  the sum, whose norm is the infimum over decompositions
  (`TauCeti.CompatibleCouple.norm_refl_sumSpaceEmbed`). Adding the two endpoint norms instead
  would give `2`.
* **Interpolation.** For every `0 ≤ θ ≤ 1`, the element `1` has norm `1` in `[ℂ, ℂ]_θ`
  (`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_refl`).
* **Boundary vanishing.** The constant function `1` is holomorphic and bounded on the strip with
  bounded traces (`TauCeti.CompatibleCouple.IsBoundedStripFunction.const`), but it is not
  admissible: its traces do not vanish at infinity
  (`TauCeti.CompatibleCouple.isStripFunction_const_iff`). So the norm of `1` in `[ℂ, ℂ]_θ` is not
  witnessed by the constant function itself; the upper bound uses the damped functions
  `exp (δ (z - θ)²)` with `δ → 0` (`TauCeti.CompatibleCouple.ComplexMethodSpace.norm_ofInter_le`).
-/

public section

open TauCeti CompatibleCouple ComplexMethodSpace
open scoped ZeroAtInfty

/-- The pair `(1, 1)` lies in the intersection of `(ℂ, ℂ)` and has norm `1` there. -/
example : ∃ x : (refl ℂ ℂ).inter, (refl ℂ ℂ).interFst x = 1 ∧ ‖x‖ = 1 :=
  ⟨⟨(1, 1), by simp⟩, by simp [interFst_apply], by simp⟩

/-- The element `1` has norm `1` in the sum of `(ℂ, ℂ)`. -/
example : ‖(refl ℂ ℂ).fstToSum 1‖ = 1 := by
  simp [← norm_refl_sumSpaceEmbed]

/-- Adding the endpoint norms of `1`, rather than taking their maximum or the infimum over
decompositions, would give `2`. -/
example : ‖(1 : ℂ)‖ + ‖(1 : ℂ)‖ = 2 := by
  norm_num

/-- For `0 ≤ θ ≤ 1`, the element `1` has norm `1` in `[ℂ, ℂ]_θ`. -/
example {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) : ∃ u : (refl ℂ ℂ).ComplexMethodSpace θ,
    (refl ℂ ℂ).sumSpaceEmbed (toSum u) = 1 ∧ ‖u‖ = 1 := by
  refine ⟨ofInter θ ⟨(1, 1), by simp⟩, ?_, ?_⟩ <;>
    simp [norm_refl, toSum_ofInter hθ, ← norm_refl_sumSpaceEmbed]

/-- The constant function `1` is a bounded-boundary strip function of `(ℂ, ℂ)`. -/
example : (refl ℂ ℂ).IsBoundedStripFunction (fun _ => (refl ℂ ℂ).fstToSum 1)
    (.const ℝ 1, .const ℝ 1) := by
  simpa [interFst_apply, interSnd_apply] using
    IsBoundedStripFunction.const (C := refl ℂ ℂ) ⟨(1, 1), by simp⟩

/-- The constant function `1` is not an admissible function of `(ℂ, ℂ)`, whatever its traces:
they would have to vanish at infinity. -/
example (g : C₀(ℝ, ℂ) × C₀(ℝ, ℂ)) :
    ¬ (refl ℂ ℂ).IsStripFunction (fun _ => (refl ℂ ℂ).fstToSum 1) g := by
  rw [isStripFunction_const_iff, map_eq_zero_iff _ (refl ℂ ℂ).fstToSum_injective]
  simp
