/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Group.Measure

/-!
# Point reflections of `Lᵖ`

Let `μ` be a left- and negation-invariant measure on a commutative additive group `E`, and let
`g ∈ E` be such that the point reflection `x ↦ g - x` maps a set `s` onto itself. It preserves the
restriction of `μ` to `s` (`MeasureTheory.Measure.measurePreserving_sub_left_restrict`), so
precomposition with it is a linear isometric involution of `Lᵖ(s, F)`.

## Main declarations

* `MeasureTheory.Measure.reflectLp`: the point reflection `f ↦ f (g - ·)` of `Lᵖ(s, F)`, as a
  linear isometric equivalence.
* `MeasureTheory.Measure.coeFn_reflectLp`: the reflection is almost everywhere precomposition by
  `x ↦ g - x`.
* `MeasureTheory.Measure.reflectLp_reflectLp`, `MeasureTheory.Measure.reflectLp_symm`: the
  reflection is an involution.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {E F : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] [MeasurableNeg E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddLeftInvariant]
  [μ.IsNegInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : E} {s : Set E}

variable (μ p g) in
/-- The point reflection `f ↦ f (g - ·)` of `Lᵖ(s, F)`, for a left- and negation-invariant measure
and a set `s` that `x ↦ g - x` maps onto itself, as a linear isometric equivalence. It is an
involution (`MeasureTheory.Measure.reflectLp_symm`). -/
def reflectLp (hs : ∀ x, g - x ∈ s ↔ x ∈ s) : Lp F p (μ.restrict s) ≃ₗᵢ[ℝ] Lp F p (μ.restrict s) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (μ.measurePreserving_sub_left_restrict g hs)
    (μ.measurePreserving_sub_left_restrict g hs) (.of_forall fun x ↦ sub_sub_cancel g x)

/-- The point reflection of an `Lᵖ` class is represented by the reflection of its
representative. -/
theorem coeFn_reflectLp (hs : ∀ x, g - x ∈ s ↔ x ∈ s) (f : Lp F p (μ.restrict s)) :
    reflectLp μ p g hs f =ᵐ[μ.restrict s] fun x ↦ f (g - x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- The point reflection of `Lᵖ` is an involution. -/
@[simp]
theorem reflectLp_reflectLp (hs : ∀ x, g - x ∈ s ↔ x ∈ s) (f : Lp F p (μ.restrict s)) :
    reflectLp μ p g hs (reflectLp μ p g hs f) = f := by
  refine Lp.ext ?_
  filter_upwards [coeFn_reflectLp hs (reflectLp μ p g hs f),
    (μ.measurePreserving_sub_left_restrict g hs).quasiMeasurePreserving.ae_eq_comp
      (coeFn_reflectLp hs f)] with x h₁ h₂
  simp only [Function.comp_apply, sub_sub_cancel] at h₂
  rw [h₁, h₂]

/-- The point reflection of `Lᵖ` is its own inverse. -/
@[simp]
theorem reflectLp_symm (hs : ∀ x, g - x ∈ s ↔ x ∈ s) :
    (reflectLp (F := F) μ p g hs).symm = reflectLp μ p g hs :=
  Lp.compMeasurePreservingₗᵢEquiv_symm ℝ _ _ _ _ _ (.of_forall fun x ↦ sub_sub_cancel g x) .rfl

end MeasureTheory.Measure
