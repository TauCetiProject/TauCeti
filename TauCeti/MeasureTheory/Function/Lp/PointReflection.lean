/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Basic
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Group.Measure

/-!
# Point reflections of `Lᵖ`

Let `μ` be a left- and negation-invariant measure on a commutative additive group `E`, and let
`g ∈ E` be such that the point reflection `x ↦ g - x` maps a set `t` onto a set `s`, that is,
`g - x ∈ s ↔ x ∈ t`. It carries the restriction of `μ` to `t` to its restriction to `s`
(`MeasureTheory.Measure.measurePreserving_sub_left_restrict`), so precomposition with it is a
linear isometric equivalence `Lᵖ(s, F) ≃ Lᵖ(t, F)`. Since the reflection is an involution, it also
maps `s` onto `t` (`TauCeti.sub_mem_iff_symm`), and the equivalence for that pair is the inverse.

For `s = t` this is a linear isometric involution of `Lᵖ(s, F)`. For two different sets, such as
the half-lines `s = (a, ∞)` and `t = (-∞, g - a)` of the real line, it compares functions on a set
with functions on its reflection.

## Main declarations

* `MeasureTheory.Measure.reflectLp`: the point reflection `f ↦ f (g - ·)` from `Lᵖ(s, F)` to
  `Lᵖ(t, F)`, as a linear isometric equivalence.
* `MeasureTheory.Measure.coeFn_reflectLp`: the reflection is almost everywhere precomposition by
  `x ↦ g - x`.
* `MeasureTheory.Measure.reflectLp_reflectLp`, `MeasureTheory.Measure.reflectLp_symm`: the
  reflection from `Lᵖ(t, F)` back to `Lᵖ(s, F)` is its inverse.
* `MeasureTheory.Measure.negLp`: the reflection `f ↦ f (-·)` of `Lᵖ(E, F)` for a
  negation-invariant measure on the whole space, an involution
  (`MeasureTheory.Measure.negLp_negLp`).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {E F : Type*} [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd E] [MeasurableNeg E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddLeftInvariant]
  [μ.IsNegInvariant] {p : ℝ≥0∞} [Fact (1 ≤ p)] {g : E} {s t : Set E}

variable (μ p g) in
/-- The point reflection `f ↦ f (g - ·)` from `Lᵖ(s, F)` to `Lᵖ(t, F)`, for a left- and
negation-invariant measure and sets with `g - x ∈ s ↔ x ∈ t`, as a linear isometric equivalence.
Its inverse is the point reflection from `Lᵖ(t, F)` to `Lᵖ(s, F)`
(`MeasureTheory.Measure.reflectLp_symm`). -/
def reflectLp (hs : ∀ x, g - x ∈ s ↔ x ∈ t) : Lp F p (μ.restrict s) ≃ₗᵢ[ℝ] Lp F p (μ.restrict t) :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (μ.measurePreserving_sub_left_restrict g hs)
    (μ.measurePreserving_sub_left_restrict g (TauCeti.sub_mem_iff_symm hs))
    (.of_forall fun x ↦ sub_sub_cancel g x)

/-- The point reflection of an `Lᵖ` class is represented by the reflection of its
representative. -/
theorem coeFn_reflectLp (hs : ∀ x, g - x ∈ s ↔ x ∈ t) (f : Lp F p (μ.restrict s)) :
    reflectLp μ p g hs f =ᵐ[μ.restrict t] fun x ↦ f (g - x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- The inverse of the point reflection from `Lᵖ(s, F)` to `Lᵖ(t, F)` is the point reflection from
`Lᵖ(t, F)` to `Lᵖ(s, F)`. -/
@[simp]
theorem reflectLp_symm (hs : ∀ x, g - x ∈ s ↔ x ∈ t) :
    (reflectLp (F := F) μ p g hs).symm = reflectLp μ p g (TauCeti.sub_mem_iff_symm hs) :=
  Lp.compMeasurePreservingₗᵢEquiv_symm ℝ _ _ _ _ _ (.of_forall fun x ↦ sub_sub_cancel g x) .rfl

/-- Reflecting an `Lᵖ` class from `s` to `t` and back gives the class back. -/
@[simp]
theorem reflectLp_reflectLp (hs : ∀ x, g - x ∈ s ↔ x ∈ t) (f : Lp F p (μ.restrict s)) :
    reflectLp μ p g (TauCeti.sub_mem_iff_symm hs) (reflectLp μ p g hs f) = f := by
  simpa only [reflectLp_symm hs] using (reflectLp μ p g hs).symm_apply_apply f

section Neg

variable {E F : Type*} [MeasurableSpace E] [InvolutiveNeg E] [MeasurableNeg E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E) [μ.IsNegInvariant] (p : ℝ≥0∞)
  [Fact (1 ≤ p)]

/-- The reflection `f ↦ f (-·)` of `Lᵖ(E, F)` for a negation-invariant measure `μ` on the whole
space, as a linear isometric equivalence. It is an involution
(`MeasureTheory.Measure.negLp_symm`, `MeasureTheory.Measure.negLp_negLp`). -/
def negLp : Lp F p μ ≃ₗᵢ[ℝ] Lp F p μ :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ (μ.measurePreserving_neg) (μ.measurePreserving_neg)
    (.of_forall fun x ↦ neg_neg x)

/-- The reflection of an `Lᵖ` class is precomposition with `x ↦ -x`. -/
theorem negLp_apply (f : Lp F p μ) :
    negLp μ p f = Lp.compMeasurePreserving Neg.neg μ.measurePreserving_neg f :=
  Lp.compMeasurePreservingₗᵢEquiv_apply ℝ _ _ _ f

/-- The reflection of an `Lᵖ` class is represented by the reflection of its representative. -/
theorem coeFn_negLp (f : Lp F p μ) : negLp μ p f =ᵐ[μ] fun x ↦ f (-x) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ f

/-- The reflection of `Lᵖ(E, F)` is its own inverse. -/
@[simp]
theorem negLp_symm : (negLp (F := F) μ p).symm = negLp μ p :=
  Lp.compMeasurePreservingₗᵢEquiv_symm ℝ _ _ _ _ _ (.of_forall fun x ↦ neg_neg x) .rfl

/-- Reflecting an `Lᵖ` class twice gives the class back. -/
@[simp]
theorem negLp_negLp (f : Lp F p μ) : negLp μ p (negLp μ p f) = f := by
  simpa only [negLp_symm] using (negLp μ p).symm_apply_apply f

end Neg

end MeasureTheory.Measure
