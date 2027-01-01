/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.ForwardDiff.List
public import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# The forward difference operator on `Lᵖ`

For a right-invariant measure on an additive group and `1 ≤ p ≤ ∞`, the forward difference
`f ↦ f(· + h) - f` is a continuous linear operator on `Lᵖ`. On a commutative group, products of
these operators along a list of steps represent the mixed differences `Δ_{h₁} ⋯ Δ_{hₙ} f`. This
turns bounds for the `Lᵖ` seminorms of mixed differences into bounds for operators on `Lᵖ`. Every
operator on `Lᵖ` that commutes with translation by `h`, such as convolution with an integrable
kernel, commutes with the forward difference of step `h`.

## Main declarations

* `MeasureTheory.Measure.fwdDiffLp`: the forward difference as a continuous linear operator on
  `Lᵖ`.
* `MeasureTheory.Measure.coeFn_fwdDiffLp`, `MeasureTheory.Measure.coeFn_list_prod_fwdDiffLp`: the
  operator and its products are almost everywhere the pointwise differences `fwdDiff` and
  `TauCeti.fwdDiffList`.
* `MeasureTheory.Measure.commute_fwdDiffLp`: it commutes with every operator that commutes with
  translation.
-/

public section

noncomputable section

open TauCeti
open scoped ENNReal

namespace MeasureTheory.Measure

section AddGroup

variable {G F : Type*} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure G} [μ.IsAddRightInvariant]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The forward difference `f ↦ f(· + h) - f` with step `h`, as a continuous linear operator on
`Lᵖ`. -/
def fwdDiffLp (μ : Measure G) [μ.IsAddRightInvariant] (p : ℝ≥0∞) [Fact (1 ≤ p)] (h : G) :
    Lp F p μ →L[ℝ] Lp F p μ :=
  (μ.translateLp (F := F) p h).toContinuousLinearEquiv.toContinuousLinearMap - 1

/-- The forward difference on `Lᵖ` is the translate minus the function. -/
theorem fwdDiffLp_apply (h : G) (f : Lp F p μ) :
    μ.fwdDiffLp p h f = μ.translateLp p h f - f := by
  simp [fwdDiffLp]

/-- An operator on `Lᵖ` that commutes with translation by `h` commutes with the forward difference
of step `h`. -/
theorem commute_fwdDiffLp {T : Lp F p μ →L[ℝ] Lp F p μ} {h : G}
    (hT : ∀ f, T (μ.translateLp p h f) = μ.translateLp p h (T f)) :
    Commute T (μ.fwdDiffLp p h) :=
  .sub_right (ContinuousLinearMap.ext hT) (.one_right _)

end AddGroup

variable {G F : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure G} [μ.IsAddRightInvariant]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The forward difference on `Lᵖ` is almost everywhere the pointwise forward difference. -/
theorem coeFn_fwdDiffLp (h : G) (f : Lp F p μ) : μ.fwdDiffLp p h f =ᵐ[μ] fwdDiff h f := by
  rw [fwdDiffLp_apply]
  filter_upwards [Lp.coeFn_sub (μ.translateLp p h f) f, coeFn_translateLp h f] with x h₁ h₂
  rw [h₁, Pi.sub_apply, h₂, Function.comp_apply, fwdDiff]

/-- The product of the forward difference operators along a list of steps is almost everywhere the
pointwise mixed difference `Δ_{h₁} ⋯ Δ_{hₙ} f`. -/
theorem coeFn_list_prod_fwdDiffLp (l : List G) (f : Lp F p μ) :
    (l.map (μ.fwdDiffLp p)).prod f =ᵐ[μ] fwdDiffList l f := by
  induction l with
  | nil => simp
  | cons h l ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, fwdDiffList_cons]
    filter_upwards [coeFn_fwdDiffLp h ((l.map (μ.fwdDiffLp p)).prod f), ih,
      (measurePreserving_add_right μ h).quasiMeasurePreserving.ae_eq_comp ih] with x h₁ h₂ h₃
    rw [h₁, fwdDiff, fwdDiff, h₂]
    exact congrArg (· - _) h₃

end MeasureTheory.Measure
