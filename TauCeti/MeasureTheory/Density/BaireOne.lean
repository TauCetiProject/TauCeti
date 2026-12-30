/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Density.ApproximateContinuity
public import TauCeti.Topology.Baire.BaireOne
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.Analysis.Calculus.Deriv.BaireOne
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.SpecialFunctions.Trigonometric.BaireOne
import TauCeti.MeasureTheory.Density.Measurability

/-!
# Approximately continuous functions are of the first Baire class

A function `f : ℝ → ℝ` that is approximately continuous (for Lebesgue measure) at every point is
of the first Baire class: it is a pointwise limit of continuous functions.

## Proof

The composite `g = arctan ∘ f` is approximately continuous everywhere and bounded. By Denjoy's
criterion (`TauCeti.aemeasurable_iff_ae_approximatelyContinuousAt`) it is measurable, so by
`TauCeti.hasDerivAt_integral_of_approximatelyContinuousAt` it is the derivative of its indefinite
integral at every point, and derivatives are of the first Baire class
(`Differentiable.isBaireOne_deriv`). The transfer back to `f` uses
`TauCeti.isBaireOne_arctan_comp_iff`.

## References

* A. M. Bruckner, *Differentiation of Real Functions*, Lecture Notes in Mathematics 659,
  Springer, 1978, Chapter II, Theorem 5.5, p. 21.
-/

public section

open Filter MeasureTheory Set Topology Real

namespace TauCeti

/-- **Approximately continuous functions are of the first Baire class** (Bruckner, Chapter II,
Theorem 5.5(b)): a function `f : ℝ → ℝ` that is approximately continuous with respect to Lebesgue
measure at every point is a pointwise limit of continuous functions. -/
theorem isBaireOne_of_approximatelyContinuousAt {f : ℝ → ℝ}
    (hf : ∀ x, ApproximatelyContinuousAt volume f x) : IsBaireOne f := by
  rw [← isBaireOne_arctan_comp_iff]
  set g := arctan ∘ f
  have hg (x : ℝ) : ApproximatelyContinuousAt volume g x :=
    continuous_arctan.continuousAt.comp_approximatelyContinuousAt (hf x)
  have hbound (y : ℝ) : ‖g y‖ ≤ π / 2 := by
    simpa only [g, Function.comp_apply, norm_eq_abs] using (abs_arctan_lt_pi_div_two (f y)).le
  -- By Denjoy's criterion `g` is almost everywhere strongly measurable.
  have hmeas : AEStronglyMeasurable g volume :=
    (aemeasurable_iff_ae_approximatelyContinuousAt.2 (ae_of_all _ hg)).aestronglyMeasurable
  -- So `g` is the derivative of its indefinite integral at every point.
  have hderiv (x : ℝ) : HasDerivAt (fun u ↦ ∫ t in (0 : ℝ)..u, g t) (g x) x := by
    refine hasDerivAt_integral_of_approximatelyContinuousAt ?_ hmeas.stronglyMeasurableAtFilter
      (Eventually.of_forall hbound) (hg x)
    exact (intervalIntegrable_const (c := π / 2)).mono_fun' hmeas.restrict (ae_of_all _ hbound)
  have h := Differentiable.isBaireOne_deriv fun x ↦ (hderiv x).differentiableAt
  rwa [deriv_eq hderiv] at h

end TauCeti
