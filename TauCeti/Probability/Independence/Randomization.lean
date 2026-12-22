/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.IdentDistrib

/-!
# Random transformations preserving a law

If a random parameter is independent of a random variable, and almost every fixed parameter
acts by a transformation preserving its law, applying the random transformation preserves
the joint law with the parameter. In particular the transformed variable remains independent
of the parameter. No independence between components of the parameter is required.

This is the product-law argument underlying randomization of symmetric random vectors.
-/

public section

open MeasureTheory

namespace ProbabilityTheory.IndepFun

variable {Ω A E : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
  {P : Measure Ω} [IsFiniteMeasure P] {U : Ω → A} {X : Ω → E}

/-- An independent random transformation preserving the law of `X` preserves its joint law
with the parameter. The invariance assumption is required only almost everywhere under
the parameter law. All random variables may be measurable only up to null sets. -/
theorem identDistrib_prodMk_of_map_eq (hind : IndepFun U X P)
    (hU : AEMeasurable U P) (hX : AEMeasurable X P) {T : A → E → E}
    (hT : Measurable (Function.uncurry T))
    (hinv : ∀ᵐ a ∂P.map U, (P.map X).map (T a) = P.map X) :
    IdentDistrib (fun ω ↦ (U ω, T (U ω) (X ω))) (fun ω ↦ (U ω, X ω)) P P := by
  have hpres := (MeasurePreserving.id (P.map U)).skew_product hT hinv
  have hp := hind.hasLaw_prod (hasLaw_map hU) (hasLaw_map hX)
  exact (hpres.comp_hasLaw hp).identDistrib hp

end ProbabilityTheory.IndepFun
