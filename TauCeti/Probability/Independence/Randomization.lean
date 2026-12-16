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
  let S : A × E → A × E := fun p ↦ (p.1, T p.1 p.2)
  have hS : Measurable S := measurable_fst.prodMk hT
  have hprod := hind.map_prod_eq_prod_map_map hU hX
  have hpres := (MeasurePreserving.id (P.map U)).skew_product hT hinv
  refine ⟨hU.prodMk (hT.comp_aemeasurable (hU.prodMk hX)), hU.prodMk hX, ?_⟩
  calc
    P.map (fun ω ↦ (U ω, T (U ω) (X ω))) =
        (P.map (fun ω ↦ (U ω, X ω))).map S :=
      (hS.aemeasurable.map_map_of_aemeasurable (hU.prodMk hX)).symm
    _ = ((P.map U).prod (P.map X)).map S := by rw [hprod]
    _ = (P.map U).prod (P.map X) := hpres.map_eq
    _ = P.map (fun ω ↦ (U ω, X ω)) := hprod.symm

end ProbabilityTheory.IndepFun
