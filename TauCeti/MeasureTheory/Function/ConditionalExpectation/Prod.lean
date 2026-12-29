/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.ConditionalExpectation.MeasurePreserving

/-!
# Conditional expectation given the first coordinate of a product

On the product of a σ-finite measure `μ` and a probability measure `ν`, the conditional expectation
of an integrable function `f` with values in a Banach space given the first coordinate is the
partial integral `z ↦ ∫ f (z.1, y) dν(y)`: it keeps the first coordinate and integrates out the
second. The analogue for a finite product of measures, given all coordinates but one, is
`TauCeti.condExp_comap_restrict_ae_eq`.

## Main results

* `TauCeti.condExp_comap_fst_prod_ae_eq_integral`: the conditional expectation given the first
  coordinate is the partial integral over the second.
-/

public section

open MeasureTheory

namespace TauCeti

variable {α β E : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Conditioning on the first coordinate.** Under the product of a σ-finite measure `μ` and a
probability measure `ν`, the conditional expectation of an integrable `f` given the first
coordinate is almost everywhere the partial integral `z ↦ ∫ y, f (z.1, y) ∂ν`. -/
theorem condExp_comap_fst_prod_ae_eq_integral {μ : Measure α} [SigmaFinite μ]
    {ν : Measure β} [IsProbabilityMeasure ν] {f : α × β → E} (hf : Integrable f (μ.prod ν)) :
    (μ.prod ν)[f | mα.comap Prod.fst] =ᵐ[μ.prod ν] fun z ↦ ∫ y, f (z.1, y) ∂ν := by
  have hfst : MeasurePreserving Prod.fst (μ.prod ν) μ := measurePreserving_fst
  have : SigmaFinite ((μ.prod ν).trim measurable_fst.comap_le) :=
    (hfst.sigmaFinite_trim_comap_iff_sigmaFinite_trim le_rfl).2 (by rwa [trim_eq_self])
  set g : α → E := fun x ↦ ∫ y, f (x, y) ∂ν
  have hg : Integrable (fun z : α × β ↦ g z.1) (μ.prod ν) := hf.integral_prod_left.comp_fst ν
  have hgm : AEStronglyMeasurable[mα.comap Prod.fst] (g ∘ Prod.fst) (μ.prod ν) :=
    .comp_ae_measurable' (by rw [hfst.map_eq]; exact hf.integral_prod_left.1)
      measurable_fst.aemeasurable
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hf
    (fun _ _ _ ↦ hg.integrableOn) ?_ hgm).symm
  -- an event of the first coordinate is a strip `A ×ˢ univ`, where Fubini's theorem applies
  rintro _ ⟨A, -, rfl⟩ -
  rw [← Set.prod_univ, setIntegral_prod _ hg.integrableOn, setIntegral_prod _ hf.integrableOn]
  simp [g]

end TauCeti
