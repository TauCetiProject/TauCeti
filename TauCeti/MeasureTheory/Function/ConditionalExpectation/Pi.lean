/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Pi
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Conditional expectation given all coordinates but one

On a finite product of σ-finite measures in which the factor at `i` is a probability measure,
the conditional expectation of an integrable function `f` with values in a Banach space given
the coordinates other than `i` is the partial integral `x ↦ ∫ f (update x i y) dμᵢ(y)`: it
integrates out coordinate `i` and keeps the others.

## Main results

* `TauCeti.condExp_comap_restrict_ae_eq`: the conditional expectation given the other coordinates
  is the partial integral over coordinate `i`.
-/

public section

open MeasureTheory Function

namespace TauCeti

variable {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]

variable [Fintype ι]

/-- **Conditional expectation given all coordinates but one.** On a finite product of σ-finite
measures whose factor at `i` is a probability measure, the conditional expectation of an
integrable function `f` given the coordinates other than `i` is almost everywhere the partial
integral `x ↦ ∫ f (update x i y) dμᵢ(y)`. -/
theorem condExp_comap_restrict_ae_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)] (i : ι)
    [IsProbabilityMeasure (μ i)] {f : (∀ j, α j) → E} (hf : Integrable f (Measure.pi μ)) :
    (Measure.pi μ)[f | MeasurableSpace.comap (fun x (j : {j // j ≠ i}) ↦ x j) inferInstance]
      =ᵐ[Measure.pi μ] fun x ↦ ∫ y, f (update x i y) ∂μ i := by
  have hr : Measurable (fun (x : ∀ j, α j) (j : {j // j ≠ i}) ↦ x j) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply _
  have hm := hr.comap_le
  -- The trimmed measure is σ-finite: its image under the restriction is a product of σ-finite
  -- measures, since the discarded factor at `i` is a probability measure.
  have : ∀ j : {j // j ∉ Set.range (Embedding.subtype (· ≠ i))}, IsProbabilityMeasure (μ j) :=
    fun ⟨j, hj⟩ ↦ by
      obtain rfl : j = i := by simpa using hj
      infer_instance
  have : SigmaFinite ((Measure.pi μ).trim hm) := by
    -- `Embedding.subtype` composes to the restriction map by definition.
    have hmp : MeasurePreserving (fun (x : ∀ j, α j) (j : {j // j ≠ i}) ↦ x j) (Measure.pi μ)
        (Measure.pi fun j : {j // j ≠ i} ↦ μ j.val) :=
      measurePreserving_pi_comp_embedding μ (Embedding.subtype (· ≠ i))
    have hσ : SigmaFinite ((Measure.pi μ).map fun x (j : {j // j ≠ i}) ↦ x j) := by
      rw [hmp.map_eq]
      infer_instance
    rw [← map_trim_comap hr] at hσ
    exact SigmaFinite.of_map _ (Measurable.of_comap_le le_rfl).aemeasurable hσ
  -- Replace `f` by a strongly measurable version.
  have hff' : f =ᵐ[Measure.pi μ] hf.1.mk f := hf.1.ae_eq_mk
  have hf' : Integrable (hf.1.mk f) (Measure.pi μ) := hf.congr hff'
  have hg : (fun x ↦ ∫ y, f (update x i y) ∂μ i) =ᵐ[Measure.pi μ]
      fun x ↦ ∫ y, hf.1.mk f (update x i y) ∂μ i := by
    filter_upwards [ae_ae_pi_update μ i hff'] with x hx using integral_congr_ae hx
  refine (condExp_congr_ae hff').trans (Filter.EventuallyEq.trans ?_ hg.symm)
  have hgi : Integrable (fun x ↦ ∫ y, hf.1.mk f (update x i y) ∂μ i) (Measure.pi μ) :=
    (integrable_comp_update_prod μ i hf').integral_prod_left
  have hgm : StronglyMeasurable (fun x ↦ ∫ y, hf.1.mk f (update x i y) ∂μ i) :=
    (hf.1.stronglyMeasurable_mk.comp_measurable measurable_update').integral_prod_right'
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf' (fun _ _ _ ↦ hgi.integrableOn) ?_
    (stronglyMeasurable_comap_restrict_of_update_eq i hgm fun x z ↦ by
      simp only [update_idem]).aestronglyMeasurable).symm
  rintro s ⟨S, hS, rfl⟩ -
  have hs : MeasurableSet ((fun (x : ∀ j, α j) (j : {j // j ≠ i}) ↦ x j) ⁻¹' S) :=
    hm _ ⟨S, hS, rfl⟩
  rw [← integral_indicator hs, ← integral_indicator hs,
    ← integral_integral_update_pi μ i (hf'.indicator hs)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  -- Membership in the preimage does not depend on coordinate `i`.
  have hmem (y : α i) :
      (fun j : {j // j ≠ i} ↦ update x i y j) = fun j : {j // j ≠ i} ↦ x j :=
    funext fun j ↦ update_of_ne j.property y x
  by_cases hx : (fun j : {j // j ≠ i} ↦ x j) ∈ S
  · simp [Set.indicator_of_mem, hx, hmem]
  · simp [Set.indicator_of_notMem, hx, hmem]

end TauCeti
