/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.Dynamics.Ergodic.MeasurePreserving
public import TauCeti.MeasureTheory.Function.ConditionalExpectation.Relative
import TauCeti.MeasureTheory.Function.StronglyMeasurable.FiniteSupport

/-!
# Conditional expectations under measure-preserving maps

Pulling an observable back along a measure-preserving map commutes with conditional expectation,
provided the conditioning σ-algebra is pulled back as well. The map need not be invertible or
injective. In particular, adjoining an independent probability space preserves conditional
expectations of old observables given old information.

The results hold for Banach-valued observables, including finite vectors and matrices. Only the
measure trimmed to the conditioning σ-algebra needs to be sigma-finite. Nonintegrable observables
are covered using Mathlib's convention that their conditional expectation is zero.

The same holds for relative conditional expectations, which need neither integrability nor
σ-finiteness of the trimmed measure: σ-integrability pulls back along a measure-preserving map
(`MeasureTheory.MeasurePreserving.sigmaIntegrable_comp`), and so does every relative conditional
expectation of an almost everywhere strongly measurable observable
(`MeasureTheory.MeasurePreserving.isRelativeCondExp_comp`). Set integrals over preimages are
computed by `MeasureTheory.MeasurePreserving.setIntegral_preimage`, which needs no injectivity of
the map.

The proof uses the characterization of conditional expectation by integrals over measurable
sets, as in Tao, *Topics in Random Matrix Theory* (2012), §1.1.
-/

public section

open MeasureTheory

namespace MeasureTheory.MeasurePreserving

open TauCeti

variable {α β E : Type*} {m : MeasurableSpace β} [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
  [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β} {g : α → β}

/-- The integral of `f ∘ g` over the preimage `g ⁻¹' t` is the integral of `f` over `t`. Unlike
Mathlib's `MeasureTheory.MeasurePreserving.setIntegral_preimage_emb`, the map need not be a
measurable embedding, but `f` must be almost everywhere strongly measurable on `t`. -/
theorem setIntegral_preimage [NormedSpace ℝ E] (hg : MeasurePreserving g μ ν) {t : Set β}
    (ht : MeasurableSet t) {f : β → E} (hf : AEStronglyMeasurable f (ν.restrict t)) :
    ∫ x in g ⁻¹' t, f (g x) ∂μ = ∫ y in t, f y ∂ν := by
  have hgt := hg.restrict_preimage ht
  rw [← hgt.map_eq] at hf ⊢
  exact (integral_map hgt.measurable.aemeasurable hf).symm

/-- **σ-integrability pulls back along a measure-preserving map.** If `f` is σ-integrable with
respect to a sub-σ-algebra `m`, then `f ∘ g` is σ-integrable with respect to `m.comap g`: the
preimages of a cover for `f` form a cover for `f ∘ g`. -/
theorem sigmaIntegrable_comp (hg : MeasurePreserving g μ ν) (hm : m ≤ mβ) {f : β → E}
    (hf : SigmaIntegrable m f ν) : SigmaIntegrable (m.comap g) (f ∘ g) μ := by
  obtain ⟨A, hA, hAU, hfA⟩ := sigmaIntegrable_def.1 hf
  refine sigmaIntegrable_def.2 ⟨fun n ↦ g ⁻¹' A n, fun n ↦ ⟨A n, hA n, rfl⟩, by
    rw [← Set.preimage_iUnion, hAU, Set.preimage_univ], fun n ↦ ?_⟩
  exact (hg.restrict_preimage (hm _ (hA n))).integrable_comp_of_integrable (hfA n)

/-- **Relative conditional expectations pull back along a measure-preserving map.** If `h` is a
relative conditional expectation of an almost everywhere strongly measurable `f` with respect to
`m`, then `h ∘ g` is one of `f ∘ g` with respect to `m.comap g`. The map need not be injective and
the trimmed measures need not be σ-finite. -/
theorem isRelativeCondExp_comp [NormedSpace ℝ E] (hg : MeasurePreserving g μ ν) {hm : m ≤ mβ}
    {f h : β → E} (hf : AEStronglyMeasurable f ν) (hfh : IsRelativeCondExp hm ν f h) :
    IsRelativeCondExp ((MeasurableSpace.comap_mono hm).trans hg.measurable.comap_le) μ (f ∘ g)
      (h ∘ g) := by
  obtain ⟨h₀, hh₀, hae⟩ := hfh.exists_finStronglyMeasurable_trim_ae_eq
  refine ⟨⟨h₀ ∘ g, hh₀.comp_measurePreserving (hg.trim_comap hm),
    hg.quasiMeasurePreserving.ae_eq_comp hae⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ hfs hhs
  have htm := hm t ht
  have hgt := hg.restrict_preimage htm
  have hh : AEStronglyMeasurable h ν := hfh.sigmaIntegrable.aestronglyMeasurable
  simp only [Function.comp_apply]
  rw [hg.setIntegral_preimage htm hh.restrict, hg.setIntegral_preimage htm hf.restrict]
  exact hfh.setIntegral_eq ht ((hgt.integrable_comp hf.restrict).1 hfs)
    ((hgt.integrable_comp hh.restrict).1 hhs)

end MeasureTheory.MeasurePreserving

namespace MeasureTheory.MeasurePreserving

variable {α β E : Type*} {m : MeasurableSpace β}
  [mα : MeasurableSpace α] [mβ : MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure α} {ν : Measure β} {g : α → β}

/-- Conditional expectation commutes with pullback along a measure-preserving map when the
conditioning σ-algebra is also pulled back. No injectivity or inverse for the map is required. -/
theorem condExp_comap (hg : MeasurePreserving g μ ν) (hm : m ≤ mβ)
    [SigmaFinite (ν.trim hm)] {f : β → E} (hf : AEStronglyMeasurable f ν) :
    μ[f ∘ g | m.comap g] =ᵐ[μ] (ν[f | m]) ∘ g := by
  have hmg : m.comap g ≤ mα := (MeasurableSpace.comap_mono hm).trans hg.measurable.comap_le
  have htrim := hg.trim_comap hm
  have : SigmaFinite (μ.trim hmg) := by
    let : MeasurableSpace α := m.comap g
    let : MeasurableSpace β := m
    exact htrim.sigmaFinite
  by_cases hfi : Integrable f ν
  · have hcomp : Integrable (f ∘ g) μ := hg.integrable_comp_of_integrable hfi
    have hce : Integrable ((ν[f | m]) ∘ g) μ :=
      hg.integrable_comp_of_integrable integrable_condExp
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmg hcomp
      (fun _ _ _ ↦ hce.integrableOn) ?_
      ((stronglyMeasurable_condExp.comp_measurable
        (measurable_iff_comap_le.mpr le_rfl)).aestronglyMeasurable)).symm
    rintro _ ⟨s, hs, rfl⟩ _
    exact (hg.setIntegral_preimage (hm s hs) integrable_condExp.aestronglyMeasurable.restrict).trans
      ((setIntegral_condExp hm hfi hs).trans (hg.setIntegral_preimage (hm s hs) hf.restrict).symm)
  · have hcomp : ¬ Integrable (f ∘ g) μ := fun h ↦ hfi ((hg.integrable_comp hf).mp h)
    rw [condExp_of_not_integrable hcomp, condExp_of_not_integrable hfi]
    exact Filter.EventuallyEq.rfl

end MeasureTheory.MeasurePreserving

namespace TauCeti

variable {α β E : Type*} {m : MeasurableSpace α}
  [mα : MeasurableSpace α] [MeasurableSpace β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure α} {ν : Measure β}

/-- Adjoining an independent probability space preserves conditional expectations of old
observables given the pullback of the old conditioning σ-algebra. The old measure need not be a
probability measure or even finite. -/
theorem condExp_prod_fst [IsProbabilityMeasure ν] (hm : m ≤ mα)
    [SigmaFinite (μ.trim hm)] {f : α → E} (hf : AEStronglyMeasurable f μ) :
    (μ.prod ν)[f ∘ Prod.fst | m.comap Prod.fst] =ᵐ[μ.prod ν] (μ[f | m]) ∘ Prod.fst :=
  (measurePreserving_fst (μ := μ) (ν := ν)).condExp_comap hm hf

end TauCeti
