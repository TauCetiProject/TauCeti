/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.IdentDistrib.CondExp
public import Mathlib.Probability.Independence.Conditional
import TauCeti.Probability.Independence.Conditional

/-!
# Joint conditional laws of conditionally independent variables

The marginal conditional laws determine the joint conditional law of a conditionally
independent pair. In particular, two conditionally independent variables with the same
conditional law are conditionally exchangeable. This supplies joint symmetry from
marginal tangency when comparing martingale increments with independent copies.

The finite-measure and standard Borel assumptions on the source are those of Mathlib's
conditional-independence predicate. On an infinite measure space, conditional independence
can instead be tested on finite-measure conditioning events. A sigma-finite conditioning
level then gives the same exchangeability conclusion. The target measurable spaces are
arbitrary.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.4, pp. 324–328.
-/

public section

open MeasureTheory Set TauCeti

namespace ProbabilityTheory.CondIndepFun

variable {Ω α β : Type*} {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsFiniteMeasure μ]
  {hm : m ≤ mΩ} {f f' : Ω → α} {g g' : Ω → β}

private theorem condIdentDistrib_prodMk_of_measurable (hfg : CondIndepFun m hm f g μ)
    (hf'g' : CondIndepFun m hm f' g' μ)
    (hf : Measurable f) (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g')
    (hff' : CondIdentDistrib m f f' μ) (hgg' : CondIdentDistrib m g g' μ) :
    CondIdentDistrib m (fun ω ↦ (f ω, g ω)) (fun ω ↦ (f' ω, g' ω)) μ := by
  have hleft := (condIdentDistrib_iff_condExp_indicator hm hf.aemeasurable hf'.aemeasurable).1 hff'
  have hright := (condIdentDistrib_iff_condExp_indicator hm hg.aemeasurable hg'.aemeasurable).1 hgg'
  have hprod := (condIndepFun_iff_condExp_inter_preimage_eq_mul hf hg).1 hfg
  have hprod' := (condIndepFun_iff_condExp_inter_preimage_eq_mul hf' hg').1 hf'g'
  apply condIdentDistrib_iff.2
  intro s hs
  refine ⟨(hf.prodMk hg).aemeasurable.restrict,
    (hf'.prodMk hg').aemeasurable.restrict, ?_⟩
  apply Measure.ext_prod
  intro a b ha hb
  rw [Measure.map_apply (hf.prodMk hg) (ha.prod hb),
    Measure.map_apply (hf'.prodMk hg') (ha.prod hb), mk_preimage_prod, mk_preimage_prod]
  have heq : μ[(f ⁻¹' a ∩ g ⁻¹' b).indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[μ]
      μ[(f' ⁻¹' a ∩ g' ⁻¹' b).indicator (fun _ ↦ (1 : ℝ)) | m] := by
    filter_upwards [hprod a b ha hb, hprod' a b ha hb, hleft a ha, hright b hb]
      with ω h₁ h₂ h₃ h₄
    exact h₁.trans ((congrArg₂ (· * ·) h₃ h₄).trans h₂.symm)
  simpa only [Measure.restrict_apply' (hm s hs)] using
    measure_inter_eq_of_condExp_indicator_ae_eq hm
      ((hf ha).inter (hg hb)).nullMeasurableSet
      ((hf' ha).inter (hg' hb)).nullMeasurableSet heq hs

/-- The joint conditional law of a conditionally independent pair is determined by its
marginal conditional laws. The pairs need not be independent of each other. Measurability
up to null sets is already included in the marginal conditional-law hypotheses. -/
theorem condIdentDistrib_prodMk (hfg : CondIndepFun m hm f g μ)
    (hf'g' : CondIndepFun m hm f' g' μ)
    (hff' : CondIdentDistrib m f f' μ) (hgg' : CondIdentDistrib m g g' μ) :
    CondIdentDistrib m (fun ω ↦ (f ω, g ω)) (fun ω ↦ (f' ω, g' ω)) μ := by
  have hf := hff'.identDistrib.aemeasurable_fst
  have hf' := hff'.identDistrib.aemeasurable_snd
  have hg := hgg'.identDistrib.aemeasurable_fst
  have hg' := hgg'.identDistrib.aemeasurable_snd
  have h := condIdentDistrib_prodMk_of_measurable
    (hfg.congr hf.ae_eq_mk hg.ae_eq_mk) (hf'g'.congr hf'.ae_eq_mk hg'.ae_eq_mk)
    hf.measurable_mk hg.measurable_mk hf'.measurable_mk hg'.measurable_mk
    (hff'.congr hf.ae_eq_mk hf'.ae_eq_mk) (hgg'.congr hg.ae_eq_mk hg'.ae_eq_mk)
  exact h.congr (hf.ae_eq_mk.prodMk hg.ae_eq_mk).symm
    (hf'.ae_eq_mk.prodMk hg'.ae_eq_mk).symm

/-- Conditionally independent variables with equal conditional laws form a conditionally
exchangeable pair. This is stronger than equality of the two marginal conditional laws. -/
theorem condIdentDistrib_swap {g : Ω → α} (hfg : CondIndepFun m hm f g μ)
    (h : CondIdentDistrib m f g μ) :
    CondIdentDistrib m (fun ω ↦ (f ω, g ω)) (fun ω ↦ (g ω, f ω)) μ :=
  hfg.condIdentDistrib_prodMk hfg.symm h h.symm

end ProbabilityTheory.CondIndepFun

namespace TauCeti.CondIdentDistrib

open scoped ENNReal

variable {Ω α : Type*} {m mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  [MeasurableSpace α] {μ : Measure Ω} {f g : Ω → α}

/-- Conditional independence on every finite past event and equality of conditional laws
imply conditional exchangeability on a sigma-finite conditioning level. The ambient measure
may be infinite. The finite-measure instance in the hypothesis is supplied by the event. -/
theorem swap_of_condIndepFun_restrict (h : CondIdentDistrib m f g μ) (hm : m ≤ mΩ)
    [SigmaFinite (μ.trim hm)]
    (hind : ∀ s, MeasurableSet[m] s → ∀ hs : μ s < ∞,
      letI : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hs⟩
      ProbabilityTheory.CondIndepFun m hm f g (μ.restrict s)) :
    CondIdentDistrib m (fun ω ↦ (f ω, g ω)) (fun ω ↦ (g ω, f ω)) μ := by
  apply (condIdentDistrib_iff_finite hm).2
  intro s hs hfin
  let : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hfin⟩
  exact ((hind s hs hfin).condIdentDistrib_swap (h.restrict hm hs)).identDistrib

end TauCeti.CondIdentDistrib
