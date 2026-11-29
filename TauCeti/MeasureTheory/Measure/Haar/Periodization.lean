/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Quotient
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Measure.Haar.Quotient

/-!
# Measurability and integrability of periodization

Weil's formula for extended nonnegative integrals bounds the periodization of a nonnegative
integrable function. Finiteness almost everywhere then gives the corresponding Bochner
integrability and almost-everywhere summability of the translates.
-/

public section

open MeasureTheory Filter
open scoped ENNReal

namespace QuotientGroup

/-- The sum of translates of a measurable function descends to a measurable function on the
quotient by a countable subgroup. -/
theorem measurable_automorphize {G : Type*} [Group G] [MeasurableSpace G]
    {Γ : Subgroup G} [Countable Γ] [MeasurableConstSMul Gᵐᵒᵖ G]
    {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [TopologicalSpace.IsCompletelyPseudoMetrizableSpace E]
    [MeasurableAdd₂ E] {f : G → E} (hf : Measurable f) :
    Measurable (automorphize (Γ := Γ) f) := by
  refine measurable_from_quotient.mpr ?_
  simp only [Function.comp_def, automorphize_mk]
  exact Measurable.tsum fun γ : Γ.op ↦ hf.comp (measurable_const_smul γ)

variable {G : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace G]
  [IsTopologicalGroup G] [PolishSpace G] [BorelSpace G] {Γ : Subgroup G} [Γ.Normal]
  [Countable Γ] [IsClosed (Γ : Set G)] {μ : Measure G} [μ.IsMulRightInvariant]

/-- The periodization of a measurable nonnegative integrable function is integrable on the
quotient with its measure induced from a fundamental domain. Outside a null set the sum of
its translates converges. -/
theorem integrable_automorphize_of_nonneg {D : Set G} (hD : IsFundamentalDomain Γ.op D μ)
    {f : G → ℝ} (hf : Integrable f μ) (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) :
    let ν := (μ.restrict D).map (mk : G → G ⧸ Γ)
    Integrable (automorphize (Γ := Γ) f) ν ∧
      ∀ᵐ x ∂μ, Summable fun γ : Γ.op ↦ f (γ • x) := by
  let ν := (μ.restrict D).map (mk : G → G ⧸ Γ)
  let P := automorphize (Γ := Γ) (fun x ↦ ENNReal.ofReal (f x))
  have hP : Measurable P := measurable_automorphize hm.ennreal_ofReal
  have hi : ∫⁻ y, P y ∂ν ≠ ∞ := by
    have : HasFundamentalDomain Γ.op G μ := ⟨⟨D, hD⟩⟩
    have : QuotientMeasureEqMeasurePreimage μ ν :=
      hD.quotientMeasureEqMeasurePreimage_quotientMeasure
    rw [← lintegral_eq_lintegral_automorphize (μ := μ) ν hm.ennreal_ofReal]
    simpa only [Real.eNorm_of_nonneg (hn _)] using hf.hasFiniteIntegral.ne
  have hfin : ∀ᵐ y ∂ν, P y ≠ ∞ := (ae_lt_top hP hi).mono fun _ h ↦ h.ne
  have heq : automorphize (Γ := Γ) f = fun y ↦ (P y).toReal := by
    funext y
    induction y using Quotient.inductionOn with
    | h x =>
      simp only [P, automorphize_mk]
      rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
      simp only [ENNReal.toReal_ofReal (hn _)]
  refine ⟨heq ▸ integrable_toReal_of_lintegral_ne_top hP.aemeasurable hi, ?_⟩
  have hmk : Measurable (mk : G → G ⧸ Γ) := measurable_coe
  have hfin' := ae_of_ae_map hmk.aemeasurable (hD.absolutelyContinuous_map.ae_le hfin)
  filter_upwards [hfin'] with x hx
  simp only [P, automorphize_mk] at hx
  simpa only [ENNReal.toReal_ofReal (hn _)] using ENNReal.summable_toReal hx

end QuotientGroup
