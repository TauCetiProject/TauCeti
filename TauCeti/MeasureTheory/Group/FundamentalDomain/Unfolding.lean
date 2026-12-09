/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Unfolding discrete orbit sums

For a countable measure-preserving action, the action map sends the product of the measure on a
fundamental domain and counting measure to the original measure. This gives Weil's integration
formula on the measured orbit quotient, with the quotient measure induced by the fundamental
domain. In particular, one can unfold a theta sum on the idele class group as in Tate's thesis,
*Fourier analysis in number fields and Hecke's zeta-functions*, §4.
-/

public section

open MeasureTheory Measure
open scoped ENNReal Pointwise

namespace MeasureTheory.IsFundamentalDomain

variable {Γ X : Type*} [Group Γ] [MulAction Γ X] [MeasurableSpace Γ] [MeasurableSpace X]
  [Countable Γ] [MeasurableSingletonClass Γ] [MeasurableConstSMul Γ X]
  {μ : Measure X} [SMulInvariantMeasure Γ X μ] {D : Set X}

/-- The translates of a fundamental domain integrate with counting measure in the translating
variable and the restricted measure in the other variable. -/
@[to_additive measurePreserving_vadd_prod_count
  /-- The translates of an additive fundamental domain integrate with counting measure
  in the translating variable and the restricted measure in the other variable. -/]
theorem measurePreserving_smul_prod_count (hD : IsFundamentalDomain Γ D μ) :
    MeasurePreserving (fun p : X × Γ ↦ p.2 • p.1) ((μ.restrict D).prod count) μ := by
  have hm : Measurable (fun p : X × Γ ↦ p.2 • p.1) :=
    measurable_from_prod_countable_left measurable_const_smul
  refine ⟨hm, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply (hm hs)]
  calc
    _ = ∫⁻ x in D, ∑' g : Γ, s.indicator (1 : X → ℝ≥0∞) (g • x) ∂μ := by
      refine lintegral_congr fun x ↦ ?_
      rw [← lintegral_count]
      have hx := measurable_prodMk_left (x := x) (hm hs)
      rw [← lintegral_indicator_one hx]
      exact lintegral_congr fun g ↦
        Set.indicator_comp_right (fun g : Γ ↦ g • x) (g := (1 : X → ℝ≥0∞)) (x := g)
    _ = μ s := by
      have hsm (g : Γ) : Measurable (fun x ↦ s.indicator (1 : X → ℝ≥0∞) (g • x)) :=
        (measurable_const.indicator hs).comp (measurable_const_smul g)
      rw [lintegral_tsum (fun g ↦ (hsm g).aemeasurable), ← hD.lintegral_eq_tsum'',
        lintegral_indicator_one hs]

/-- An orbit sum descended to a quotient with the fundamental-domain normalization is integrable
there and integrates to the integral of the original function. The descended function is only
required to agree with the orbit sum almost everywhere on the fundamental domain. -/
@[to_additive /-- An additive orbit sum descended to a quotient with the fundamental-domain
normalization is integrable there and integrates to the integral of the original function. -/]
theorem integral_quotient_eq_of_ae_eq_tsum [SFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Q : Type*} [MeasurableSpace Q] {ν : Measure Q} {π : X → Q}
    (hD : IsFundamentalDomain Γ D μ) (hπ : MeasurePreserving π (μ.restrict D) ν)
    {f : X → E} (hf : Integrable f μ) {F : Q → E} (hF : AEStronglyMeasurable F ν)
    (heq : F ∘ π =ᵐ[μ.restrict D] fun x ↦ ∑' g : Γ, f (g • x)) :
    Integrable F ν ∧ ∫ c, F c ∂ν = ∫ x, f x ∂μ := by
  obtain ⟨hi, hI⟩ := hD.measurePreserving_smul_prod_count.integral_tsum hf
  refine ⟨(hπ.integrable_comp hF).1 (hi.congr heq.symm), ?_⟩
  rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable (hπ.map_eq ▸ hF)]
  exact (integral_congr_ae heq).trans hI

end MeasureTheory.IsFundamentalDomain
