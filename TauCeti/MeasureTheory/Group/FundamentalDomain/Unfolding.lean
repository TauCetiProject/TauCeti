/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Unfolding discrete orbit sums

For a countable measure-preserving action, the action map sends the product of the measure on a
fundamental domain and counting measure to the original measure. This gives Weil's integration
formula on the measured orbit quotient, with the quotient measure induced by the fundamental
domain. In particular, one can unfold a theta sum on the idele class group as in Tate's thesis,
*Fourier analysis in number fields and Hecke's zeta-functions*, §4.

Let a countable group `G` act measurably on `α`, preserving a measure `μ`, and let `s` be a
fundamental domain for this action. For an integrable function `f` on `α`, the integral of `f` is
the integral over `s` of its orbit sum:

`∫ x, f x ∂μ = ∫ x in s, ∑' g, f (g • x) ∂μ`.

Read from right to left, this is the *unfolding trick*: the integral over the quotient `G \ α`,
computed on the fundamental domain `s`, of a periodized function `∑' g, f (g • x)` is the integral
of `f` over the whole space. Mathlib's `MeasureTheory.IsFundamentalDomain.integral_eq_tsum''`
writes the left side as the sum of the integrals of the translates over `s`; the orbit sum is
moved inside the integral using absolute summability, which is the integrability of `f`.

## Main results

* `MeasureTheory.IsFundamentalDomain.measurePreserving_smul_prod_count`: the action map sends the
  restricted measure times counting measure to the original measure.
* `MeasureTheory.IsFundamentalDomain.integral_quotient_eq_of_ae_eq_tsum`: Weil's integration
  formula on the measured orbit quotient.
* `MeasureTheory.IsFundamentalDomain.integral_eq_setIntegral_tsum`: the integral of an integrable
  function is the integral over a fundamental domain of its orbit sum.

## References

* The argument for `integral_eq_setIntegral_tsum` is that of Mathlib's
  `QuotientGroup.integral_eq_integral_automorphize`, for the quotient of a group by a subgroup,
  stated here for a fundamental domain of any measurable action.
-/

public section

open MeasureTheory Measure
open scoped ENNReal Pointwise

namespace MeasureTheory.IsFundamentalDomain

section Prod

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

end Prod

section Unfolding

variable {G α E : Type*} [Group G] [MulAction G α] [MeasurableSpace α] [Countable G]
  [MeasurableConstSMul G α] [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set α} {μ : Measure α}
  [SMulInvariantMeasure G α μ]

/-- **Unfolding.** For a fundamental domain `s` of a countable group `G` and an integrable
function `f`, the integral of `f` is the integral over `s` of the orbit sum
`x ↦ ∑' g, f (g • x)`. -/
@[to_additive /-- **Unfolding.** For a fundamental domain `s` of a countable additive group `G`
and an integrable function `f`, the integral of `f` is the integral over `s` of the orbit sum
`x ↦ ∑' g, f (g +ᵥ x)`. -/]
theorem integral_eq_setIntegral_tsum (hs : IsFundamentalDomain G s μ) {f : α → E}
    (hf : Integrable f μ) : ∫ x, f x ∂μ = ∫ x in s, ∑' g : G, f (g • x) ∂μ := by
  rw [hs.integral_eq_tsum'' f hf, integral_tsum (f := fun g x ↦ f (g • x)) fun g ↦
    (hf.1.comp_quasiMeasurePreserving (measurePreserving_smul g μ).quasiMeasurePreserving).restrict]
  rw [← hs.lintegral_eq_tsum'' fun x ↦ ‖f x‖ₑ]
  exact hf.2.ne

end Unfolding

end MeasureTheory.IsFundamentalDomain
