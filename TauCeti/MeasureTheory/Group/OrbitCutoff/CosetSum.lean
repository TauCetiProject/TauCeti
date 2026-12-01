/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import TauCeti.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Unfolding a group sum into coset periods

Let `Λ` be a subgroup of a countable group `Γ`, acting on a measure space `X`. A family `k`
with `k (γδ) x = k γ (δ • x)` for `δ ∈ Λ` can be summed over `Γ` and integrated over `Λ \ X`,
or integrated over `X` and summed over the left cosets `γΛ`. The Bochner version uses an
absolute-integrability condition on the unfolded terms. Any choice of representatives works,
so the representative of the distinguished coset in a Poincaré series can be `1`.

This is the discrete coset-unfolding step in `New.Space.tsum_eq_tsum_cosets` in
[lsernau/grh-lean][source]. Here the proof uses the orbit-cutoff formulation of Weil integration.

[source]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelPoincarePeriod.lean
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace Subgroup

variable {Γ X : Type*} [Group Γ] [Countable Γ] (Λ : Subgroup Γ) [MeasurableSpace Λ]
  [MeasurableSingletonClass Λ] [MeasurableSpace X] [MulAction Λ X] [MeasurableConstSMul Λ X]
  {μ : Measure X} [SFinite μ] [SMulInvariantMeasure Λ X μ]
  [HasOrbitCutoff (count : Measure Λ) X]

/-- The nonnegative integral of a covariant group sum on `Λ \ X` unfolds to a sum of
integrals over `X`, one for each coset `γΛ`. -/
theorem lintegral_cutoffMeasure_tsum_cosets {r : Γ ⧸ Λ → Γ}
    (hr : Function.RightInverse r QuotientGroup.mk) {k : Γ → X → ℝ≥0∞}
    (hk : ∀ γ, Measurable (k γ)) (hcov : ∀ γ (δ : Λ) x, k (γ * δ) x = k γ (δ • x)) :
    ∫⁻ x, ∑' γ, k γ x ∂(count : Measure Λ).cutoffMeasure μ =
      ∑' c : Γ ⧸ Λ, ∫⁻ x, k (r c) x ∂μ := by
  have hmk (c : Γ ⧸ Λ) (δ : Λ) : QuotientGroup.mk (r c * δ) = c :=
    (QuotientGroup.mk_mul_of_mem (r c) δ.property).trans (hr c)
  let e : (Γ ⧸ Λ) × Λ ≃ Γ := Equiv.ofBijective (fun p ↦ r p.1 * p.2) (by
    constructor
    · rintro ⟨c, δ⟩ ⟨c', δ'⟩ h
      have hc : c = c' := (hmk c δ).symm.trans ((congrArg QuotientGroup.mk h).trans (hmk c' δ'))
      subst c'
      exact congrArg (Prod.mk c) (Subtype.ext (mul_left_cancel h))
    · intro γ
      let c : Γ ⧸ Λ := QuotientGroup.mk γ
      have hm : (r c)⁻¹ * γ ∈ Λ := QuotientGroup.eq.mp (hr c)
      exact ⟨(c, ⟨_, hm⟩), mul_inv_cancel_left _ _⟩)
  have hsum (x : X) : ∑' γ, k γ x = ∑' c : Γ ⧸ Λ, ∑' δ : Λ, k (r c) (δ • x) := by
    rw [← e.tsum_eq, tsum_prod']
    exact tsum_congr fun c ↦ tsum_congr fun δ ↦ hcov (r c) δ x
  have hδ (c : Γ ⧸ Λ) : Measurable fun x ↦ ∑' δ : Λ, k (r c) (δ • x) :=
    Measurable.tsum fun δ ↦ (hk (r c)).comp (measurable_const_smul δ)
  let : MeasurableInv Λ := ⟨measurable_of_countable _⟩
  let : MeasurableSMul₂ Λ X :=
    ⟨measurable_from_prod_countable_right measurable_const_smul⟩
  simp_rw [hsum]
  rw [lintegral_tsum fun c ↦ (hδ c).aemeasurable]
  refine tsum_congr fun c ↦ ?_
  simp_rw [← lintegral_count]
  exact lintegral_cutoffMeasure_lintegral (hk (r c))

/-- The absolute-integrability bound on the unfolded coset terms makes the original
sum integrable on `Λ \ X`. The integrals for the cosets sum unconditionally to this period. -/
theorem integral_cutoffMeasure_tsum_cosets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r : Γ ⧸ Λ → Γ} (hr : Function.RightInverse r QuotientGroup.mk)
    {k : Γ → X → E} (hk : ∀ γ, StronglyMeasurable (k γ))
    (hcov : ∀ γ (δ : Λ) x, k (γ * δ) x = k γ (δ • x))
    (hfin : (∑' c : Γ ⧸ Λ, ∫⁻ x, ‖k (r c) x‖ₑ ∂μ) < ∞) :
    Integrable (fun x ↦ ∑' γ, k γ x) ((count : Measure Λ).cutoffMeasure μ) ∧
      HasSum (fun c : Γ ⧸ Λ ↦ ∫ x, k (r c) x ∂μ)
        (∫ x, ∑' γ, k γ x ∂(count : Measure Λ).cutoffMeasure μ) := by
  let : MeasurableSpace Γ := ⊤
  let : MeasurableSpace (Γ ⧸ Λ) := ⊤
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let m := (count : Measure Λ).cutoffMeasure μ
  let K (p : X × Γ) := k p.2 p.1
  let L (p : X × (Γ ⧸ Λ)) := k (r p.2) p.1
  have hK : StronglyMeasurable K :=
    (stronglyMeasurable_uncurry_of_countable hk).comp_measurable measurable_swap
  have hL : StronglyMeasurable L :=
    (stronglyMeasurable_uncurry_of_countable fun c ↦ hk (r c)).comp_measurable measurable_swap
  -- Test against nonnegative functions to compare the two laws, including the norm integrals.
  have hLaw : ProbabilityTheory.IdentDistrib K L (m.prod count) (μ.prod count) := by
    refine ⟨hK.measurable.aemeasurable, hL.measurable.aemeasurable, ?_⟩
    refine ext_of_lintegral _ fun f hf ↦ ?_
    rw [lintegral_map hf hK.measurable, lintegral_map hf hL.measurable,
      lintegral_prod (fun p ↦ f (K p)) (hf.comp hK.measurable).aemeasurable,
      lintegral_prod_symm (fun p ↦ f (L p)) (hf.comp hL.measurable).aemeasurable]
    simp only [lintegral_count]
    exact Λ.lintegral_cutoffMeasure_tsum_cosets hr (fun γ ↦ hf.comp (hk γ).measurable)
      (fun γ δ x ↦ congrArg f (hcov γ δ x))
  have hLi : Integrable L (μ.prod count) := by
    refine ⟨hL.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      lintegral_prod_symm (fun p ↦ ‖L p‖ₑ) hL.measurable.eNorm.aemeasurable, lintegral_count]
    exact hfin
  have hKi := hLaw.integrable_iff.mpr hLi
  refine ⟨integrable_tsum_of_integrable_prod_count (k := k) hKi, ?_⟩
  have hs := hasSum_integral_count hLi.integral_prod_right
  rwa [← integral_prod_symm _ hLi, ← hLaw.integral_eq,
    integral_prod_count_eq_integral_tsum (k := k) hKi] at hs

end Subgroup
