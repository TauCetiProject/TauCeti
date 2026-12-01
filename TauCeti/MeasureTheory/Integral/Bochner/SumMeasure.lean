/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Count
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Bochner integrals with respect to counting measure

Mathlib's `Mathlib.MeasureTheory.Integral.Bochner.SumMeasure` evaluates Bochner integrals against
`Measure.count` only on finite types (`MeasureTheory.integral_count`) and against general measures
only on countable spaces with measurable singletons (`MeasureTheory.integral_countable`).

This file provides `MeasureTheory.hasSum_integral_count` and `MeasureTheory.integral_count_eq_tsum`
for any `Measure.count`-integrable Banach-space-valued function on an arbitrary measurable space,
with no countability or `MeasurableSingletonClass` assumption (used for counting-measure `L²`
Parseval identities and uncountable discrete group von Neumann algebras). A function vanishing off
a point integrates to its value there (`MeasureTheory.integral_count_eq_single`), as needed for
convolution by point masses on uncountable discrete groups.

For a function `(x, z) ↦ k z x` integrable for `m × count`, the inner integral over `z` is the sum
`∑' z, k z x` for almost every `x` (`MeasureTheory.integral_count_ae_eq_tsum_of_integrable_prod`),
so the sum is integrable (`MeasureTheory.integrable_tsum_of_integrable_prod_count`) and the
integral over the product is the integral of the sum
(`MeasureTheory.integral_prod_count_eq_integral_tsum`). Combining this with a measure-preserving
product splitting `φ : X × Γ → Z₁ × Z₂` and an s-finite parameter space `(Y, m)` yields the
parameterized unfolding identity `MeasureTheory.MeasurePreserving.integral_tsum_smul_of_prod`.

## Provenance

`MeasureTheory.MeasurePreserving.integral_tsum_smul_of_prod` is adapted from
`New.Exchange.integral_ideleClass_tsum` in `src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of
grh-lean (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026 Anthropic PBC),
generalized here to arbitrary measure-preserving product splittings, arbitrary s-finite parameter
spaces, and `[RCLike 𝕜]`-scaled Banach spaces.
-/

public section

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {f : α → E}

/-- If `f` is integrable with respect to `Measure.count`, then `f` is unconditionally summable with
sum `∫ a, f a ∂Measure.count`. No countability or `MeasurableSingletonClass` assumption on `α` is
required. -/
theorem hasSum_integral_count (hf : Integrable f (Measure.count : Measure α)) :
    HasSum f (∫ a, f a ∂(Measure.count : Measure α)) := by
  have hmk : f = hf.aestronglyMeasurable.mk f :=
    funext (Measure.ae_count_iff.1 hf.aestronglyMeasurable.ae_eq_mk)
  have hsm : StronglyMeasurable f := by
    rw [hmk]
    exact hf.aestronglyMeasurable.stronglyMeasurable_mk
  rw [Measure.count] at hf ⊢
  exact (hasSum_integral_measure hf).congr_fun fun a => (integral_dirac' _ a hsm).symm

/-- The Bochner integral of a `Measure.count`-integrable function equals its `tsum`, with no
countability or `MeasurableSingletonClass` assumption on `α`. -/
theorem integral_count_eq_tsum (hf : Integrable f (Measure.count : Measure α)) :
    ∫ a, f a ∂(Measure.count : Measure α) = ∑' a, f a :=
  (hasSum_integral_count hf).tsum_eq.symm

/-- An integral against counting measure of a function vanishing off a point `a` is its value at
`a`, as for `tsum_eq_single`. No integrability or countability assumption is needed. -/
theorem integral_count_eq_single [MeasurableSingletonClass α] (a : α)
    (hf : ∀ b, b ≠ a → f b = 0) : ∫ b, f b ∂(Measure.count : Measure α) = f a := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := {a}) hf, integral_singleton]
  simp

section Prod

variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {m : Measure X}
  [SFinite (Measure.count : Measure Z)] {k : Z → X → E}

/-- For `(x, z) ↦ k z x` integrable for `m × count`, the integral of `z ↦ k z x` for counting
measure is the sum `∑' z, k z x` for `m`-almost every `x`. -/
theorem integral_count_ae_eq_tsum_of_integrable_prod
    (h_int : Integrable (fun p : X × Z ↦ k p.2 p.1) (m.prod Measure.count)) :
    (fun x ↦ ∫ z, k z x ∂Measure.count) =ᵐ[m] fun x ↦ ∑' z, k z x := by
  filter_upwards [((integrable_prod_iff h_int.aestronglyMeasurable).mp h_int).1] with x hx
    using integral_count_eq_tsum hx

/-- For `(x, z) ↦ k z x` integrable for `m × count`, the sum `x ↦ ∑' z, k z x` is
`m`-integrable. -/
theorem integrable_tsum_of_integrable_prod_count
    (h_int : Integrable (fun p : X × Z ↦ k p.2 p.1) (m.prod Measure.count)) :
    Integrable (fun x ↦ ∑' z, k z x) m :=
  h_int.integral_prod_left.congr (integral_count_ae_eq_tsum_of_integrable_prod h_int)

/-- For `(x, z) ↦ k z x` integrable for `m × count`, its integral is the integral of
`x ↦ ∑' z, k z x`. -/
theorem integral_prod_count_eq_integral_tsum [SFinite m]
    (h_int : Integrable (fun p : X × Z ↦ k p.2 p.1) (m.prod Measure.count)) :
    ∫ p : X × Z, k p.2 p.1 ∂m.prod Measure.count = ∫ x, ∑' z, k z x ∂m := by
  rw [integral_prod _ h_int]
  exact integral_congr_ae (integral_count_ae_eq_tsum_of_integrable_prod h_int)

/-- **Parameterized `tsum` unfolding along a product splitting.** If
`φ : X × Γ → Z₁ × Z₂` preserves `μ.prod count` into `ζ₁.prod ζ₂` for a measurable space `Γ` with
s-finite counting measure, and `(Y, m)` is an s-finite parameter space, then for integrable
`F : Y × Z₁ → E` and `H : Z₂ → 𝕜`, the series
`(x, y) ↦ ∑' γ : Γ, H (φ (x, γ)).2 • F (y, (φ (x, γ)).1)` is integrable on `(X × Y, μ.prod m)`
and its integral equals `(∫ z, H z ∂ζ₂) • ∫ q, F q ∂(m.prod ζ₁)`. -/
theorem MeasurePreserving.integral_tsum_smul_of_prod
    {X Y Γ Z₁ Z₂ 𝕜 E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Γ]
    [MeasurableSpace Z₁] [MeasurableSpace Z₂] [SFinite (Measure.count : Measure Γ)]
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E] [CompleteSpace E]
    {μ : Measure X} {ζ₁ : Measure Z₁} {ζ₂ : Measure Z₂}
    [SFinite μ] [SFinite ζ₁] [SFinite ζ₂]
    {φ : X × Γ → Z₁ × Z₂} (hφ : MeasurePreserving φ (μ.prod Measure.count) (ζ₁.prod ζ₂))
    (m : Measure Y) [SFinite m] {F : Y × Z₁ → E} {H : Z₂ → 𝕜}
    (hF : Integrable F (m.prod ζ₁)) (hH : Integrable H ζ₂) :
    Integrable (fun p : X × Y ↦ ∑' γ : Γ, H (φ (p.1, γ)).2 • F (p.2, (φ (p.1, γ)).1))
        (μ.prod m) ∧
      ∫ p : X × Y, ∑' γ : Γ, H (φ (p.1, γ)).2 • F (p.2, (φ (p.1, γ)).1) ∂(μ.prod m) =
        (∫ z : Z₂, H z ∂ζ₂) • ∫ q : Y × Z₁, F q ∂(m.prod ζ₁) := by
  let T : (X × Y) × Γ → (Y × Z₁) × Z₂ :=
    fun p ↦ ((p.1.2, (φ (p.1.1, p.2)).1), (φ (p.1.1, p.2)).2)
  have hT : MeasurePreserving T ((μ.prod m).prod Measure.count) ((m.prod ζ₁).prod ζ₂) :=
    hφ.prod_param m
  have hFH : Integrable (fun q : (Y × Z₁) × Z₂ ↦ H q.2 • F q.1) ((m.prod ζ₁).prod ζ₂) :=
    (Measure.measurePreserving_swap (μ := m.prod ζ₁)).integrable_comp_of_integrable
      (hH.smul_prod hF)
  have h_comp : Integrable (fun q : (X × Y) × Γ ↦ H (T q).2 • F (T q).1)
      ((μ.prod m).prod Measure.count) :=
    hT.integrable_comp_of_integrable hFH
  refine ⟨integrable_tsum_of_integrable_prod_count
    (k := fun (γ : Γ) (p : X × Y) ↦ H (T (p, γ)).2 • F (T (p, γ)).1) h_comp, ?_⟩
  calc ∫ p : X × Y, ∑' γ : Γ, H (φ (p.1, γ)).2 • F (p.2, (φ (p.1, γ)).1) ∂(μ.prod m)
      = ∫ q : (X × Y) × Γ, H (T q).2 • F (T q).1 ∂((μ.prod m).prod Measure.count) :=
        (integral_prod_count_eq_integral_tsum
          (k := fun (γ : Γ) (p : X × Y) ↦ H (T (p, γ)).2 • F (T (p, γ)).1) h_comp).symm
    _ = ∫ q : (Y × Z₁) × Z₂, H q.2 • F q.1 ∂((m.prod ζ₁).prod ζ₂) := by
        rw [← hT.map_eq,
          integral_map hT.measurable.aemeasurable (hT.map_eq.symm ▸ hFH.aestronglyMeasurable)]
    _ = (∫ z : Z₂, H z ∂ζ₂) • ∫ q : Y × Z₁, F q ∂(m.prod ζ₁) := by
        rw [integral_prod_symm _ hFH]
        simp only [integral_smul, integral_smul_const]

end Prod

end MeasureTheory
