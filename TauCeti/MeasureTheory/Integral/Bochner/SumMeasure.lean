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
convolution by point masses on uncountable discrete groups, and a function vanishing off a finite
set integrates to its sum over that set (`MeasureTheory.integral_count_eq_sum`). On a finite
space, set integrals are finite sums of indicators (`MeasureTheory.setIntegral_count_eq_sum`).

For a function `(x, z) ↦ k z x` integrable for `m × count`, the inner integral over `z` is the sum
`∑' z, k z x` for almost every `x` (`MeasureTheory.integral_count_ae_eq_tsum_of_integrable_prod`),
so the sum is integrable (`MeasureTheory.integrable_tsum_of_integrable_prod_count`) and the
integral over the product is the integral of the sum
(`MeasureTheory.integral_prod_count_eq_integral_tsum`). Combining this with a measure-preserving
map `φ : X × Γ → Z` yields the general unfolding identity
`MeasureTheory.MeasurePreserving.integral_tsum`, its parameterized extension
`MeasureTheory.MeasurePreserving.integral_tsum_param` for an s-finite parameter space `(Y, m)`, and
its product-splitting scalar-multiplication corollary
`MeasureTheory.MeasurePreserving.integral_tsum_smul_of_prod`.

For a family of measures `ν k` on `X` and a finite set `s` of indices, a function on `ι × X` is
integrable for the measure `∑ k ∈ s, (ν k).map (Prod.mk k)` exactly when each slice over `s` is
`ν k`-integrable (`MeasureTheory.integrable_sum_map_prodMk_iff`), and, when every slice indexed by
`s` is integrable, its integral is the sum of the integrals of the slices
(`MeasureTheory.integral_sum_map_prodMk`).

## Provenance

`MeasureTheory.MeasurePreserving.integral_tsum`,
`MeasureTheory.MeasurePreserving.integral_tsum_param`, and
`MeasureTheory.MeasurePreserving.integral_tsum_smul_of_prod` are adapted from
`New.Exchange.integral_ideleClass_tsum` in `src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of
grh-lean (`https://github.com/lsernau/grh-lean`, Apache 2.0, Copyright 2026 Anthropic PBC),
generalized here to arbitrary measure-preserving maps `φ : X × Γ → Z`, arbitrary integrands
`f : Y × Z → E`, arbitrary s-finite parameter spaces `(Y, m)`, and `[RCLike 𝕜]`-scaled Banach
spaces.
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

/-- An integral against counting measure of a function vanishing off a finite set `s` is its sum
over `s`, as for `tsum_eq_sum`. No integrability or countability assumption is needed. -/
theorem integral_count_eq_sum [MeasurableSingletonClass α] {s : Finset α}
    (hf : ∀ b ∉ s, f b = 0) : ∫ b, f b ∂(Measure.count : Measure α) = ∑ b ∈ s, f b := by
  have hs : IntegrableOn f s Measure.count := (integrable_count_iff.2
    (summable_of_ne_finset_zero fun b hb ↦ by rw [hf b hb, norm_zero])).integrableOn
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := s) hf, setIntegral_finset s hs]
  simp

/-- On a finite space with measurable singletons, set integrals for counting measure are finite
sums. -/
theorem setIntegral_count_eq_sum [MeasurableSingletonClass α] [Fintype α] (f : α → E)
    (s : Set α) : ∫ x in s, f x ∂(Measure.count : Measure α) = ∑ x, s.indicator f x := by
  rw [← integral_indicator MeasurableSet.of_discrete, integral_count]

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

/-- **Unfolding a `tsum` along a measure-preserving map.** If `φ : X × Γ → Z` preserves
`μ.prod count` into `ζ` for a measurable space `Γ` with s-finite counting measure, then for any
integrable `f : Z → E`, the series `x ↦ ∑' γ : Γ, f (φ (x, γ))` is integrable on `(X, μ)` and
integrates to `∫ z, f z ∂ζ`. -/
theorem MeasurePreserving.integral_tsum
    {X Γ Z E : Type*} [MeasurableSpace X] [MeasurableSpace Γ] [MeasurableSpace Z]
    [SFinite (Measure.count : Measure Γ)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {ζ : Measure Z} [SFinite μ]
    {φ : X × Γ → Z} (hφ : MeasurePreserving φ (μ.prod Measure.count) ζ)
    {f : Z → E} (hf : Integrable f ζ) :
    Integrable (fun x : X ↦ ∑' γ : Γ, f (φ (x, γ))) μ ∧
      ∫ x : X, ∑' γ : Γ, f (φ (x, γ)) ∂μ = ∫ z : Z, f z ∂ζ := by
  have h_comp : Integrable (fun q : X × Γ ↦ f (φ (q.1, q.2))) (μ.prod Measure.count) :=
    hφ.integrable_comp_of_integrable hf
  refine ⟨integrable_tsum_of_integrable_prod_count
    (k := fun (γ : Γ) (x : X) ↦ f (φ (x, γ))) h_comp, ?_⟩
  rw [← integral_prod_count_eq_integral_tsum
    (k := fun (γ : Γ) (x : X) ↦ f (φ (x, γ))) h_comp,
    ← hφ.map_eq,
    integral_map hφ.measurable.aemeasurable (hφ.map_eq.symm ▸ hf.aestronglyMeasurable)]

/-- **Parameterized `tsum` unfolding.** If `φ : X × Γ → Z` preserves `μ.prod count` into `ζ` for a
measurable space `Γ` with s-finite counting measure, and `(Y, m)` is an s-finite parameter space,
then for any integrable `f : Y × Z → E`, the series `(x, y) ↦ ∑' γ : Γ, f (y, φ (x, γ))` is
integrable on `(X × Y, μ.prod m)` and integrates to `∫ q, f q ∂(m.prod ζ)`. -/
theorem MeasurePreserving.integral_tsum_param
    {X Y Γ Z E : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Γ]
    [MeasurableSpace Z] [SFinite (Measure.count : Measure Γ)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} {ζ : Measure Z} [SFinite μ]
    {φ : X × Γ → Z} (hφ : MeasurePreserving φ (μ.prod Measure.count) ζ)
    (m : Measure Y) [SFinite m] {f : Y × Z → E} (hf : Integrable f (m.prod ζ)) :
    Integrable (fun p : X × Y ↦ ∑' γ : Γ, f (p.2, φ (p.1, γ))) (μ.prod m) ∧
      ∫ p : X × Y, ∑' γ : Γ, f (p.2, φ (p.1, γ)) ∂(μ.prod m) = ∫ q : Y × Z, f q ∂(m.prod ζ) :=
  (hφ.prod_param m).integral_tsum hf

/-- **Parameterized `tsum` unfolding along a product splitting.** Corollary of
`MeasureTheory.MeasurePreserving.integral_tsum_param` for `ζ = ζ₁.prod ζ₂` and a factored integrand
`(y, (z₁, z₂)) ↦ H z₂ • F (y, z₁)` with integrable `F : Y × Z₁ → E` and `H : Z₂ → 𝕜`: the unfolded
series `(x, y) ↦ ∑' γ : Γ, H (φ (x, γ)).2 • F (y, (φ (x, γ)).1)` is integrable on
`(X × Y, μ.prod m)` and integrates to `(∫ z : Z₂, H z ∂ζ₂) • ∫ q : Y × Z₁, F q ∂(m.prod ζ₁)`. -/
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
  let e : Y × Z₁ × Z₂ ≃ᵐ Z₂ × Y × Z₁ :=
    MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm
  have he (q : Y × Z₁ × Z₂) : e q = (q.2.2, q.1, q.2.1) := by
    simp [e, MeasurableEquiv.prodComm, MeasurableEquiv.prodAssoc]
  have hre : MeasurePreserving e (m.prod (ζ₁.prod ζ₂)) (ζ₂.prod (m.prod ζ₁)) :=
    (Measure.measurePreserving_swap (μ := m.prod ζ₁) (ν := ζ₂)).comp
      (measurePreserving_prodAssoc m ζ₁ ζ₂).symm
  let g : Z₂ × Y × Z₁ → E := fun q ↦ H q.1 • F q.2
  have hfg : (fun q : Y × Z₁ × Z₂ ↦ H q.2.2 • F (q.1, q.2.1)) = g ∘ e := by
    ext q
    simp [g, he]
  have hf : Integrable (fun q : Y × Z₁ × Z₂ ↦ H q.2.2 • F (q.1, q.2.1))
      (m.prod (ζ₁.prod ζ₂)) := by
    rw [hfg]
    exact hre.integrable_comp_of_integrable (hH.smul_prod hF)
  obtain ⟨h₁, h₂⟩ := hφ.integral_tsum_param m hf
  refine ⟨h₁, h₂.trans ?_⟩
  rw [← integral_prod_smul, hfg]
  exact hre.integral_comp e.measurableEmbedding g

end Prod

section SumMap

variable {ι X : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [MeasurableSpace X]
  {s : Finset ι} {ν : ι → Measure X}

/-- A function on `ι × X` is integrable for `∑ k ∈ s, (ν k).map (Prod.mk k)`, the measure `ν k`
on each slice `{k} × X` with `k ∈ s`, exactly when each slice `x ↦ F (k, x)` with `k ∈ s` is
`ν k`-integrable. -/
theorem integrable_sum_map_prodMk_iff {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    [TopologicalSpace.PseudoMetrizableSpace ε] {F : ι × X → ε} :
    Integrable F (∑ k ∈ s, (ν k).map (Prod.mk k)) ↔
      ∀ k ∈ s, Integrable (fun x ↦ F (k, x)) (ν k) := by
  simp only [integrable_finsetSum_measure, (measurableEmbedding_prodMk_left _).integrable_map_iff,
    Function.comp_def]

omit [CompleteSpace E] in
/-- When every slice indexed by `s` is integrable, the integral for
`∑ k ∈ s, (ν k).map (Prod.mk k)`, the measure `ν k` on each slice `{k} × X` with `k ∈ s`, is the
sum over `k ∈ s` of the integrals of the slices. -/
theorem integral_sum_map_prodMk {F : ι × X → E}
    (hF : ∀ k ∈ s, Integrable (fun x ↦ F (k, x)) (ν k)) :
    ∫ z, F z ∂(∑ k ∈ s, (ν k).map (Prod.mk k)) = ∑ k ∈ s, ∫ x, F (k, x) ∂(ν k) := by
  rw [integral_finsetSum_measure fun k hk ↦
    ((measurableEmbedding_prodMk_left k).integrable_map_iff).2 (hF k hk)]
  exact Finset.sum_congr rfl fun k _ ↦ (measurableEmbedding_prodMk_left k).integral_map _

end SumMap

end MeasureTheory
