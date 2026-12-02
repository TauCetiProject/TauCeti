/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor.RelativeProduct
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Kernel versions and integrals of the relatively independent product

Let `π : X → Z` and `q : Y → Z` carry finite measures `μ` and `ν` to `ρ`. The relatively
independent product `relativeIndependentJoining π q μ ν = ∫ (μ_z.prod ν_z) dρ(z)` is defined
through the disintegrations `μ_z = factorDisintegration π μ z` and
`ν_z = factorDisintegration q ν z`. This file shows that it does not depend on the chosen
versions of the disintegrations: any kernels equal to them `ρ`-almost everywhere give the same
measure (`TauCeti.relativeIndependentJoining_eq_comp_of_ae_eq`), in particular any kernels
concentrated on the fibres that average back to `μ` and `ν`
(`TauCeti.relativeIndependentJoining_eq_comp_of_disintegration`).

It also proves the conditional-integral identity for bounded product observables: for bounded
measurable `f` on `X` and `g` on `Y`,

`∫ f(x) g(y) dλ = ∫ (∫ f dμ_z) (∫ g dν_z) dρ(z) = ∫ f(x) (∫ g dν_(π x)) dμ(x)`

(`TauCeti.integral_mul_relativeIndependentJoining`,
`TauCeti.integral_mul_relativeIndependentJoining_eq_integral`). The second form says that under
`λ`, the conditional expectation of `g(y)` given `x` is the fibre average of `g` over `π x`.

## Main results

* `TauCeti.relativeIndependentJoining_eq_comp_of_ae_eq`: independence of the kernel versions.
* `TauCeti.relativeIndependentJoining_eq_comp_of_disintegration`: any disintegrations of `μ` and
  `ν` over `ρ` give the relatively independent product.
* `TauCeti.integral_mul_relativeIndependentJoining`: integrals of bounded product observables
  are averages over `ρ` of products of fibre averages.
* `TauCeti.integral_mul_relativeIndependentJoining_eq_integral`: the same integral as an integral
  against `μ`.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory

variable {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν] {ρ : Measure Z}
  {π : X → Z} {q : Y → Z}

/-- **Independence of kernel versions.** If `π` carries `μ` to `ρ` and the kernels `κ` and `η`
agree `ρ`-almost everywhere with the disintegrations of `μ` over `π` and of `ν` over `q`, then the
relatively independent product is `∫ (κ z).prod (η z) dρ(z)`. -/
theorem relativeIndependentJoining_eq_comp_of_ae_eq (hπ : MeasurePreserving π μ ρ)
    {κ : Kernel Z X} {η : Kernel Z Y} [IsSFiniteKernel κ] [IsSFiniteKernel η]
    (hκ : κ =ᵐ[ρ] factorDisintegration π μ) (hη : η =ᵐ[ρ] factorDisintegration q ν) :
    relativeIndependentJoining π q μ ν = (κ ×ₖ η) ∘ₘ ρ := by
  rw [relativeIndependentJoining_eq_comp hπ]
  refine Measure.comp_congr ?_
  filter_upwards [hκ, hη] with z h₁ h₂
  rw [Kernel.prod_apply, Kernel.prod_apply, h₁, h₂]

/-- **Any disintegrations give the relatively independent product.** If `π` and `q` carry `μ` and
`ν` to `ρ`, and finite kernels `κ` and `η` are concentrated on the fibres of `π` and `q` and
average back to `μ` and `ν`, then the relatively independent product is
`∫ (κ z).prod (η z) dρ(z)`. -/
theorem relativeIndependentJoining_eq_comp_of_disintegration [MeasurableEq Z]
    (hπ : MeasurePreserving π μ ρ) (hq : MeasurePreserving q ν ρ) {κ : Kernel Z X}
    {η : Kernel Z Y} [IsFiniteKernel κ] [IsFiniteKernel η]
    (hκfib : ∀ᵐ z ∂ρ, ∀ᵐ x ∂κ z, π x = z) (hκ : κ ∘ₘ ρ = μ)
    (hηfib : ∀ᵐ z ∂ρ, ∀ᵐ y ∂η z, q y = z) (hη : η ∘ₘ ρ = ν) :
    relativeIndependentJoining π q μ ν = (κ ×ₖ η) ∘ₘ ρ :=
  relativeIndependentJoining_eq_comp_of_ae_eq hπ (ae_eq_factorDisintegration hπ hκfib hκ)
    (ae_eq_factorDisintegration hq hηfib hη)

/-- The integral of a bounded measurable function against the composition of a finite measure
with a finite kernel is the average of its integrals against the kernel. -/
private theorem integral_comp_of_norm_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} [IsFiniteMeasure m] {ξ : Kernel α β} [IsFiniteKernel ξ] {F : β → ℝ}
    (hF : Measurable F) {C : ℝ} (hC : ∀ b, ‖F b‖ ≤ C) :
    ∫ b, F b ∂(ξ ∘ₘ m) = ∫ a, ∫ b, F b ∂ξ a ∂m := by
  have hint : Integrable (fun p : α × β ↦ F p.2) (m ⊗ₘ ξ) :=
    Integrable.of_bound (hF.comp measurable_snd).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ hC p.2)
  rw [← Measure.snd_compProd, Measure.snd, integral_map measurable_snd.aemeasurable
    hF.aestronglyMeasurable, Measure.integral_compProd hint]

/-- **The conditional-integral identity.** If `π` carries `μ` to `ρ`, then for bounded measurable
`f` on `X` and `g` on `Y`, the integral of `f(x) g(y)` against the relatively independent product
is `∫ (∫ f dμ_z) (∫ g dν_z) dρ(z)`, where `μ_z` and `ν_z` are the disintegrations of `μ` over `π`
and of `ν` over `q`. -/
theorem integral_mul_relativeIndependentJoining (hπ : MeasurePreserving π μ ρ) {f : X → ℝ}
    {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g) {C D : ℝ} (hfC : ∀ x, ‖f x‖ ≤ C)
    (hgD : ∀ y, ‖g y‖ ≤ D) :
    ∫ p, f p.1 * g p.2 ∂relativeIndependentJoining π q μ ν =
      ∫ z, (∫ x, f x ∂factorDisintegration π μ z) * (∫ y, g y ∂factorDisintegration q ν z) ∂ρ := by
  have : IsFiniteMeasure ρ := by
    rw [← hπ.map_eq]
    infer_instance
  rw [relativeIndependentJoining_eq_comp hπ,
    integral_comp_of_norm_le (F := fun p : X × Y ↦ f p.1 * g p.2) (C := C * D)
      ((hf.comp measurable_fst).mul (hg.comp measurable_snd)) fun p ↦ ?_]
  · refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only
    rw [Kernel.prod_apply]
    exact integral_prod_mul f g
  · rw [norm_mul]
    exact mul_le_mul (hfC _) (hgD _) (norm_nonneg _) ((norm_nonneg _).trans (hfC p.1))

/-- **The conditional-integral identity, integrated against `μ`.** If `π` carries `μ` to `ρ`, then
for bounded measurable `f` on `X` and `g` on `Y`, the integral of `f(x) g(y)` against the
relatively independent product is `∫ f(x) (∫ g dν_(π x)) dμ(x)`, where `ν_z` is the disintegration
of `ν` over `q`. -/
theorem integral_mul_relativeIndependentJoining_eq_integral (hπ : MeasurePreserving π μ ρ)
    {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g) {C D : ℝ}
    (hfC : ∀ x, ‖f x‖ ≤ C) (hgD : ∀ y, ‖g y‖ ≤ D) :
    ∫ p, f p.1 * g p.2 ∂relativeIndependentJoining π q μ ν =
      ∫ x, f x * ∫ y, g y ∂factorDisintegration q ν (π x) ∂μ := by
  have : IsFiniteMeasure ρ := by
    rw [← hπ.map_eq]
    infer_instance
  set G : Z → ℝ := fun z ↦ ∫ y, g y ∂factorDisintegration q ν z
  have hG : Measurable G := (hg.stronglyMeasurable.integral_kernel).measurable
  have hGD (z : Z) : ‖G z‖ ≤ D := by
    have := norm_integral_le_of_norm_le_const (μ := factorDisintegration q ν z)
      (ae_of_all _ hgD)
    rwa [probReal_univ, mul_one] at this
  have hFm : Measurable fun p : Z × X ↦ f p.2 * G p.1 :=
    (hf.comp measurable_snd).mul (hG.comp measurable_fst)
  have hint : Integrable (fun p : Z × X ↦ f p.2 * G p.1) (ρ ⊗ₘ factorDisintegration π μ) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable (C * D) (ae_of_all _ fun p ↦ ?_)
    rw [norm_mul]
    exact mul_le_mul (hfC _) (hGD _) (norm_nonneg _) ((norm_nonneg _).trans (hfC p.2))
  have hmeas : Measurable fun x : X ↦ (π x, x) := hπ.measurable.prodMk measurable_id
  rw [integral_mul_relativeIndependentJoining hπ hf hg hfC hgD]
  simp_rw [← integral_mul_const]
  rw [← Measure.integral_compProd hint, compProd_factorDisintegration hπ,
    integral_map hmeas.aemeasurable hFm.aestronglyMeasurable]

end TauCeti
