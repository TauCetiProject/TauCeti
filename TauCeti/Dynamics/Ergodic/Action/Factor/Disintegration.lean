/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Invariance
public import TauCeti.Dynamics.Ergodic.Action.Factor

import TauCeti.Probability.Kernel.CondDistrib
import TauCeti.Probability.Kernel.Disintegration.Map

/-!
# Disintegration of a measure over a factor

Let `π : X → Z` be a measurable map from a standard Borel space carrying a finite measure `μ`.
The *factor disintegration* `TauCeti.factorDisintegration π μ : Kernel Z X` is Mathlib's
conditional distribution `condDistrib id π μ` of the identity given `π`, so that
`μ = ∫ μ_z d(μ.map π)(z)` with `μ_z = factorDisintegration π μ z`. The kernel is concentrated on
the fibres of `π` (`π x = z` for `μ_z`-almost every `x`, for almost every `z`), and it is the
unique such kernel averaging to `μ`, up to null sets of the base.

For a measure-preserving action of a group `G` and a factor map `π` of actions onto `(Z, ρ)`, the
uniqueness of the disintegration and the group inverse give equivariance: for every `g`,
`(g • ·)_* μ_z = μ_(g • z)` for `ρ`-almost every `z`. These are the inputs of the relatively
independent product of two systems over a common factor.

## Main definitions

* `TauCeti.factorDisintegration π μ`: the disintegration of `μ` over `π`.

## Main results

* `Measurable.invariant_factorDisintegration_comap` shows that a sample from the
  disintegration at the observed label has the original law.
* `Measurable.ae_ae_factorDisintegration_comap_eq` shows that the kernel has the same
  row at the original point and at that sample almost surely.
* `TauCeti.compProd_factorDisintegration`: `ρ ⊗ₘ factorDisintegration π μ` is the law of
  `x ↦ (π x, x)` under `μ`, where `ρ` is the law of `π`.
* `TauCeti.factorDisintegration_comp`: averaging the disintegration over `ρ` returns `μ`.
* `TauCeti.ae_ae_factorDisintegration`: the disintegration is concentrated on the fibres.
* `TauCeti.ae_eq_factorDisintegration`: uniqueness among finite kernels concentrated on the fibres
  and averaging to `μ`.
* `TauCeti.factorDisintegration_map_ae_eq`: disintegrations are transported along maps over the
  base.
* `TauCeti.factorDisintegration_id_ae_eq`, `TauCeti.factorDisintegration_const_apply`: over the
  identity factor the fibre measures are Dirac masses, and over a one-point factor the fibre
  measure is `μ`.
* `TauCeti.IsFactorMapSMul.ae_map_smul_factorDisintegration`: equivariance of the disintegration
  under a measure-preserving group action.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory

variable {X Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Z] {μ : Measure X} [IsFiniteMeasure μ] {ρ : Measure Z} {π : X → Z}

/-- The **disintegration of `μ` over the factor `π`**: the conditional distribution of a point
of `X` given its image under `π`, Mathlib's `condDistrib id π μ`. -/
noncomputable def factorDisintegration (π : X → Z) (μ : Measure X) [IsFiniteMeasure μ] :
    Kernel Z X :=
  condDistrib id π μ

theorem factorDisintegration_def (π : X → Z) (μ : Measure X) [IsFiniteMeasure μ] :
    factorDisintegration π μ = condDistrib id π μ :=
  (rfl)

instance isMarkovKernel_factorDisintegration (π : X → Z) (μ : Measure X) [IsFiniteMeasure μ] :
    IsMarkovKernel (factorDisintegration π μ) := by
  rw [factorDisintegration_def]
  infer_instance

/-- **Disintegration.** If `π` carries `μ` to `ρ`, then `ρ ⊗ₘ factorDisintegration π μ` is the law
of `x ↦ (π x, x)` under `μ`. -/
theorem compProd_factorDisintegration (hπ : MeasurePreserving π μ ρ) :
    ρ ⊗ₘ factorDisintegration π μ = μ.map fun x ↦ (π x, x) := by
  rw [← hπ.map_eq, factorDisintegration_def]
  exact compProd_map_condDistrib hπ.measurable.aemeasurable aemeasurable_id

/-- **Averaging the disintegration.** If `π` carries `μ` to `ρ`, then averaging the fibre measures
`factorDisintegration π μ z` over `ρ` returns `μ`. -/
theorem factorDisintegration_comp (hπ : MeasurePreserving π μ ρ) :
    factorDisintegration π μ ∘ₘ ρ = μ := by
  rw [← hπ.map_eq, factorDisintegration_def,
    condDistrib_comp_map hπ.measurable.aemeasurable aemeasurable_id, Measure.map_id]

/-- Over the identity factor, the fibre measure over `x` is the Dirac mass at `x`, for `μ`-almost
every `x`. -/
theorem factorDisintegration_id_ae_eq :
    factorDisintegration (id : X → X) μ =ᵐ[μ] Kernel.id := by
  simpa [factorDisintegration_def] using condDistrib_self (μ := μ) aemeasurable_id

/-- Over a one-point factor, the fibre measure is the probability measure `μ` itself. -/
theorem factorDisintegration_const_apply [MeasurableSingletonClass Z] [IsProbabilityMeasure μ]
    (c : Z) : factorDisintegration (fun _ : X ↦ c) μ c = μ := by
  rw [factorDisintegration_def, condDistrib_const_right_apply aemeasurable_id c]
  simp

/-- **Transport of disintegrations.** If `e` is a measurable map over the base, `π' ∘ e = π`, and
`π` carries `μ` to `ρ`, then the disintegration of `μ.map e` over `π'` is, `ρ`-almost everywhere,
the image under `e` of the disintegration of `μ` over `π`. -/
theorem factorDisintegration_map_ae_eq {X' : Type*} [MeasurableSpace X'] [StandardBorelSpace X']
    [Nonempty X'] {π' : X' → Z} (hπ : MeasurePreserving π μ ρ) {e : X → X'}
    (he : Measurable e) (hπ' : Measurable π') (hcomp : π' ∘ e = π) :
    factorDisintegration π' (μ.map e) =ᵐ[ρ] (factorDisintegration π μ).map e := by
  rw [factorDisintegration_def, factorDisintegration_def, ← hπ.map_eq, ← hcomp]
  exact (condDistrib_map hπ'.aemeasurable aemeasurable_id he.aemeasurable).trans
    (condDistrib_comp (hπ'.comp he).aemeasurable aemeasurable_id he)

/-- Sampling a point with the observed label preserves the measure. -/
theorem _root_.Measurable.invariant_factorDisintegration_comap (hπ : Measurable π)
    (μ : Measure X) [IsFiniteMeasure μ] : ((factorDisintegration π μ).comap π hπ).Invariant μ := by
  have h : MeasurePreserving π μ (μ.map π) := ⟨hπ, rfl⟩
  have he : (μ.map π).bind (factorDisintegration π μ) = μ := factorDisintegration_comp h
  rw [Measure.bind_map hπ.aemeasurable (factorDisintegration π μ).measurable.aemeasurable] at he
  rw [Kernel.Invariant, Kernel.coe_comap, Function.comp_def]
  exact he

variable [MeasurableEq Z]

/-- **Concentration on the fibres.** If `π` carries `μ` to `ρ`, then for `ρ`-almost every `z`, the
fibre measure `factorDisintegration π μ z` is concentrated on the fibre `π ⁻¹' {z}`. -/
theorem ae_ae_factorDisintegration (hπ : MeasurePreserving π μ ρ) :
    ∀ᵐ z ∂ρ, ∀ᵐ x ∂factorDisintegration π μ z, π x = z := by
  have := hπ.sfinite
  exact ae_ae_of_map_prodMk_eq_compProd hπ.measurable (compProd_factorDisintegration hπ).symm

/-- The conditional kernel has the same row at the original point and a conditional
sample almost surely. -/
theorem _root_.Measurable.ae_ae_factorDisintegration_comap_eq (hπ : Measurable π)
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂(factorDisintegration π μ).comap π hπ x,
      (factorDisintegration π μ).comap π hπ y = (factorDisintegration π μ).comap π hπ x := by
  have h : MeasurePreserving π μ (μ.map π) := ⟨hπ, rfl⟩
  simp only [Kernel.comap_apply]
  filter_upwards [ae_of_ae_map hπ.aemeasurable (ae_ae_factorDisintegration h)] with x hx
  filter_upwards [hx] with y hy using congrArg (factorDisintegration π μ) hy

/-- **Uniqueness of the disintegration.** If `π` carries `μ` to `ρ` and a finite kernel `η` is
concentrated on the fibres of `π` for `ρ`-almost every point and averages to `μ` over `ρ`, then
`η` agrees with `factorDisintegration π μ` at `ρ`-almost every point. -/
theorem ae_eq_factorDisintegration (hπ : MeasurePreserving π μ ρ) {η : Kernel Z X}
    [IsFiniteKernel η] (hfib : ∀ᵐ z ∂ρ, ∀ᵐ x ∂η z, π x = z) (hcomp : η ∘ₘ ρ = μ) :
    η =ᵐ[ρ] factorDisintegration π μ := by
  obtain ⟨hm, rfl⟩ := hπ
  rw [factorDisintegration_def]
  exact (condDistrib_id_ae_eq_of_ae_ae hm hfib hcomp).symm

section Action

variable {G : Type*} [Group G] [MulAction G X] [MulAction G Z] [MeasurableConstSMul G X]
  [MeasurableConstSMul G Z]

/-- **Equivariance of the disintegration.** Let a group `G` act measurably on `X` and `Z`, let `μ`
be invariant and let `π` be a factor map of the actions from `(X, μ)` to `(Z, ρ)`. Then for every
`g`, pushing the fibre measure over `z` forward along `(g • ·)` gives the fibre measure over
`g • z`, for `ρ`-almost every `z`. -/
@[to_additive /-- **Equivariance of the disintegration.** Let an additive group `G` act measurably
on `X` and `Z`, let `μ` be invariant and let `π` be a factor map of the actions from `(X, μ)` to
`(Z, ρ)`. Then for every `g`, pushing the fibre measure over `z` forward along `(g +ᵥ ·)` gives the
fibre measure over `g +ᵥ z`, for `ρ`-almost every `z`. -/]
theorem IsFactorMapSMul.ae_map_smul_factorDisintegration [SMulInvariantMeasure G X μ]
    (hπ : IsFactorMapSMul G π μ ρ) (g : G) :
    ∀ᵐ z ∂ρ, (factorDisintegration π μ z).map (g • ·) = factorDisintegration π μ (g • z) := by
  have hmp := hπ.measurePreserving
  have : SMulInvariantMeasure G Z ρ := hπ.smulInvariantMeasure
  set κ := factorDisintegration π μ
  have hg : Measurable (g • · : X → X) := measurable_const_smul g
  have hgi : Measurable (g⁻¹ • · : Z → Z) := measurable_const_smul g⁻¹
  let η : Kernel Z X := (κ.comap (g⁻¹ • ·) hgi).map (g • ·)
  have hη : ∀ z, η z = (κ (g⁻¹ • z)).map (g • ·) := fun z ↦ by
    simp [η, Kernel.map_apply _ hg, Kernel.comap_apply]
  -- `ρ` is invariant under `g⁻¹` and `μ` under `g`, so `η` averages to `μ`.
  have hcomp : η ∘ₘ ρ = μ := calc
    η ∘ₘ ρ = (κ ∘ₘ ρ.map (g⁻¹ • ·)).map (g • ·) := by
      rw [← Measure.map_comp _ _ hg, ← Kernel.comp_deterministic_eq_comap _ hgi,
        ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]
    _ = (κ ∘ₘ ρ).map (g • ·) := by rw [(measurePreserving_smul g⁻¹ ρ).map_eq]
    _ = μ.map (g • ·) := by rw [factorDisintegration_comp hmp]
    _ = μ := (measurePreserving_smul g μ).map_eq
  have hfib : ∀ᵐ z ∂ρ, ∀ᵐ x ∂η z, π x = z := by
    have h₂ : ∀ᵐ z ∂ρ, ∀ᵐ x ∂κ z, π (g • x) = g • π x := by
      have h := hπ.comp_smul_ae_eq g
      rw [← factorDisintegration_comp hmp] at h
      exact Measure.ae_ae_of_ae_comp h
    have h₃ : ∀ᵐ z ∂ρ, ∀ᵐ x ∂κ z, π (g • x) = g • z := by
      filter_upwards [ae_ae_factorDisintegration hmp, h₂] with z hz₁ hz₂
      filter_upwards [hz₁, hz₂] with x hx₁ hx₂
      rw [hx₂, hx₁]
    filter_upwards [(measurePreserving_smul g⁻¹ ρ).quasiMeasurePreserving.ae h₃] with z hz
    rw [hη, ae_map_iff hg.aemeasurable (measurableSet_eq_fun hmp.measurable measurable_const)]
    simpa only [smul_inv_smul] using hz
  filter_upwards [(measurePreserving_smul g ρ).quasiMeasurePreserving.ae
    (ae_eq_factorDisintegration hmp hfib hcomp)] with z hz
  rw [← hz, hη, inv_smul_smul]

end Action

end TauCeti
