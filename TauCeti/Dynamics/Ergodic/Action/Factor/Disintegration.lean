/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Dynamics.Ergodic.Action.Factor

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

* `TauCeti.compProd_factorDisintegration`: `ρ ⊗ₘ factorDisintegration π μ` is the law of
  `x ↦ (π x, x)` under `μ`, where `ρ` is the law of `π`.
* `TauCeti.factorDisintegration_comp`: averaging the disintegration over `ρ` returns `μ`.
* `TauCeti.ae_ae_factorDisintegration`: the disintegration is concentrated on the fibres.
* `TauCeti.ae_eq_factorDisintegration`: uniqueness among finite kernels concentrated on the fibres
  and averaging to `μ`.
* `TauCeti.factorDisintegration_id_ae_eq`, `TauCeti.factorDisintegration_const_ae_eq`: over the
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

variable [MeasurableEq Z]

/-- **Concentration on the fibres.** If `π` carries `μ` to `ρ`, then for `ρ`-almost every `z`, the
fibre measure `factorDisintegration π μ z` is concentrated on the fibre `π ⁻¹' {z}`. -/
theorem ae_ae_factorDisintegration (hπ : MeasurePreserving π μ ρ) :
    ∀ᵐ z ∂ρ, ∀ᵐ x ∂factorDisintegration π μ z, π x = z := by
  have hρ : SFinite ρ := by rw [← hπ.map_eq]; infer_instance
  refine Measure.ae_ae_of_ae_compProd (p := fun p : Z × X ↦ π p.2 = p.1) ?_
  have hs : MeasurableSet {p : Z × X | π p.2 = p.1} :=
    measurableSet_eq_fun (hπ.measurable.comp measurable_snd) measurable_fst
  rw [compProd_factorDisintegration hπ]
  exact (ae_map_iff (μ := μ) (f := fun x ↦ (π x, x))
    (hπ.measurable.prodMk measurable_id).aemeasurable hs).2 (.of_forall fun _ ↦ rfl)

/-- **Uniqueness of the disintegration.** If `π` carries `μ` to `ρ` and a finite kernel `η` is
concentrated on the fibres of `π` for `ρ`-almost every point and averages to `μ` over `ρ`, then
`η` agrees with `factorDisintegration π μ` at `ρ`-almost every point. -/
theorem ae_eq_factorDisintegration (hπ : MeasurePreserving π μ ρ) {η : Kernel Z X}
    [IsFiniteKernel η] (hfib : ∀ᵐ z ∂ρ, ∀ᵐ x ∂η z, π x = z) (hcomp : η ∘ₘ ρ = μ) :
    η =ᵐ[ρ] factorDisintegration π μ := by
  have hρ : SFinite ρ := by rw [← hπ.map_eq]; infer_instance
  have hm : Measurable fun x ↦ (π x, x) := hπ.measurable.prodMk measurable_id
  have hae : (fun p : Z × X ↦ p) =ᵐ[ρ ⊗ₘ η] fun p ↦ (π p.2, p.2) :=
    (Measure.ae_compProd_of_ae_ae (p := fun p : Z × X ↦ π p.2 = p.1)
      (measurableSet_eq_fun (hπ.measurable.comp measurable_snd) measurable_fst) hfib).mono
      fun p hp ↦ Prod.ext hp.symm rfl
  have hcp : ρ ⊗ₘ η = μ.map fun x ↦ (π x, x) := by
    calc ρ ⊗ₘ η = (ρ ⊗ₘ η).map fun p ↦ (π p.2, p.2) := by
          rw [← Measure.map_congr hae, Measure.map_id']
      _ = ((ρ ⊗ₘ η).map Prod.snd).map fun x ↦ (π x, x) := by
          rw [Measure.map_map hm measurable_snd]
          rfl
      _ = μ.map fun x ↦ (π x, x) := by
          rw [← Measure.snd, Measure.snd_compProd, hcomp]
  rw [factorDisintegration_def, ← hπ.map_eq]
  refine (condDistrib_ae_eq_of_measure_eq_compProd hπ.measurable.aemeasurable aemeasurable_id
    ?_).symm
  rw [hπ.map_eq]
  exact hcp.symm

/-- Over the identity factor, the fibre measure over `x` is the Dirac mass at `x`, for `μ`-almost
every `x`. -/
theorem factorDisintegration_id_ae_eq :
    factorDisintegration (id : X → X) μ =ᵐ[μ] Kernel.id := by
  simpa [factorDisintegration_def] using condDistrib_self (μ := μ) aemeasurable_id

/-- Over a one-point factor, the fibre measure is the probability measure `μ` itself. -/
theorem factorDisintegration_const_ae_eq [IsProbabilityMeasure μ] (c : Z) :
    factorDisintegration (fun _ : X ↦ c) μ =ᵐ[Measure.dirac c] Kernel.const Z μ := by
  have hπ : MeasurePreserving (fun _ : X ↦ c) μ (Measure.dirac c) :=
    ⟨measurable_const, by simp [Measure.map_const]⟩
  refine (ae_eq_factorDisintegration hπ ?_ ?_).symm
  · rw [ae_dirac_eq]
    exact Filter.eventually_pure.2 (.of_forall fun _ ↦ rfl)
  · simp [Measure.const_comp]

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
  have hcomp : η ∘ₘ ρ = μ := by
    ext s hs
    rw [Measure.bind_apply hs η.aemeasurable]
    simp_rw [hη, Measure.map_apply hg hs]
    rw [← lintegral_map (κ.measurable_coe (hs.preimage hg)) hgi,
      (measurePreserving_smul g⁻¹ ρ).map_eq, ← Measure.bind_apply (hs.preimage hg) κ.aemeasurable,
      factorDisintegration_comp hmp, measure_preimage_smul]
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
