/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Locally bi-Lipschitz changes of parameter

A change of parameter `φ` from a set `s` to a set `t` is *locally bi-Lipschitz* when `φ` is locally
Lipschitz on `s` and it has a left inverse `ψ` on `s`, mapping `t` back, that is locally Lipschitz
on `t`. Such changes of parameter respect the exceptional null sets of curves and their
almost-everywhere velocities:

* the preimage under `φ` of a null set is null
  (`LocallyLipschitzOn.addHaar_inter_preimage_eq_zero_of_leftInvOn`), so an assertion holding for
  almost every parameter of `t` holds at `φ τ` for almost every `τ ∈ s`
  (`LocallyLipschitzOn.ae_comp_of_leftInvOn`); with inverses on both sides the exceptional sets
  correspond in both directions
  (`LocallyLipschitzOn.addHaar_inter_preimage_eq_zero_iff_of_leftInvOn`).
  These hold between finite-dimensional real normed spaces with additive Haar measures.
* **chain rule**: for `s, t ⊆ ℝ`, if a curve `γ` has velocity `γ' u` at almost every `u ∈ t`, then
  for `s` open `γ ∘ φ` has velocity `φ'(τ) • γ'(φ τ)` at almost every `τ ∈ s`
  (`TauCeti.ae_hasDerivAt_comp_of_leftInvOn`);
* `φ'(τ) ≠ 0` wherever `φ` is differentiable on an open `s` (`TauCeti.deriv_ne_zero_of_leftInvOn`),
  so the reparametrized curve has nonzero velocity almost everywhere when the original one does
  (`TauCeti.ae_smul_ne_zero_of_leftInvOn`); if moreover `t` is open, `ψ'(φ τ) φ'(τ) = 1` for almost
  every `τ ∈ s` (`TauCeti.ae_deriv_mul_deriv_eq_one_of_leftInvOn`).

No monotonicity is needed for these statements. These are the inputs for reparametrization
invariance of locally Lipschitz curves with nonzero velocity almost everywhere.
-/

public section

open MeasureTheory Module Set Filter Asymptotics
open scoped NNReal Topology

namespace LocallyLipschitzOn

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
  {s : Set E} {t : Set F} {φ : E → F} {ψ : F → E}

/-- An assertion holding at `ν`-almost every parameter of `t` holds at `φ τ` for `μ`-almost every
`τ ∈ s`, for a change of parameter `φ : s → t` with a left inverse `ψ` locally Lipschitz on `t`,
when `finrank ℝ F ≤ finrank ℝ E`. -/
theorem ae_comp_of_leftInvOn (hdim : finrank ℝ F ≤ finrank ℝ E) (hψ : LocallyLipschitzOn t ψ)
    (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) {p : F → Prop} (hp : ∀ᵐ u ∂ν, u ∈ t → p u) :
    ∀ᵐ τ ∂μ, τ ∈ s → p (φ τ) :=
  ae_comp_of_leftInvOn_of_image_null (fun _ hN h0 ↦ hψ.addHaar_image_eq_zero ν μ hdim hN h0) hst
    hinv hp

/-- The preimage, under a change of parameter `φ : s → t` with a left inverse `ψ` locally Lipschitz
on `t`, of a `ν`-null set is `μ`-null, when `finrank ℝ F ≤ finrank ℝ E`. -/
theorem addHaar_inter_preimage_eq_zero_of_leftInvOn (hdim : finrank ℝ F ≤ finrank ℝ E)
    (hψ : LocallyLipschitzOn t ψ) (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) {N : Set F}
    (hN : ν N = 0) : μ (s ∩ φ ⁻¹' N) = 0 := by
  rw [measure_eq_zero_iff_ae_notMem] at hN ⊢
  filter_upwards [hψ.ae_comp_of_leftInvOn μ ν hdim hst hinv (hN.mono fun _ hu _ ↦ hu)]
    with τ hτ hmem
  exact hτ hmem.1 hmem.2

/-- **Null sets correspond in both directions.** For mutually inverse changes of parameter
`φ : s → t` and `ψ : t → s`, both locally Lipschitz, between spaces of equal dimension,
`s ∩ φ ⁻¹' N` is `μ`-null exactly when `t ∩ N` is `ν`-null. -/
theorem addHaar_inter_preimage_eq_zero_iff_of_leftInvOn (hdim : finrank ℝ E = finrank ℝ F)
    (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn t ψ) (hst : MapsTo φ s t)
    (hts : MapsTo ψ t s) (hinv : LeftInvOn ψ φ s) (hinv' : LeftInvOn φ ψ t) {N : Set F} :
    μ (s ∩ φ ⁻¹' N) = 0 ↔ ν (t ∩ N) = 0 := by
  constructor
  · intro h
    have hsub : t ∩ N ⊆ t ∩ ψ ⁻¹' (s ∩ φ ⁻¹' N) := fun u hu ↦
      ⟨hu.1, hts hu.1, by rw [mem_preimage, hinv' hu.1]; exact hu.2⟩
    exact measure_mono_null hsub
      (hφ.addHaar_inter_preimage_eq_zero_of_leftInvOn ν μ hdim.le hts hinv' h)
  · intro h
    have hsub : s ∩ φ ⁻¹' N ⊆ s ∩ φ ⁻¹' (t ∩ N) := fun τ hτ ↦ ⟨hτ.1, hst hτ.1, hτ.2⟩
    exact measure_mono_null hsub
      (hψ.addHaar_inter_preimage_eq_zero_of_leftInvOn μ ν hdim.ge hst hinv h)

end LocallyLipschitzOn

namespace TauCeti

variable {s t : Set ℝ} {φ ψ : ℝ → ℝ}

/-- **Chain rule for locally bi-Lipschitz changes of parameter.** Let `φ` be locally Lipschitz on
an open set `s`, with a locally Lipschitz left inverse on `t ⊇ φ '' s`. If a curve `γ` has velocity
`γ' u` at almost every `u ∈ t`, then `γ ∘ φ` has velocity `φ'(τ) • γ'(φ τ)` at almost every
`τ ∈ s`. -/
theorem ae_hasDerivAt_comp_of_leftInvOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ γ' : ℝ → F} (hs : IsOpen s) (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn t ψ)
    (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) (hγ : ∀ᵐ u, u ∈ t → HasDerivAt γ (γ' u) u) :
    ∀ᵐ τ, τ ∈ s → HasDerivAt (γ ∘ φ) (deriv φ τ • γ' (φ τ)) τ := by
  filter_upwards [hφ.ae_differentiableAt_of_mem hs,
    hψ.ae_comp_of_leftInvOn volume volume le_rfl hst hinv hγ] with τ h₁ h₂ hτ
  exact (h₂ hτ).scomp τ (h₁ hτ).hasDerivAt

/-- A change of parameter `φ` on an open set `s` with a locally Lipschitz left inverse on
`t ⊇ φ '' s` has nonzero derivative wherever it is differentiable: if `φ'(τ) = 0`, then
`|σ - τ| = |ψ (φ σ) - ψ (φ τ)| ≤ K |φ σ - φ τ|` would be `o(|σ - τ|)` as `σ → τ`. -/
theorem deriv_ne_zero_of_leftInvOn (hs : IsOpen s) (hψ : LocallyLipschitzOn t ψ)
    (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) {τ : ℝ} (hτ : τ ∈ s)
    (hd : DifferentiableAt ℝ φ τ) : deriv φ τ ≠ 0 := by
  intro h0
  have ho : (fun σ ↦ φ σ - φ τ) =o[𝓝 τ] fun σ ↦ σ - τ := by
    have := hd.hasDerivAt
    rw [h0, hasDerivAt_iff_isLittleO] at this
    simpa using this
  obtain ⟨K, v, hv, hψv⟩ := hψ (hst hτ)
  have hφt : Tendsto φ (𝓝 τ) (𝓝[t] (φ τ)) := tendsto_nhdsWithin_iff.2
    ⟨hd.continuousAt.tendsto, eventually_of_mem (hs.mem_nhds hτ) fun _ hσ ↦ hst hσ⟩
  have hO : (fun σ ↦ σ - τ) =O[𝓝 τ] fun σ ↦ φ σ - φ τ := by
    refine IsBigO.of_bound K ?_
    filter_upwards [hs.mem_nhds hτ, hφt hv] with σ hσ hσv
    have := hψv.dist_le_mul (φ σ) hσv (φ τ) (mem_of_mem_nhdsWithin (hst hτ) hv)
    rwa [hinv hσ, hinv hτ, Real.dist_eq, Real.dist_eq] at this
  refine isLittleO_irrefl ?_ ((hO.trans_isLittleO ho).mono (nhdsWithin_le_nhds (s := {τ}ᶜ)))
  exact (eventually_nhdsWithin_of_forall fun σ hσ ↦ sub_ne_zero.2 hσ).frequently

/-- For `φ` locally Lipschitz on an open set `s` with a locally Lipschitz left inverse `ψ` on an
open `t ⊇ φ '' s`, `ψ'(φ τ) φ'(τ) = 1` at almost every `τ ∈ s`. -/
theorem ae_deriv_mul_deriv_eq_one_of_leftInvOn (hs : IsOpen s) (ht : IsOpen t)
    (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn t ψ) (hst : MapsTo φ s t)
    (hinv : LeftInvOn ψ φ s) : ∀ᵐ τ, τ ∈ s → deriv ψ (φ τ) * deriv φ τ = 1 := by
  filter_upwards [hφ.ae_differentiableAt_of_mem hs,
    hψ.ae_comp_of_leftInvOn volume volume le_rfl hst hinv (hψ.ae_differentiableAt_of_mem ht)]
    with τ h₁ h₂ hτ
  have hcomp : HasDerivAt (ψ ∘ φ) (deriv ψ (φ τ) * deriv φ τ) τ :=
    (h₂ hτ).hasDerivAt.comp τ (h₁ hτ).hasDerivAt
  have hid : HasDerivAt (ψ ∘ φ) 1 τ :=
    (hasDerivAt_id τ).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hs.mem_nhds hτ) fun σ hσ ↦ hinv hσ)
  exact hcomp.unique hid

/-- **Nonzero velocity is preserved.** If, in addition, `γ` has nonzero velocity at almost every
`u ∈ t`, then the reparametrized velocity `φ'(τ) • γ'(φ τ)` is nonzero at almost every `τ ∈ s`. -/
theorem ae_smul_ne_zero_of_leftInvOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ' : ℝ → F} (hs : IsOpen s) (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn t ψ)
    (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) (hγ' : ∀ᵐ u, u ∈ t → γ' u ≠ 0) :
    ∀ᵐ τ, τ ∈ s → deriv φ τ • γ' (φ τ) ≠ 0 := by
  filter_upwards [hφ.ae_differentiableAt_of_mem hs,
    hψ.ae_comp_of_leftInvOn volume volume le_rfl hst hinv hγ'] with τ h₁ h₂ hτ
  exact smul_ne_zero (deriv_ne_zero_of_leftInvOn hs hψ hst hinv hτ (h₁ hτ)) (h₂ hτ)

end TauCeti
