/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import TauCeti.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Locally bi-Lipschitz changes of parameter

A change of parameter `φ` from a set `s ⊆ ℝ` to a set `t ⊆ ℝ` is *locally bi-Lipschitz* when `φ`
is locally Lipschitz on `s` and it has a left inverse `ψ` on `s`, mapping `t` back, that is locally
Lipschitz on `t`. Such changes of parameter respect the exceptional null sets of curves and their
almost-everywhere velocities:

* a map locally Lipschitz on a set sends its null subsets to null sets
  (`LocallyLipschitzOn.addHaar_image_eq_zero`, in any finite-dimensional source and target with
  `dim E ≤ dim F`);
* the preimage under `φ` of a null set is null (`TauCeti.volume_inter_preimage_eq_zero`), so an
  assertion holding for almost every parameter of `t` holds at `φ τ` for almost every `τ ∈ s`
  (`TauCeti.ae_comp_of_leftInvOn`); with inverses on both sides the exceptional sets correspond
  in both directions (`TauCeti.volume_inter_preimage_eq_zero_iff`);
* **chain rule**: if a curve `γ` has velocity `γ' u` at almost every `u ∈ t`, then for `s` open
  `γ ∘ φ` has velocity `φ'(τ) • γ'(φ τ)` at almost every `τ ∈ s`
  (`TauCeti.ae_hasDerivAt_comp_of_leftInvOn`);
* if moreover `t` is open, `ψ'(φ τ) φ'(τ) = 1` for almost every `τ ∈ s`
  (`TauCeti.ae_deriv_mul_deriv_eq_one_of_leftInvOn`), so the reparametrized curve has nonzero
  velocity almost everywhere when the original one does
  (`TauCeti.ae_smul_ne_zero_of_leftInvOn`).

No monotonicity is needed for these statements. These are the inputs for the class of locally
Lipschitz curves with nonzero velocity almost everywhere and their increasing locally bi-Lipschitz
changes of parameter in SemiRiemannianFoundations §3.1.
-/

public section

open MeasureTheory Module Set Filter
open scoped NNReal Topology

/-- **Locally Lipschitz maps preserve Haar-null sets.** If `f : E → F` is locally Lipschitz on `s`
and `E`, `F` are finite-dimensional real normed spaces with `dim E ≤ dim F`, then `f` maps every
`μ`-null subset of `s` to a `ν`-null set, for any additive Haar measures `μ` and `ν`. -/
theorem LocallyLipschitzOn.addHaar_image_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure F) [ν.IsAddHaarMeasure]
    (hdim : finrank ℝ E ≤ finrank ℝ F) {s N : Set E} {f : E → F} (hf : LocallyLipschitzOn s f)
    (hNs : N ⊆ s) (hN : μ N = 0) : ν (f '' N) = 0 := by
  obtain ⟨U, K, -, hcov, hK⟩ := hf.exists_open_cover_lipschitzOnWith (.of_separableSpace s)
  have hN' : N = ⋃ n, N ∩ U n := by
    rw [← inter_iUnion, inter_eq_self_of_subset_left (hNs.trans hcov)]
  rw [hN', image_iUnion]
  exact measure_iUnion_null fun n ↦ LipschitzOnWith.addHaar_image_eq_zero μ ν hdim
    ((hK n).mono (inter_subset_inter_left _ hNs)) (measure_mono_null inter_subset_left hN)

namespace TauCeti

variable {s t : Set ℝ} {φ ψ : ℝ → ℝ}

/-- The preimage, under a change of parameter `φ : s → t` with locally Lipschitz left inverse `ψ`,
of a null set is null. -/
theorem volume_inter_preimage_eq_zero (hψ : LocallyLipschitzOn t ψ) (hst : MapsTo φ s t)
    (hinv : LeftInvOn ψ φ s) {N : Set ℝ} (hN : volume N = 0) : volume (s ∩ φ ⁻¹' N) = 0 := by
  have hsub : s ∩ φ ⁻¹' N ⊆ ψ '' (t ∩ N) := fun τ hτ ↦ ⟨φ τ, ⟨hst hτ.1, hτ.2⟩, hinv hτ.1⟩
  exact measure_mono_null hsub (hψ.addHaar_image_eq_zero volume volume le_rfl inter_subset_left
    (measure_mono_null inter_subset_right hN))

/-- An assertion holding at almost every parameter of `t` holds at `φ τ` for almost every
`τ ∈ s`, for a change of parameter `φ : s → t` with locally Lipschitz left inverse. -/
theorem ae_comp_of_leftInvOn (hψ : LocallyLipschitzOn t ψ) (hst : MapsTo φ s t)
    (hinv : LeftInvOn ψ φ s) {p : ℝ → Prop} (hp : ∀ᵐ u, u ∈ t → p u) :
    ∀ᵐ τ, τ ∈ s → p (φ τ) := by
  have hN : volume {u | ¬(u ∈ t → p u)} = 0 := ae_iff.1 hp
  have hsub : {τ | ¬(τ ∈ s → p (φ τ))} ⊆ s ∩ φ ⁻¹' {u | ¬(u ∈ t → p u)} := by
    intro τ hτ
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, not_imp] at hτ ⊢
    exact ⟨hτ.1, hst hτ.1, hτ.2⟩
  exact ae_iff.2 (measure_mono_null hsub (volume_inter_preimage_eq_zero hψ hst hinv hN))

/-- **Null sets correspond in both directions.** For mutually inverse changes of parameter
`φ : s → t` and `ψ : t → s`, both locally Lipschitz, `s ∩ φ ⁻¹' N` is null exactly when `t ∩ N`
is. -/
theorem volume_inter_preimage_eq_zero_iff (hφ : LocallyLipschitzOn s φ)
    (hψ : LocallyLipschitzOn t ψ) (hst : MapsTo φ s t) (hts : MapsTo ψ t s)
    (hinv : LeftInvOn ψ φ s) (hinv' : LeftInvOn φ ψ t) {N : Set ℝ} :
    volume (s ∩ φ ⁻¹' N) = 0 ↔ volume (t ∩ N) = 0 := by
  constructor
  · intro h
    have hsub : t ∩ N ⊆ t ∩ ψ ⁻¹' (s ∩ φ ⁻¹' N) := fun u hu ↦
      ⟨hu.1, hts hu.1, by rw [mem_preimage, hinv' hu.1]; exact hu.2⟩
    exact measure_mono_null hsub (volume_inter_preimage_eq_zero hφ hts hinv' h)
  · intro h
    have hsub : s ∩ φ ⁻¹' N ⊆ s ∩ φ ⁻¹' (t ∩ N) := fun τ hτ ↦ ⟨hτ.1, hst hτ.1, hτ.2⟩
    exact measure_mono_null hsub (volume_inter_preimage_eq_zero hψ hst hinv h)

/-- **Chain rule for locally bi-Lipschitz changes of parameter.** Let `φ` be locally Lipschitz on
an open set `s`, with a locally Lipschitz left inverse on `t ⊇ φ '' s`. If a curve `γ` has velocity
`γ' u` at almost every `u ∈ t`, then `γ ∘ φ` has velocity `φ'(τ) • γ'(φ τ)` at almost every
`τ ∈ s`. -/
theorem ae_hasDerivAt_comp_of_leftInvOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ γ' : ℝ → F} (hs : IsOpen s) (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn t ψ)
    (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) (hγ : ∀ᵐ u, u ∈ t → HasDerivAt γ (γ' u) u) :
    ∀ᵐ τ, τ ∈ s → HasDerivAt (γ ∘ φ) (deriv φ τ • γ' (φ τ)) τ := by
  filter_upwards [hφ.ae_differentiableAt_of_mem hs, ae_comp_of_leftInvOn hψ hst hinv hγ]
    with τ h₁ h₂ hτ
  exact (h₂ hτ).scomp τ (h₁ hτ).hasDerivAt

/-- For mutually locally Lipschitz changes of parameter between open sets,
`ψ'(φ τ) φ'(τ) = 1` at almost every `τ ∈ s`. In particular `φ'(τ) ≠ 0` almost everywhere. -/
theorem ae_deriv_mul_deriv_eq_one_of_leftInvOn (hs : IsOpen s) (ht : IsOpen t)
    (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn t ψ) (hst : MapsTo φ s t)
    (hinv : LeftInvOn ψ φ s) : ∀ᵐ τ, τ ∈ s → deriv ψ (φ τ) * deriv φ τ = 1 := by
  filter_upwards [hφ.ae_differentiableAt_of_mem hs,
    ae_comp_of_leftInvOn hψ hst hinv (hψ.ae_differentiableAt_of_mem ht)] with τ h₁ h₂ hτ
  have hcomp : HasDerivAt (ψ ∘ φ) (deriv ψ (φ τ) * deriv φ τ) τ :=
    (h₂ hτ).hasDerivAt.comp τ (h₁ hτ).hasDerivAt
  have hid : HasDerivAt (ψ ∘ φ) 1 τ :=
    (hasDerivAt_id τ).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hs.mem_nhds hτ) fun σ hσ ↦ hinv hσ)
  exact hcomp.unique hid

/-- **Nonzero velocity is preserved.** If, in addition, `γ` has nonzero velocity at almost every
`u ∈ t`, then the reparametrized velocity `φ'(τ) • γ'(φ τ)` is nonzero at almost every `τ ∈ s`. -/
theorem ae_smul_ne_zero_of_leftInvOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ' : ℝ → F} (hs : IsOpen s) (ht : IsOpen t) (hφ : LocallyLipschitzOn s φ)
    (hψ : LocallyLipschitzOn t ψ) (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s)
    (hγ' : ∀ᵐ u, u ∈ t → γ' u ≠ 0) : ∀ᵐ τ, τ ∈ s → deriv φ τ • γ' (φ τ) ≠ 0 := by
  filter_upwards [ae_deriv_mul_deriv_eq_one_of_leftInvOn hs ht hφ hψ hst hinv,
    ae_comp_of_leftInvOn hψ hst hinv hγ'] with τ h₁ h₂ hτ
  exact smul_ne_zero (right_ne_zero_of_mul_eq_one (h₁ hτ)) (h₂ hτ)

end TauCeti
