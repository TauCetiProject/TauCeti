/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.Deriv.SignChange
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Locally bi-Lipschitz changes of parameter

A change of parameter `φ` from a set `s ⊆ ℝ` to a set `t ⊆ ℝ` is *locally bi-Lipschitz* when `φ`
is locally Lipschitz on `s` and it has a left inverse `ψ` on `s`, mapping `t` back, that is locally
Lipschitz on `t`. Such changes of parameter respect the almost-everywhere velocities of curves:

* **chain rule**: if a curve `γ` has velocity `γ' u` at almost every `u ∈ t`, then for `s` open
  `γ ∘ φ` has velocity `φ'(τ) • γ'(φ τ)` at almost every `τ ∈ s`
  (`TauCeti.ae_hasDerivAt_comp_of_leftInvOn`);
* `φ'(τ) ≠ 0` wherever `φ` is differentiable and `s` is a neighbourhood of `τ`
  (`TauCeti.deriv_ne_zero_of_leftInvOn`), so the reparametrized curve has nonzero velocity almost
  everywhere when the original one does (`TauCeti.ae_smul_ne_zero_of_leftInvOn`); if moreover `s`
  and `t` are open, `ψ'(φ τ) φ'(τ) = 1` for almost every `τ ∈ s`
  (`TauCeti.ae_deriv_mul_deriv_eq_one_of_leftInvOn`).

The underlying transfer of exceptional null sets, between finite-dimensional real normed spaces
with additive Haar measures, is in `TauCeti.MeasureTheory.Measure.Haar.Lipschitz`: preimages of
null sets are null when the target has dimension at most that of the source
(`LocallyLipschitzOn.addHaar_inter_preimage_eq_zero_of_leftInvOn`,
`LocallyLipschitzOn.ae_comp_of_leftInvOn`), and for mutually inverse maps between spaces of equal
dimension the exceptional sets correspond in both directions
(`LocallyLipschitzOn.addHaar_inter_preimage_eq_zero_iff_of_leftInvOn`).

No monotonicity is needed for these statements. These are the inputs for reparametrization
invariance of locally Lipschitz curves with nonzero velocity almost everywhere.
-/

public section

open MeasureTheory Module Set Filter Asymptotics
open scoped NNReal Topology

namespace TauCeti

variable {s t : Set ℝ} {φ ψ : ℝ → ℝ} {τ : ℝ}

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

/-- A change of parameter `φ` on a neighbourhood `s` of `τ` with a locally Lipschitz left inverse
on `t ⊇ φ '' s` has nonzero derivative at `τ` when it is differentiable there. -/
theorem deriv_ne_zero_of_leftInvOn (hs : s ∈ 𝓝 τ) (hψ : LocallyLipschitzOn t ψ)
    (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) (hd : DifferentiableAt ℝ φ τ) :
    deriv φ τ ≠ 0 := by
  have hτ := mem_of_mem_nhds hs
  obtain ⟨K, v, hv, hψv⟩ := hψ (hst hτ)
  have hφt : Tendsto φ (𝓝 τ) (𝓝[t] (φ τ)) := tendsto_nhdsWithin_iff.2
    ⟨hd.continuousAt.tendsto, eventually_of_mem hs fun _ hσ ↦ hst hσ⟩
  have hO : (fun σ ↦ σ - τ) =O[𝓝 τ] fun σ ↦ φ σ - φ τ := by
    refine IsBigO.of_bound K ?_
    filter_upwards [hs, hφt hv] with σ hσ hσv
    have := hψv.dist_le_mul (φ σ) hσv (φ τ) (mem_of_mem_nhdsWithin (hst hτ) hv)
    rwa [hinv hσ, hinv hτ, Real.dist_eq, Real.dist_eq] at this
  exact deriv_ne_zero_of_isBigO_sub_rev hd hO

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

/-- **Nonzero velocity is preserved.** Let `φ` be locally Lipschitz on an open set `s`, with a
locally Lipschitz left inverse on `t ⊇ φ '' s`. If `γ' u ≠ 0` for almost every `u ∈ t`, then
`deriv φ τ • γ' (φ τ) ≠ 0` for almost every `τ ∈ s`. With the chain rule
`ae_hasDerivAt_comp_of_leftInvOn`, this gives nonzero velocity of `γ ∘ φ` almost everywhere. -/
theorem ae_smul_ne_zero_of_leftInvOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {γ' : ℝ → F} (hs : IsOpen s) (hφ : LocallyLipschitzOn s φ) (hψ : LocallyLipschitzOn t ψ)
    (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) (hγ' : ∀ᵐ u, u ∈ t → γ' u ≠ 0) :
    ∀ᵐ τ, τ ∈ s → deriv φ τ • γ' (φ τ) ≠ 0 := by
  filter_upwards [hφ.ae_differentiableAt_of_mem hs,
    hψ.ae_comp_of_leftInvOn volume volume le_rfl hst hinv hγ'] with τ h₁ h₂ hτ
  exact smul_ne_zero (deriv_ne_zero_of_leftInvOn (hs.mem_nhds hτ) hψ hst hinv (h₁ hτ)) (h₂ hτ)

end TauCeti
