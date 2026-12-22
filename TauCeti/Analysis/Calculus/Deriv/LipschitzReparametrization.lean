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
import TauCeti.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Rademacher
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

The orientation-preserving changes of parameter of a compact interval `[c, d]` are the functions
with `m (y - x) ≤ φ y - φ x ≤ K (y - x)` for `x ≤ y` in `[c, d]` and constants `0 < m` and `K`
(`TauCeti.IsIncreasingBiLipschitzOn`). The inverse of such a function is again one
(`TauCeti.IsIncreasingBiLipschitzOn.of_leftInvOn`), properties that hold almost everywhere pull back
along it (`TauCeti.IsIncreasingBiLipschitzOn.ae_comp`), and it has a positive derivative almost
everywhere (`TauCeti.IsIncreasingBiLipschitzOn.ae_hasDerivAt`).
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

/-! ### Increasing bi-Lipschitz changes of parameter of an interval -/

variable {c d : ℝ}

/-- An *increasing bi-Lipschitz change of parameter* on `[c, d]`, `c < d`: a function whose
difference quotients on `[c, d]` lie between two positive constants. -/
structure IsIncreasingBiLipschitzOn (φ : ℝ → ℝ) (c d : ℝ) : Prop where
  /-- The endpoints are strictly ordered. -/
  lt : c < d
  /-- The difference quotients are bounded above and bounded below by a positive constant. -/
  exists_bounds : ∃ m K : ℝ, 0 < m ∧ ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, x ≤ y →
    m * (y - x) ≤ φ y - φ x ∧ φ y - φ x ≤ K * (y - x)

namespace IsIncreasingBiLipschitzOn

/-- An increasing bi-Lipschitz change of parameter is strictly increasing. -/
theorem strictMonoOn (h : IsIncreasingBiLipschitzOn φ c d) : StrictMonoOn φ (Icc c d) := by
  obtain ⟨m, K, hm, hb⟩ := h.exists_bounds
  intro x hx y hy hxy
  linarith [(hb x hx y hy hxy.le).1, mul_pos hm (sub_pos.2 hxy)]

/-- An increasing bi-Lipschitz change of parameter is Lipschitz. -/
theorem exists_lipschitzOnWith (h : IsIncreasingBiLipschitzOn φ c d) :
    ∃ K : ℝ≥0, LipschitzOnWith K φ (Icc c d) := by
  obtain ⟨m, K, hm, hb⟩ := h.exists_bounds
  have key : ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, x ≤ y → dist (φ x) (φ y) ≤ K.toNNReal * dist x y := by
    intro x hx y hy hxy
    have h₁ := hb x hx y hy hxy
    rw [dist_comm, dist_comm x, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy),
      abs_of_nonneg ((mul_nonneg hm.le (sub_nonneg.2 hxy)).trans h₁.1)]
    exact h₁.2.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal K) (sub_nonneg.2 hxy))
  refine ⟨K.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rcases le_total x y with hxy | hxy
  · exact key x hx y hy hxy
  · rw [dist_comm, dist_comm x]
    exact key y hy x hx hxy

/-- An increasing bi-Lipschitz change of parameter is continuous. -/
theorem continuousOn (h : IsIncreasingBiLipschitzOn φ c d) : ContinuousOn φ (Icc c d) :=
  h.exists_lipschitzOnWith.elim fun _ hK ↦ hK.continuousOn

/-- An increasing bi-Lipschitz change of parameter is a bijection of the parameter intervals. -/
theorem bijOn (h : IsIncreasingBiLipschitzOn φ c d) : BijOn φ (Icc c d) (Icc (φ c) (φ d)) :=
  ⟨h.strictMonoOn.monotoneOn.mapsTo_Icc, h.strictMonoOn.injOn,
    intermediate_value_Icc h.lt.le h.continuousOn⟩

/-- **The inverse** of an increasing bi-Lipschitz change of parameter is again one. -/
theorem of_leftInvOn (h : IsIncreasingBiLipschitzOn φ c d) (hψ : LeftInvOn ψ φ (Icc c d)) :
    IsIncreasingBiLipschitzOn ψ (φ c) (φ d) := by
  have hc := left_mem_Icc.2 h.lt.le
  have hd := right_mem_Icc.2 h.lt.le
  refine ⟨h.strictMonoOn hc hd h.lt, ?_⟩
  obtain ⟨m, K, hm, hb⟩ := h.exists_bounds
  have hK : 0 < K := by
    have h₁ := hb c hc d hd h.lt.le
    exact pos_of_mul_pos_left ((mul_pos hm (sub_pos.2 h.lt)).trans_le (h₁.1.trans h₁.2))
      (sub_pos.2 h.lt).le
  refine ⟨K⁻¹, m⁻¹, inv_pos.2 hK, ?_⟩
  rw [← h.bijOn.image_eq]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  have h₁ := hb x hx y hy ((h.strictMonoOn.le_iff_le hx hy).1 hxy)
  rw [hψ hx, hψ hy, inv_mul_le_iff₀ hK, le_inv_mul_iff₀ hm]
  exact ⟨h₁.2, h₁.1⟩

/-- **Null sets.** A property that holds at almost every point of `[φ c, φ d]` holds at `φ t` for
almost every `t ∈ [c, d]`. Applied to the inverse of `φ`, this gives the converse. -/
theorem ae_comp (h : IsIncreasingBiLipschitzOn φ c d) {p : ℝ → Prop}
    (hp : ∀ᵐ r ∂volume.restrict (Icc (φ c) (φ d)), p r) :
    ∀ᵐ t ∂volume.restrict (Icc c d), p (φ t) := by
  rw [ae_restrict_iff' measurableSet_Icc] at hp ⊢
  have hψ : LeftInvOn (Function.invFunOn φ (Icc c d)) φ (Icc c d) :=
    h.strictMonoOn.injOn.leftInvOn_invFunOn
  obtain ⟨K, hK⟩ := (h.of_leftInvOn hψ).exists_lipschitzOnWith
  exact hK.locallyLipschitzOn.ae_comp_of_leftInvOn volume volume le_rfl h.bijOn.mapsTo hψ hp

/-- An increasing bi-Lipschitz change of parameter has a positive derivative at almost every
parameter. -/
theorem ae_hasDerivAt (h : IsIncreasingBiLipschitzOn φ c d) :
    ∀ᵐ t ∂volume.restrict (Icc c d), HasDerivAt φ (deriv φ t) t ∧ 0 < deriv φ t := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  obtain ⟨m, _, hm, hb⟩ := h.exists_bounds
  rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ := volume)] with t ht hmem
  have hnhds := Icc_mem_nhds hmem.1 hmem.2
  have hd := ((ht (Ioo_subset_Icc_self hmem)).differentiableAt hnhds).hasDerivAt
  refine ⟨hd, hm.trans_le ?_⟩
  have hmono : MonotoneOn (fun s ↦ φ s - m * s) (Icc c d) := fun x hx y hy hxy ↦ by
    linarith [(hb x hx y hy hxy).1]
  have hd' : HasDerivAt (fun s ↦ φ s - m * s) (deriv φ t - m) t := by
    simpa only [mul_one] using! hd.sub ((hasDerivAt_id t).const_mul m)
  have hnonneg := hmono.derivWithin_nonneg (x := t)
  rw [derivWithin_of_mem_nhds hnhds, hd'.deriv] at hnonneg
  exact sub_nonneg.1 hnonneg

end IsIncreasingBiLipschitzOn

end TauCeti
