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
  (`TauCeti.ae_deriv_mul_deriv_eq_one_of_leftInvOn`);
* `φ'(τ) > 0` under the same conditions as `φ'(τ) ≠ 0` if `φ` is nondecreasing on `s`
  (`TauCeti.deriv_pos_of_leftInvOn`).

The underlying transfer of exceptional null sets, between finite-dimensional real normed spaces
with additive Haar measures, is in `TauCeti.MeasureTheory.Measure.Haar.Lipschitz`: preimages of
null sets are null when the target has dimension at most that of the source
(`LocallyLipschitzOn.addHaar_inter_preimage_eq_zero_of_leftInvOn`,
`LocallyLipschitzOn.ae_comp_of_leftInvOn`), and for mutually inverse maps between spaces of equal
dimension the exceptional sets correspond in both directions
(`LocallyLipschitzOn.addHaar_inter_preimage_eq_zero_iff_of_leftInvOn`).

No monotonicity is needed for these statements, apart from the last one. These are the inputs for
reparametrization invariance of locally Lipschitz curves with nonzero velocity almost everywhere.

The orientation-preserving changes of parameter of a compact interval `[c, d]` are the functions
with `m (y - x) ≤ φ y - φ x ≤ K (y - x)` for `x ≤ y` in `[c, d]` and constants `0 < m` and `K`
(`TauCeti.IsIncreasingBiLipschitzOn`). Restrictions, compositions and inverses of such functions are
of the same kind (`TauCeti.IsIncreasingBiLipschitzOn.mono`,
`TauCeti.IsIncreasingBiLipschitzOn.comp`, `TauCeti.IsIncreasingBiLipschitzOn.exists_inverse`). Such
a function transfers properties that hold almost everywhere in both directions
(`TauCeti.IsIncreasingBiLipschitzOn.ae_comp_iff`), and it has a positive derivative almost
everywhere (`TauCeti.IsIncreasingBiLipschitzOn.ae_hasDerivAt`). A function of this kind on every
closed subinterval `[c, d]` of a set is strictly increasing on the set
(`TauCeti.strictMonoOn_of_forall_isIncreasingBiLipschitzOn`).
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

/-- A nondecreasing change of parameter `φ` on a neighbourhood `s` of `τ` with a locally Lipschitz
left inverse on `t ⊇ φ '' s` has positive derivative at `τ` when it is differentiable there. -/
theorem deriv_pos_of_leftInvOn (hs : s ∈ 𝓝 τ) (hφ : MonotoneOn φ s) (hψ : LocallyLipschitzOn t ψ)
    (hst : MapsTo φ s t) (hinv : LeftInvOn ψ φ s) (hd : DifferentiableAt ℝ φ τ) :
    0 < deriv φ τ := by
  have hnn : 0 ≤ deriv φ τ := by
    rw [← derivWithin_of_mem_nhds hs]
    exact hφ.derivWithin_nonneg
  exact hnn.lt_of_ne' (deriv_ne_zero_of_leftInvOn hs hψ hst hinv hd)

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

/-- The identity is an increasing bi-Lipschitz change of parameter. -/
theorem isIncreasingBiLipschitzOn_id (h : c < d) : IsIncreasingBiLipschitzOn id c d :=
  ⟨h, 1, 1, one_pos, fun x _ y _ _ ↦ by simp⟩

namespace IsIncreasingBiLipschitzOn

/-- **Restriction** to a nondegenerate subinterval. -/
theorem mono {c' d' : ℝ} (h : IsIncreasingBiLipschitzOn φ c d) (hc : c ≤ c') (hlt : c' < d')
    (hd : d' ≤ d) : IsIncreasingBiLipschitzOn φ c' d' := by
  obtain ⟨m, K, hm, hb⟩ := h.exists_bounds
  have hsub := Icc_subset_Icc hc hd
  exact ⟨hlt, m, K, hm, fun x hx y hy ↦ hb x (hsub hx) y (hsub hy)⟩

/-- An increasing bi-Lipschitz change of parameter is strictly increasing. -/
theorem strictMonoOn (h : IsIncreasingBiLipschitzOn φ c d) : StrictMonoOn φ (Icc c d) := by
  obtain ⟨m, K, hm, hb⟩ := h.exists_bounds
  intro x hx y hy hxy
  linarith [(hb x hx y hy hxy.le).1, mul_pos hm (sub_pos.2 hxy)]

/-- An increasing bi-Lipschitz change of parameter is Lipschitz. -/
theorem exists_lipschitzOnWith (h : IsIncreasingBiLipschitzOn φ c d) :
    ∃ K : ℝ≥0, LipschitzOnWith K φ (Icc c d) := by
  obtain ⟨m, K, hm, hb⟩ := h.exists_bounds
  refine ⟨K.toNNReal, LipschitzOnWith.of_le_add_mul' K fun x hx y hy ↦ ?_⟩
  rcases le_total x y with hxy | hxy
  · have h₁ := hb x hx y hy hxy
    rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith [mul_nonneg hm.le (sub_nonneg.2 hxy)]
  · have h₁ := (hb y hy x hx hxy).2
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith

/-- An increasing bi-Lipschitz change of parameter is continuous. -/
theorem continuousOn (h : IsIncreasingBiLipschitzOn φ c d) : ContinuousOn φ (Icc c d) :=
  h.exists_lipschitzOnWith.elim fun _ hK ↦ hK.continuousOn

/-- An increasing bi-Lipschitz change of parameter is a bijection of the parameter intervals. -/
theorem bijOn (h : IsIncreasingBiLipschitzOn φ c d) : BijOn φ (Icc c d) (Icc (φ c) (φ d)) :=
  ⟨h.strictMonoOn.monotoneOn.mapsTo_Icc, h.strictMonoOn.injOn,
    intermediate_value_Icc h.lt.le h.continuousOn⟩

/-- **The composition** of two increasing bi-Lipschitz changes of parameter is again one. -/
theorem comp (hψ : IsIncreasingBiLipschitzOn ψ (φ c) (φ d))
    (hφ : IsIncreasingBiLipschitzOn φ c d) : IsIncreasingBiLipschitzOn (ψ ∘ φ) c d := by
  obtain ⟨m, K, hm, hb⟩ := hφ.exists_bounds
  obtain ⟨m', K', hm', hb'⟩ := hψ.exists_bounds
  refine ⟨hφ.lt, m' * m, max K' 0 * K, mul_pos hm' hm, fun x hx y hy hxy ↦ ?_⟩
  have h₁ := hb x hx y hy hxy
  have h₂ := hb' _ (hφ.bijOn.mapsTo hx) _ (hφ.bijOn.mapsTo hy)
    (hφ.strictMonoOn.monotoneOn hx hy hxy)
  have hnonneg : 0 ≤ φ y - φ x := sub_nonneg.2 (hφ.strictMonoOn.monotoneOn hx hy hxy)
  rw [mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left h₁.1 hm'.le).trans h₂.1,
    h₂.2.trans <| (mul_le_mul_of_nonneg_right (le_max_left K' 0) hnonneg).trans <|
      mul_le_mul_of_nonneg_left h₁.2 (le_max_right K' 0)⟩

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

/-- An increasing bi-Lipschitz change of parameter from `[c, d]` to `[φ c, φ d]` has an inverse,
again an increasing bi-Lipschitz change of parameter. -/
theorem exists_inverse (h : IsIncreasingBiLipschitzOn φ c d) :
    ∃ ψ, IsIncreasingBiLipschitzOn ψ (φ c) (φ d) ∧ LeftInvOn ψ φ (Icc c d) ∧
      RightInvOn ψ φ (Icc (φ c) (φ d)) := by
  have hψ : LeftInvOn (Function.invFunOn φ (Icc c d)) φ (Icc c d) :=
    h.strictMonoOn.injOn.leftInvOn_invFunOn
  refine ⟨_, h.of_leftInvOn hψ, hψ, ?_⟩
  rw [← h.bijOn.image_eq]
  rintro _ ⟨t, ht, rfl⟩
  rw [hψ ht]

/-- **Null sets.** A property that holds at almost every point of `[φ c, φ d]` holds at `φ t` for
almost every `t ∈ [c, d]`. -/
theorem ae_comp (h : IsIncreasingBiLipschitzOn φ c d) {p : ℝ → Prop}
    (hp : ∀ᵐ r ∂volume.restrict (Icc (φ c) (φ d)), p r) :
    ∀ᵐ t ∂volume.restrict (Icc c d), p (φ t) := by
  rw [ae_restrict_iff' measurableSet_Icc] at hp ⊢
  obtain ⟨ψ, hψ, hleft, -⟩ := h.exists_inverse
  obtain ⟨K, hK⟩ := hψ.exists_lipschitzOnWith
  exact hK.locallyLipschitzOn.ae_comp_of_leftInvOn volume volume le_rfl h.bijOn.mapsTo hleft hp

/-- **Null sets.** A property holds at `φ t` for almost every `t ∈ [c, d]` iff it holds at almost
every point of `[φ c, φ d]`. -/
theorem ae_comp_iff (h : IsIncreasingBiLipschitzOn φ c d) {p : ℝ → Prop} :
    (∀ᵐ t ∂volume.restrict (Icc c d), p (φ t)) ↔
      ∀ᵐ r ∂volume.restrict (Icc (φ c) (φ d)), p r := by
  refine ⟨fun hp ↦ ?_, h.ae_comp⟩
  obtain ⟨ψ, hψ, hleft, hright⟩ := h.exists_inverse
  have h' := hψ.ae_comp (p := fun t ↦ p (φ t)) (by
    rwa [hleft (left_mem_Icc.2 h.lt.le), hleft (right_mem_Icc.2 h.lt.le)])
  rw [ae_restrict_iff' measurableSet_Icc] at h' ⊢
  filter_upwards [h'] with r hr hmem
  simpa only [hright hmem] using hr hmem

/-- An increasing bi-Lipschitz change of parameter has a positive derivative at almost every
parameter. -/
theorem ae_hasDerivAt (h : IsIncreasingBiLipschitzOn φ c d) :
    ∀ᵐ t ∂volume.restrict (Icc c d), HasDerivAt φ (deriv φ t) t ∧ 0 < deriv φ t := by
  obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith
  obtain ⟨m, _, hm, hb⟩ := h.exists_bounds
  filter_upwards [hK.locallyLipschitzOn.ae_hasDerivAt_Icc] with t ⟨hmem, hd⟩
  have hnhds := Icc_mem_nhds hmem.1 hmem.2
  refine ⟨hd, hm.trans_le ?_⟩
  have hmono : MonotoneOn (fun s ↦ φ s - m * s) (Icc c d) := fun x hx y hy hxy ↦ by
    linarith [(hb x hx y hy hxy).1]
  have hd' : HasDerivAt (fun s ↦ φ s - m * s) (deriv φ t - m) t := by
    simpa only [mul_one] using! hd.sub ((hasDerivAt_id t).const_mul m)
  have hnonneg := hmono.derivWithin_nonneg (x := t)
  rw [derivWithin_of_mem_nhds hnhds, hd'.deriv] at hnonneg
  exact sub_nonneg.1 hnonneg

end IsIncreasingBiLipschitzOn

/-- A function that is an increasing bi-Lipschitz change of parameter on `[c, d]` for all `c < d` in
`t` is strictly increasing on `t`. -/
theorem strictMonoOn_of_forall_isIncreasingBiLipschitzOn
    (h : ∀ c ∈ t, ∀ d ∈ t, c < d → IsIncreasingBiLipschitzOn φ c d) : StrictMonoOn φ t :=
  fun c hc d hd hcd ↦
    (h c hc d hd hcd).strictMonoOn (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) hcd

end TauCeti
