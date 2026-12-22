/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Ordered
public import TauCeti.Geometry.Manifold.Flow.TimeDependent

/-!
# Time-dependent flows across windows of rescaled autonomous fields

Let `Y` be a `C¹` time-dependent vector field on a Hausdorff C¹ manifold `M`. On an open
interval containing `s` and `t`, let `A' = ρ` and suppose that `γ` solves the autonomous field
`G` at every rescaled time `A u - A s`. If `Y u` agrees with `ρ u • G` at `γ (A u - A s)`,
the time-dependent flow of `Y` carries `γ 0` at time `s` to `γ (A t - A s)` at time `t`
(`TauCeti.timeDependentFlowOf_eq_of_eq_smul`). No uniqueness assumption on `G` is needed.
This applies in particular to `TauCeti.flowOf` in its domain and to the flow of an adapted
pseudo-gradient.

Suppose now that whenever `ρ i` is nonzero somewhere in its window, the flow of `G i` exists
from every initial point at every time `A i w - A i (u (i + 1))` with `w` in that window.
If `ρ i` vanishes throughout the window, the flow of `Y` fixes each point there and no
assumption on `G i` is needed. Composing these flows gives the time-dependent
flow across all the windows. If the consecutive windows carry rescalings
of `G (k - 1), …, G 0`, in this order of time, the time-dependent flow from the start of the first
window to the end of the last is the ordered flow `ψ^(G 0)_(τ 0) ∘ ⋯ ∘ ψ^(G (k-1))_(τ (k-1))`
(`TauCeti.orderedFlowOf`), where `τ i` is the increase of the antiderivative across the window of
`G i` (`TauCeti.timeDependentFlowOf_eq_orderedFlowOf`). This gives a way to realize a
prescribed ordered flow, for instance inside the slab of a continuation field.

## Main results

* `TauCeti.timeDependentFlowOf_eq_of_eq_smul`: if `γ` solves `G` at every rescaled time
  `A u - A s` in the window and `Y u` agrees with `A' u • G` there along `γ`, the flow of `Y`
  takes `γ 0` at `s` to `γ (A t - A s)` at `t`.
* `TauCeti.timeDependentFlowOf_eq_orderedFlowOf`: if the autonomous flows exist throughout
  the rescaled windows where the rates are not identically zero, the flow of `Y` across the
  windows is their ordered flow. With at least one window, every initial point lies in the
  domain.
-/

public section

open Function Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M]
  {Y : ℝ → (x : M) → TangentSpace I x}
  (hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    fun p : ℝ × M ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M))
include hY

/-- **The time-dependent flow across a window of a rescaled field.** Suppose that on an open
interval containing `s` and `t`, `A' = ρ`, `γ` solves `G` at the times `A u - A s`, and the `C¹`
time-dependent field `Y u` agrees with `ρ u • G` at the corresponding points of `γ`. Then the flow
of `Y` from `s` to `t` is defined at `γ 0` and takes it to `γ (A t - A s)`. -/
theorem timeDependentFlowOf_eq_of_eq_smul {G : (x : M) → TangentSpace I x} {γ : ℝ → M}
    {A ρ : ℝ → ℝ} {a b s t : ℝ}
    (hγ : ∀ u ∈ Ioo a b, HasMFDerivAt 𝓘(ℝ, ℝ) I γ (A u - A s)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (G (γ (A u - A s)))))
    (hA : ∀ u ∈ Ioo a b, HasDerivAt A (ρ u) u)
    (hYG : ∀ u ∈ Ioo a b, Y u (γ (A u - A s)) = ρ u • G (γ (A u - A s)))
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ((s, t), γ 0) ∈ timeDependentFlowDomain Y ∧
      timeDependentFlowOf Y s t (γ 0) = γ (A t - A s) := by
  have hcurve (u : ℝ) (hu : u ∈ Ioo a b) : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ γ (A u - A s)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y u (γ (A u - A s)))) := by
    have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (Y u (γ (A u - A s))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (G (γ (A u - A s))) ∘L .toSpanSingleton ℝ (ρ u) := by
      rw [hYG u hu, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
        ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
        ContinuousLinearMap.toSpanSingleton_comp_toSpanSingleton]
    rw [heq]
    exact (hγ u hu).comp u ((hA u hu).sub_const (A s)).hasFDerivAt.hasMFDerivAt
  simpa only [sub_self] using And.intro (mem_timeDependentFlowDomain_of_hasMFDerivAt hcurve hs ht)
    (timeDependentFlowOf_eq_of_hasMFDerivAt hY hcurve hs ht)

/-- **The time-dependent flow across consecutive windows is an ordered flow.** Let the `C¹`
time-dependent field `Y` be `ρ i w • G i` on an open interval containing `u (i + 1)` and `u i`,
with `A i` an antiderivative of `ρ i`, for each `i < k`. Whenever `ρ i` is nonzero somewhere in
the window, suppose `G i` admits a flow from every initial point at all rescaled times in the
window. Then for `0 < k` the time-dependent flow is defined from every initial point. Its map
from the first time `u k` to the last time `u 0` is the ordered flow for the times
`A i (u i) - A i (u (i + 1))`:
the field `G (k - 1)` runs first, and `G 0` last. For zero windows both maps are the identity,
even if the initial point admits no local trajectory. -/
theorem timeDependentFlowOf_eq_orderedFlowOf {k : ℕ}
    {G : Fin k → (x : M) → TangentSpace I x}
    {u : Fin (k + 1) → ℝ} {A ρ : Fin k → ℝ → ℝ}
    (hwin : ∀ i, ∃ a b, u i.succ ∈ Ioo a b ∧ u i.castSucc ∈ Ioo a b ∧
      (∀ w ∈ Ioo a b, HasDerivAt (A i) (ρ i w) w ∧ Y w = ρ i w • G i) ∧
      ((∃ r ∈ Ioo a b, ρ i r ≠ 0) → ∀ w ∈ Ioo a b, ∀ x,
        (A i w - A i (u i.succ), x) ∈ flowDomain (G i))) :
    (0 < k → ∀ x, ((u (Fin.last k), u 0), x) ∈ timeDependentFlowDomain Y) ∧
      timeDependentFlowOf Y (u (Fin.last k)) (u 0) =
        orderedFlowOf G fun i ↦ A i (u i.castSucc) - A i (u i.succ) := by
  suffices ∀ x, (0 < k → ((u (Fin.last k), u 0), x) ∈ timeDependentFlowDomain Y) ∧
      timeDependentFlowOf Y (u (Fin.last k)) (u 0) x =
        orderedFlowOf G (fun i ↦ A i (u i.castSucc) - A i (u i.succ)) x from
    ⟨fun hk x ↦ (this x).1 hk, funext fun x ↦ (this x).2⟩
  induction k with
  | zero =>
    intro x
    simp [orderedFlowOf_of_fin_zero]
  | succ k ih =>
    intro x
    obtain ⟨a, b, h1, h0, hab, hd⟩ := hwin 0
    have htail := ih (G := fun i ↦ G i.succ) (u := fun j ↦ u j.succ)
      (A := fun i ↦ A i.succ) (ρ := fun i ↦ ρ i.succ)
      (fun i ↦ by simpa only [Fin.succ_castSucc] using hwin i.succ) x
    simp only [Fin.succ_last, Fin.succ_zero_eq_one, Nat.succ_eq_add_one] at htail
    rw [orderedFlowOf_succ, comp_apply]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, ← Fin.succ_castSucc] at h0 h1 hab hd ⊢
    have hhead (y : M) : ((u 1, u 0), y) ∈ timeDependentFlowDomain Y ∧
        timeDependentFlowOf Y (u 1) (u 0) y = flowOf (G 0) (A 0 (u 0) - A 0 (u 1)) y := by
      by_cases h : ∃ r ∈ Ioo a b, ρ 0 r ≠ 0
      · specialize hd h
        obtain ⟨r, hr, hρ⟩ := h
        have hG : ContMDiff I I.tangent 1 fun x ↦ (⟨x, G 0 x⟩ : TangentBundle I M) := by
          have hrY : ContMDiff I I.tangent 1 fun x ↦ (⟨x, Y r x⟩ : TangentBundle I M) :=
            hY.comp (contMDiff_const.prodMk contMDiff_id)
          simpa only [(hab r hr).2, Pi.smul_apply, inv_smul_smul₀ hρ] using
            hrY.const_smul_section (a := (ρ 0 r)⁻¹)
        simpa only [flowOf_zero] using timeDependentFlowOf_eq_of_eq_smul hY
          (γ := fun r ↦ flowOf (G 0) r y) (G := G 0) (A := A 0) (ρ := ρ 0)
          (fun w hw ↦ (isMIntegralCurveAt_flowOf hG (hd w hw y)).hasMFDerivAt)
          (fun w hw ↦ (hab w hw).1) (fun w hw ↦ congrFun (hab w hw).2 _) h1 h0
      · push Not at h
        have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun w hw ↦ (hab w hw).1.differentiableAt.differentiableWithinAt)
          (fun w hw ↦ (hab w hw).1.deriv.trans (h w hw)) h0 h1
        have hcurve (w : ℝ) (hw : w ∈ Ioo a b) : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun _ ↦ y) w
            ((1 : ℝ →L[ℝ] ℝ).smulRight (Y w y)) := by
          simp only [(hab w hw).2, h w hw, zero_smul, Pi.zero_apply,
            ContinuousLinearMap.smulRight_zero]
          exact hasMFDerivAt_const _ _
        rw [hc, sub_self, flowOf_zero]
        exact ⟨mem_timeDependentFlowDomain_of_hasMFDerivAt hcurve h1 h0,
          timeDependentFlowOf_eq_of_hasMFDerivAt hY hcurve h1 h0⟩
    rw [← htail.2, ← (hhead _).2]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [show Fin.last 1 = 1 from rfl, timeDependentFlowOf_self]
      exact ⟨fun _ ↦ (hhead x).1, rfl⟩
    · have hh := timeDependentFlowOf_trans_of_mem hY (htail.1 hk) (hhead _).1
      exact ⟨fun _ ↦ hh.1, hh.2.symm⟩

end TauCeti
