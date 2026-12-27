/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Ordered
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import TauCeti.Analysis.Calculus.Deriv.Const

/-!
# Time-dependent flows across windows of rescaled autonomous fields

Let `Y` be a jointly `C¹` time-dependent vector field on a Hausdorff manifold `M`. On an open
interval `(a, b)` let `A` be an antiderivative of `ρ` and take `s, t ∈ (a, b)`. Suppose `γ` solves
the autonomous equation for `G` on the image of `(a, b)` under `u ↦ A u - A s`. For each `u`
in the window assume `Y u` agrees with `ρ u • G` at `γ (A u - A s)`. The flow from `s` to `t`
is then defined at `γ 0` and sends it to `γ (A t - A s)`
(`ContMDiff.timeDependentFlowOf_eq_of_eq_smul`).
Indeed, `u ↦ γ (A u - A s)` solves the time-dependent equation.

Now suppose that on consecutive windows `Y` is a time-dependent multiple of the fields
`G (k - 1), …, G 0`, in this order. If the autonomous flows are defined at every point for the
nonzero times sampled by their respective windows, the flow across all the windows is the ordered
flow `ψ^(G 0)_(τ 0) ∘ ⋯ ∘ ψ^(G (k-1))_(τ (k-1))` (`TauCeti.orderedFlowOf`), where `τ i` is the
increase of the antiderivative across the window of `G i`
(`ContMDiff.timeDependentFlowOf_eq_orderedFlowOf`). With at least one window the flow is defined
at every starting point. With no windows the formula reduces to the identity map. This is how
a time-dependent field realizes a prescribed ordered flow, for instance inside the slab of a
continuation field.

## Main results

* `ContMDiff.timeDependentFlowOf_eq_of_eq_smul`: existence and the flow formula on one window
  from a single rescaled solution.
* `ContMDiff.timeDependentFlowOf_eq_flowOf_of_eq_smul`: comparison with the autonomous flow
  from a given point, assuming it exists at the nonzero sampled times.
* `ContMDiff.timeDependentFlowOf_eq_orderedFlowOf`: the formula across consecutive windows,
  with domain membership for a nonempty family, without completeness of the suspension.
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

/-- **The time-dependent flow across a window of a rescaled field.** Let `A' = ρ` on `(a, b)`
with `s, t ∈ (a, b)`. Suppose `γ` solves the equation for `G` on the image of `(a, b)` under
`u ↦ A u - A s`, allowing one-sided derivatives at extrema. Suppose the jointly `C¹` field `Y`
satisfies `Y u = ρ u • G` at `γ (A u - A s)` throughout the window. Then its flow from `s` to `t`
is defined at `γ 0` and sends it to `γ (A t - A s)`. -/
theorem _root_.ContMDiff.timeDependentFlowOf_eq_of_eq_smul
    {G : (x : M) → TangentSpace I x} {γ : ℝ → M}
    {A ρ : ℝ → ℝ} {a b s t : ℝ}
    (hγ : IsMIntegralCurveOn γ G ((fun u ↦ A u - A s) '' Ioo a b))
    (hA : ∀ u ∈ Ioo a b, HasDerivAt A (ρ u) u)
    (hYG : ∀ u ∈ Ioo a b, Y u (γ (A u - A s)) = ρ u • G (γ (A u - A s)))
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ((s, t), γ 0) ∈ timeDependentFlowDomain Y ∧
      timeDependentFlowOf Y s t (γ 0) = γ (A t - A s) := by
  have h (u : ℝ) (hu : u ∈ Ioo a b) : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ γ (A u - A s)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y u (γ (A u - A s)))) := by
    have hcomp := (hγ _ (mem_image_of_mem _ hu)).comp u
      ((hA u hu).sub_const (A s)).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
      (mapsTo_image (fun v ↦ A v - A s) (Ioo a b))
    rw [ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] at hcomp
    rw [hYG u hu, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton,
      ← ContinuousLinearMap.toSpanSingleton_comp_toSpanSingleton]
    exact hcomp.hasMFDerivAt (isOpen_Ioo.mem_nhds hu)
  simpa only [sub_self] using And.intro (mem_timeDependentFlowDomain_of_hasMFDerivAt h hs ht)
    (timeDependentFlowOf_eq_of_hasMFDerivAt (fun _ _ ↦ hY.contMDiffAt) h hs ht)

/-- **Comparison with the autonomous flow across one window.** Suppose the jointly `C¹` field
`Y` satisfies `Y w = ρ w • G` and `A' = ρ` on `(a, b)`, with `s, t ∈ (a, b)`. Assume the
autonomous flow from `p` is defined at every nonzero time `A w - A s` sampled by this window.
Then the flow of `Y` from `s` to `t` is defined at `p` and equals the flow of `G` for time
`A t - A s`. A nonzero rate at one time determines `G` from a time slice of `Y`. If the rate
vanishes throughout the window, the two maps fix `p` and no autonomous solution is required,
even at time zero. -/
theorem _root_.ContMDiff.timeDependentFlowOf_eq_flowOf_of_eq_smul
    {G : (x : M) → TangentSpace I x}
    {A ρ : ℝ → ℝ} {a b s t : ℝ} (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b)
    (p : M) (h : ∀ w ∈ Ioo a b, HasDerivAt A (ρ w) w ∧ Y w = ρ w • G ∧
      (A w ≠ A s → (A w - A s, p) ∈ flowDomain G)) :
    ((s, t), p) ∈ timeDependentFlowDomain Y ∧
      timeDependentFlowOf Y s t p = flowOf G (A t - A s) p := by
  by_cases hρ : ∀ u ∈ Ioo a b, ρ u = 0
  · have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (h u hu).1.differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (h u hu).1.deriv.trans (hρ u hu)) ht hs
    rw [he, sub_self, flowOf_zero]
    exact hY.timeDependentFlowOf_eq_of_eq_smul (γ := fun _ ↦ p) (G := 0)
      ((isMIntegralCurve_const (v := 0) (x := p) rfl).isMIntegralCurveOn _)
      (fun w hw ↦ (h w hw).1) (fun w hw ↦ by simp [(h w hw).2.1, hρ w hw])
      hs ht
  push Not at hρ
  obtain ⟨u, hu, hne⟩ := hρ
  have hslice : CMDiff 1 (T% (Y u)) := hY.comp (contMDiff_const.prodMk contMDiff_id)
  have hG : CMDiff 1 (T% G) := by
    rw [show G = (ρ u)⁻¹ • Y u by rw [(h u hu).2.1, inv_smul_smul₀ hne]]
    exact hslice.const_smul_section
  have hdom (w : ℝ) (hw : w ∈ Ioo a b) : (A w - A s, p) ∈ flowDomain G := by
    by_cases he : A w = A s
    · rw [he, sub_self]
      obtain ⟨v, hv, hv'⟩ : ∃ v ∈ Ioo a b, A v ≠ A s := by
        by_contra! hc
        exact hne ((h u hu).1.eq_zero_of_eventually_const (c := A s)
          (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hu) hc))
      exact mem_flowDomain_zero_of_mem ((h v hv).2.2 hv')
    exact (h w hw).2.2 he
  simpa only [flowOf_zero] using hY.timeDependentFlowOf_eq_of_eq_smul
    ((isMIntegralCurveOn_flowOf hG p).mono (image_subset_iff.mpr fun w hw ↦ hdom w hw))
    (fun w hw ↦ (h w hw).1) (fun w hw ↦ congrFun (h w hw).2.1 _) hs ht

/-- **The time-dependent flow across consecutive windows is an ordered flow.** Suppose the
jointly `C¹` field `Y` equals `ρ i w • G i` on an open interval containing `u (i + 1)` and `u i`,
where `A i` is an antiderivative of `ρ i`. Assume `G i` has trajectories from every point for all
nonzero times `A i w - A i (u (i + 1))` sampled on this interval. If the rate vanishes throughout
a window, the corresponding field can be arbitrary. Then the flow from
`u k` to `u 0` is the ordered flow of the fields `G i` for the times `A i (u i) - A i (u (i + 1))`.
For `k > 0` the flow is defined at every point, with `G (k - 1)` running first and `G 0` last.
For `k = 0` both maps are the identity even if the flow domain is empty. -/
theorem _root_.ContMDiff.timeDependentFlowOf_eq_orderedFlowOf {k : ℕ}
    {G : Fin k → (x : M) → TangentSpace I x}
    {u : Fin (k + 1) → ℝ} {A ρ : Fin k → ℝ → ℝ}
    (hwin : ∀ i, ∃ a b, u i.succ ∈ Ioo a b ∧ u i.castSucc ∈ Ioo a b ∧
      ∀ w ∈ Ioo a b, HasDerivAt (A i) (ρ i w) w ∧ Y w = ρ i w • G i ∧
        (A i w ≠ A i (u i.succ) → ∀ p, (A i w - A i (u i.succ), p) ∈ flowDomain (G i))) :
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
    exact ⟨fun h ↦ (lt_irrefl _ h).elim, by
      simp only [orderedFlowOf_of_fin_zero, id]
      exact timeDependentFlowOf_self Y _ x⟩
  | succ k ih =>
    intro x
    obtain ⟨a, b, h1, h0, hab⟩ := hwin 0
    have htail := ih (u := fun j ↦ u j.succ)
      (A := fun i ↦ A i.succ) (ρ := fun i ↦ ρ i.succ) (fun i ↦ by
        simpa only [Fin.succ_castSucc] using hwin i.succ) x
    simp only [Fin.succ_last, Fin.succ_zero_eq_one, Nat.succ_eq_add_one] at htail
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0 h1 hab
    have hhead (p : M) := hY.timeDependentFlowOf_eq_flowOf_of_eq_smul h1 h0 p
      (fun w hw ↦ ⟨(hab w hw).1, (hab w hw).2.1, fun he ↦ (hab w hw).2.2 he p⟩)
    have hmem : ((u (Fin.last (k + 1)), u 1), x) ∈ timeDependentFlowDomain Y := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact mem_timeDependentFlowDomain_self_of_mem (hhead x).1
      exact htail.1 hk
    obtain ⟨hm, he⟩ := timeDependentFlowOf_trans_of_mem hY hmem (hhead _).1
    refine ⟨fun _ ↦ hm, ?_⟩
    rw [← he, (hhead _).2, htail.2, orderedFlowOf_succ, comp_apply]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_castSucc]

end TauCeti
