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

Let `Y` be a jointly `C¹` time-dependent vector field on a Hausdorff manifold `M`. On an open
interval `(a, b)` let `A` be an antiderivative of `ρ` and take `s, t ∈ (a, b)`. Suppose that for
each `u ∈ (a, b)` a curve `γ` solves the autonomous equation for `G` near time `A u - A s` and
`Y u` agrees with `ρ u • G` at `γ (A u - A s)`. The time-dependent flow from `s` to `t` is then
defined at `γ 0` and sends it to `γ (A t - A s)` (`TauCeti.timeDependentFlowOf_eq_of_eq_smul`).
Indeed, `u ↦ γ (A u - A s)` solves the time-dependent equation.

Now suppose that on consecutive windows `Y` is a time-dependent multiple of the `C¹` fields
`G (k - 1), …, G 0`, in this order. If the autonomous flows are defined at every point for the
times sampled by their respective windows, the flow across all the windows is the ordered
flow `ψ^(G 0)_(τ 0) ∘ ⋯ ∘ ψ^(G (k-1))_(τ (k-1))` (`TauCeti.orderedFlowOf`), where `τ i` is the
increase of the antiderivative across the window of `G i`
(`TauCeti.timeDependentFlowOf_eq_orderedFlowOf`). This is how a time-dependent field realizes a
prescribed ordered flow, for instance inside the slab of a continuation field.

## Main results

* `TauCeti.timeDependentFlowOf_eq_of_eq_smul`: existence and the flow formula on one window
  from a single rescaled solution.
* `TauCeti.timeDependentFlowOf_eq_orderedFlowOf`: the formula across consecutive windows,
  without assuming completeness of the suspension.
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
with `s, t ∈ (a, b)`. For every `u` in that interval suppose `γ` solves the equation for `G` near
`A u - A s` and the jointly `C¹` field `Y u` agrees with `ρ u • G` at `γ (A u - A s)`. Then the
flow of `Y` from `s` to `t` is defined at `γ 0` and sends it to `γ (A t - A s)`. -/
theorem timeDependentFlowOf_eq_of_eq_smul {G : (x : M) → TangentSpace I x} {γ : ℝ → M}
    {A ρ : ℝ → ℝ} {a b s t : ℝ} (hγ : ∀ u ∈ Ioo a b, IsMIntegralCurveAt γ G (A u - A s))
    (hA : ∀ u ∈ Ioo a b, HasDerivAt A (ρ u) u)
    (hYG : ∀ u ∈ Ioo a b, Y u (γ (A u - A s)) = ρ u • G (γ (A u - A s)))
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    ((s, t), γ 0) ∈ timeDependentFlowDomain Y ∧
      timeDependentFlowOf Y s t (γ 0) = γ (A t - A s) := by
  have h (u : ℝ) (hu : u ∈ Ioo a b) : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ γ (A u - A s)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y u (γ (A u - A s)))) := by
    have hcomp := (hγ u hu).hasMFDerivAt.comp u
      ((hA u hu).sub_const (A s)).hasFDerivAt.hasMFDerivAt
    have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (Y u (γ (A u - A s))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (G (γ (A u - A s))) ∘L .toSpanSingleton ℝ (ρ u) := by
      ext
      simp [hYG u hu]
    rw [heq]
    exact hcomp
  simpa only [sub_self] using And.intro (mem_timeDependentFlowDomain_of_hasMFDerivAt h hs ht)
    (timeDependentFlowOf_eq_of_hasMFDerivAt hY h hs ht)

/-- **The time-dependent flow across consecutive windows is an ordered flow.** Suppose the
jointly `C¹` field `Y` equals `ρ i w • G i` on an open interval containing `u (i + 1)` and `u i`,
where `A i` is an antiderivative of `ρ i`. Assume the `C¹` field `G i` has trajectories from every
point for all times `A i w - A i (u (i + 1))` sampled on this interval. Then the flow from
`u k` to `u 0` is the ordered flow of the fields `G i` for the times `A i (u i) - A i (u (i + 1))`.
The field `G (k - 1)` runs first, and `G 0` last. -/
theorem timeDependentFlowOf_eq_orderedFlowOf {k : ℕ} {G : Fin k → (x : M) → TangentSpace I x}
    (hG : ∀ i, ContMDiff I I.tangent 1 fun x ↦ (⟨x, G i x⟩ : TangentBundle I M))
    {u : Fin (k + 1) → ℝ} {A ρ : Fin k → ℝ → ℝ}
    (hwin : ∀ i, ∃ a b, u i.succ ∈ Ioo a b ∧ u i.castSucc ∈ Ioo a b ∧
      ∀ w ∈ Ioo a b, HasDerivAt (A i) (ρ i w) w ∧ Y w = ρ i w • G i ∧
        ∀ p, (A i w - A i (u i.succ), p) ∈ flowDomain (G i)) :
    timeDependentFlowOf Y (u (Fin.last k)) (u 0) =
      orderedFlowOf G fun i ↦ A i (u i.castSucc) - A i (u i.succ) := by
  -- With no windows, the time map is the identity even if its domain is empty.
  suffices ∀ x, (u (Fin.last k) ≠ u 0 → ((u (Fin.last k), u 0), x) ∈ timeDependentFlowDomain Y) ∧
      timeDependentFlowOf Y (u (Fin.last k)) (u 0) x =
        orderedFlowOf G (fun i ↦ A i (u i.castSucc) - A i (u i.succ)) x from
    funext fun x ↦ (this x).2
  induction k with
  | zero =>
    intro x
    exact ⟨fun h ↦ (h rfl).elim, by
      simp only [orderedFlowOf_of_fin_zero, id]
      exact timeDependentFlowOf_self Y _ x⟩
  | succ k ih =>
    intro x
    obtain ⟨a, b, h1, h0, hab⟩ := hwin 0
    have htail := ih (fun i ↦ hG i.succ) (u := fun j ↦ u j.succ)
      (A := fun i ↦ A i.succ) (ρ := fun i ↦ ρ i.succ) (fun i ↦ by
        simpa only [Fin.succ_castSucc] using hwin i.succ) x
    simp only [Fin.succ_last, Fin.succ_zero_eq_one, Nat.succ_eq_add_one] at htail
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0 h1 hab
    have hhead (p : M) := timeDependentFlowOf_eq_of_eq_smul hY
      (γ := fun t ↦ flowOf (G 0) t p)
      (fun w hw ↦ isMIntegralCurveAt_flowOf (hG 0) ((hab w hw).2.2 p))
      (fun w hw ↦ (hab w hw).1) (fun w hw ↦ congrFun (hab w hw).2.1 _) h1 h0
    simp only [flowOf_zero] at hhead
    have hmem : ((u (Fin.last (k + 1)), u 1), x) ∈ timeDependentFlowDomain Y := by
      by_cases he : u (Fin.last (k + 1)) = u 1
      · rw [he]
        exact mem_timeDependentFlowDomain_self_of_mem (hhead x).1
      exact htail.1 he
    obtain ⟨hm, he⟩ := timeDependentFlowOf_trans_of_mem hY hmem (hhead _).1
    refine ⟨fun _ ↦ hm, ?_⟩
    rw [← he, (hhead _).2, htail.2, orderedFlowOf_succ, comp_apply]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_castSucc]

end TauCeti
