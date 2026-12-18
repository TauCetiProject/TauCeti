/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Ordered
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete

/-!
# Time-dependent flows across windows of rescaled autonomous fields

Let `Y` be a `C¹` time-dependent vector field on a manifold `M`. Suppose that on an open interval
of times `(a, b)` it is a time-dependent multiple of an autonomous field `G`,
`Y u = ρ u • G` for `u ∈ (a, b)`, and let `A` be an antiderivative of `ρ` there. Then between two
times `s` and `t` of the interval, the time-dependent flow of `Y` is the flow of `G` for the time
`A t - A s` (`TauCeti.timeDependentFlowOf_eq_of_eq_smul`): the curve `u ↦ φ (A u - A s) x` of the
flow `φ` of `G` has velocity `A' u • G = Y u` there. The flow `φ` only has to consist of
integral curves of `G` starting at the identity, so this applies both to `TauCeti.flowOf` of a
complete field and to the flow of an adapted pseudo-gradient.

Running through finitely many such windows one after the other composes the flows. If the
consecutive windows carry the fields `G (k - 1), …, G 0`, in this order of time, the
time-dependent flow from the start of the first window to the end of the last one is the ordered
flow `ψ^(G 0)_(τ 0) ∘ ⋯ ∘ ψ^(G (k-1))_(τ (k-1))` (`TauCeti.orderedFlowOf`), where `τ i` is the
increase of the antiderivative across the window of `G i`
(`TauCeti.timeDependentFlowOf_eq_orderedFlowOf`). This is how a time-dependent field realizes a
prescribed ordered flow, for instance inside the slab of a continuation field.

## Main results

* `TauCeti.timeDependentFlowOf_eq_of_eq_smul`: across a window where `Y u = ρ u • G`, the
  time-dependent flow is the flow of `G` for the time `A t - A s`, `A' = ρ`.
* `TauCeti.timeDependentFlowOf_eq_orderedFlowOf`: across consecutive windows of the fields `G i`,
  the time-dependent flow is their ordered flow.
-/

public section

open Function Set
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {Y : ℝ → (x : M) → TangentSpace I x}
  (hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    fun p : ℝ × M ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M))
include hY

/-- **The time-dependent flow across a window of a rescaled field.** If the `C¹` time-dependent
field `Y` is `ρ u • G` at the times `u` of an open interval `(a, b)`, on which `A' = ρ`, then for
times `s` and `t` of the interval the time-dependent flow from `s` to `t` is `φ (A t - A s)`, for
any family `φ` of integral curves of `G` with `φ 0 = id`, such as the flow of `G`. -/
theorem timeDependentFlowOf_eq_of_eq_smul {G : (x : M) → TangentSpace I x} {φ : ℝ → M → M}
    (hφ : ∀ x, IsMIntegralCurve (fun t ↦ φ t x) G) (hφ0 : ∀ x, φ 0 x = x) {A ρ : ℝ → ℝ}
    {a b s t : ℝ} (hA : ∀ u ∈ Ioo a b, HasDerivAt A (ρ u) u)
    (hYG : ∀ u ∈ Ioo a b, Y u = ρ u • G) (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (x : M) :
    timeDependentFlowOf Y s t x = φ (A t - A s) x := by
  -- The curve `u ↦ φ (A u - A s) x` runs along `G` at the speed `A' = ρ`, so it solves `Y`.
  have hγ (u : ℝ) (hu : u ∈ Ioo a b) : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ φ (A u - A s) x) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y u (φ (A u - A s) x))) := by
    have hcomp := (hφ x (A u - A s)).comp u ((hA u hu).sub_const (A s)).hasFDerivAt.hasMFDerivAt
    have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (Y u (φ (A u - A s) x)) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (G (φ (A u - A s) x)) ∘L .toSpanSingleton ℝ (ρ u) := by
      ext
      simp [hYG u hu]
    rw [heq]
    exact hcomp
  simpa [hφ0] using timeDependentFlowOf_eq_of_hasMFDerivAt hY hγ hs ht

/-- **The time-dependent flow across consecutive windows is an ordered flow.** Let the `C¹`
time-dependent field `Y`, with complete suspension, be `ρ i u • G i` on an open interval of times
containing `u (i + 1)` and `u i`, on which `A i` is an antiderivative of `ρ i`, for each
`i < k`, where `G i` is a complete `C¹` field. Then the time-dependent flow from the first time
`u k` to the last time `u 0` is the ordered flow of the fields `G i` for the times
`A i (u i) - A i (u (i + 1))`: the field `G (k - 1)` runs first, and `G 0` last. -/
theorem timeDependentFlowOf_eq_orderedFlowOf
    (hYc : IsCompleteVectorField (timeDependentSuspensionField Y)) {k : ℕ}
    {G : Fin k → (x : M) → TangentSpace I x}
    (hG : ∀ i, ContMDiff I I.tangent 1 fun x ↦ (⟨x, G i x⟩ : TangentBundle I M))
    (hGc : ∀ i, IsCompleteVectorField (G i)) {u : Fin (k + 1) → ℝ} {A ρ : Fin k → ℝ → ℝ}
    (hwin : ∀ i, ∃ a b, u i.succ ∈ Ioo a b ∧ u i.castSucc ∈ Ioo a b ∧
      ∀ w ∈ Ioo a b, HasDerivAt (A i) (ρ i w) w ∧ Y w = ρ i w • G i) :
    timeDependentFlowOf Y (u (Fin.last k)) (u 0) =
      orderedFlowOf G fun i ↦ A i (u i.castSucc) - A i (u i.succ) := by
  induction k with
  | zero =>
    funext x
    simp only [orderedFlowOf_of_fin_zero, id]
    exact timeDependentFlowOf_self Y _ x
  | succ k ih =>
    funext x
    obtain ⟨a, b, h1, h0, hab⟩ := hwin 0
    -- The flow lines of the complete field `G 0` are its integral curves.
    have hφ (y : M) : IsMIntegralCurve (fun t ↦ flowOf (G 0) t y) (G 0) := by
      rw [isMIntegralCurve_iff_isMIntegralCurveOn]
      simpa [(hGc 0).mem_flowDomain] using isMIntegralCurveOn_flowOf (hG 0) y
    have htail := ih (fun i ↦ hG i.succ) (fun i ↦ hGc i.succ) (u := fun j ↦ u j.succ)
      (A := fun i ↦ A i.succ) (ρ := fun i ↦ ρ i.succ) fun i ↦ by
        simpa only [Fin.succ_castSucc] using hwin i.succ
    simp only [Fin.succ_last, Fin.succ_zero_eq_one, Nat.succ_eq_add_one] at htail
    -- Flow across the windows of `G k, …, G 1`, and then across the window of `G 0`.
    rw [← timeDependentFlowOf_trans hYc hY (u (Fin.last (k + 1))) (u 1), htail, orderedFlowOf_succ,
      comp_apply]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_castSucc] at h0 h1 ⊢
    exact timeDependentFlowOf_eq_of_eq_smul hY hφ (flowOf_zero (G 0))
      (fun w hw ↦ (hab w hw).1) (fun w hw ↦ (hab w hw).2) h1 h0 _

end TauCeti
