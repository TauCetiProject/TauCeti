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

Let `Y` be a jointly `C¹` time-dependent vector field on a Hausdorff manifold `M` and `γ` an
integral curve of an autonomous field `G`. On an open time interval `(a, b)` let `A` be an
antiderivative of `ρ`. For `s, t ∈ (a, b)`, the time-dependent flow of `Y` from `s` to `t` sends
`γ 0` to `γ (A t - A s)` if `Y u` agrees with `ρ u • G` at `γ (A u - A s)` throughout this
interval (`TauCeti.timeDependentFlowOf_eq_of_eq_smul`). Indeed, `u ↦ γ (A u - A s)` solves
the time-dependent equation. No solution through any other point is needed.

Now assume `Y` has complete suspension and on each of finitely many consecutive windows it is
a time-dependent multiple of a complete `C¹` field everywhere on `M`. If the windows carry the
fields `G (k - 1), …, G 0` in this order, the flow across all the windows is the ordered
flow `ψ^(G 0)_(τ 0) ∘ ⋯ ∘ ψ^(G (k-1))_(τ (k-1))` (`TauCeti.orderedFlowOf`), where `τ i` is the
increase of the antiderivative across the window of `G i`
(`TauCeti.timeDependentFlowOf_eq_orderedFlowOf`). This is how a time-dependent field realizes a
prescribed ordered flow, for instance inside the slab of a continuation field.

## Main results

* `TauCeti.timeDependentFlowOf_eq_of_eq_smul`: rescaling an integral curve of `G` by the
  antiderivative gives a trajectory of `Y` when the fields agree after rescaling along the curve.
* `TauCeti.timeDependentFlowOf_eq_orderedFlowOf`: with complete suspension, across consecutive
  windows of complete `C¹` fields `G i`, the time-dependent flow is their ordered flow.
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

/-- **The time-dependent flow across a window of a rescaled field.** Let `γ` be an integral
curve of `G` and let `A' = ρ` on `(a, b)`, with `s, t ∈ (a, b)`. Suppose `Y` is jointly `C¹`
and `Y u` agrees with `ρ u • G` at `γ (A u - A s)` throughout the interval. Then the flow of `Y`
from `s` to `t` sends `γ 0` to `γ (A t - A s)`. -/
theorem timeDependentFlowOf_eq_of_eq_smul {G : (x : M) → TangentSpace I x} {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ G) {A ρ : ℝ → ℝ} {a b s t : ℝ}
    (hA : ∀ u ∈ Ioo a b, HasDerivAt A (ρ u) u)
    (hYG : ∀ u ∈ Ioo a b, Y u (γ (A u - A s)) = ρ u • G (γ (A u - A s)))
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) :
    timeDependentFlowOf Y s t (γ 0) = γ (A t - A s) := by
  have h (u : ℝ) (hu : u ∈ Ioo a b) : HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u ↦ γ (A u - A s)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y u (γ (A u - A s)))) := by
    have hcomp := (hγ (A u - A s)).comp u ((hA u hu).sub_const (A s)).hasFDerivAt.hasMFDerivAt
    have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (Y u (γ (A u - A s))) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (G (γ (A u - A s))) ∘L .toSpanSingleton ℝ (ρ u) := by
      ext
      simp [hYG u hu]
    rw [heq]
    exact hcomp
  simpa only [sub_self] using timeDependentFlowOf_eq_of_hasMFDerivAt hY h hs ht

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
    have htail := ih (fun i ↦ hG i.succ) (fun i ↦ hGc i.succ) (u := fun j ↦ u j.succ)
      (A := fun i ↦ A i.succ) (ρ := fun i ↦ ρ i.succ) fun i ↦ by
        simpa only [Fin.succ_castSucc] using hwin i.succ
    simp only [Fin.succ_last, Fin.succ_zero_eq_one, Nat.succ_eq_add_one] at htail
    -- Flow across the windows of `G k, …, G 1`, and then across the window of `G 0`.
    rw [← timeDependentFlowOf_trans hYc hY (u (Fin.last (k + 1))) (u 1), htail, orderedFlowOf_succ,
      comp_apply]
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.succ_castSucc] at h0 h1 ⊢
    have h (p : M) := timeDependentFlowOf_eq_of_eq_smul hY
      ((hGc 0).isMIntegralCurve_flowOf (hG 0) p) (fun w hw ↦ (hab w hw).1)
      (fun w hw ↦ congrFun (hab w hw).2 _) h1 h0
    simp only [flowOf_zero] at h
    exact h _

end TauCeti
