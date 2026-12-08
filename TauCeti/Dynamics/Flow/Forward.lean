/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Interval
public import TauCeti.Topology.MetricSpace.LogLipschitz
import TauCeti.Dynamics.Flow.LogLipschitz

/-!
# Flows on a half-line

A flow on `[a, b]` (`TauCeti.IsFlowOn`) restricts to every shorter interval `[a, b']`, and a map
that agrees with a flow on `[a, b]` is again a flow there. A field that is continuous in time and
log-Lipschitz in space on the half-line `[a, ∞)`, with a uniform constant, has a single map that is
a flow on `[a, b]` for every `b`: the flows on the intervals `[a, b]` agree where they overlap, by
uniqueness, and glue. The trajectories of a flow of a field bounded by `V` are `V`-Lipschitz in
time.

## Main results

* `TauCeti.IsFlowOn.mono`, `TauCeti.IsFlowOn.congr`, `TauCeti.IsFlowOn.congr_field`: restriction,
  change of the map, change of the field.
* `TauCeti.IsFlowOn.dist_le_mul`: trajectories are Lipschitz in time.
* `TauCeti.exists_forall_isFlowOn_of_logLipschitzWith`: a log-Lipschitz field on `[a, ∞)` has a
  flow on every `[a, b]`.
-/

public section

open Function Set
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v w φ ψ : ℝ → E → E} {a b b' : ℝ}

namespace IsFlowOn

/-- A flow on `[a, b]` is a flow on `[a, b']` for every `b' ≤ b`. -/
theorem mono (hφ : IsFlowOn v φ a b) (hb : b' ≤ b) : IsFlowOn v φ a b' :=
  ⟨hφ.initial, fun x ↦ (hφ.isIntegralCurveOn x).mono (Icc_subset_Icc_right hb)⟩

/-- A map that starts at the identity and agrees with a flow on `[a, b]` is a flow on `[a, b]`. -/
theorem congr (hφ : IsFlowOn v φ a b) (hψ : ∀ x, ψ a x = x) (h : EqOn ψ φ (Icc a b)) :
    IsFlowOn v ψ a b where
  initial := hψ
  isIntegralCurveOn x t ht := by
    change HasDerivWithinAt (ψ · x) (v t (ψ t x)) (Icc a b) t
    rw [show ψ t x = φ t x from congrFun (h ht) x]
    exact (hφ.isIntegralCurveOn x t ht).congr_of_mem (fun s hs ↦ congrFun (h hs) x) ht

/-- A flow of `v` on `[a, b]` is a flow of every field that agrees with `v` on `[a, b]`. -/
theorem congr_field (hφ : IsFlowOn v φ a b) (h : ∀ s ∈ Icc a b, w s = v s) :
    IsFlowOn w φ a b where
  initial := hφ.initial
  isIntegralCurveOn x t ht := by
    rw [h t ht]
    exact hφ.isIntegralCurveOn x t ht

/-- The trajectories of a flow of a field bounded by `V` on `[a, b]` are `V`-Lipschitz in time on
`[a, b]`. -/
theorem dist_le_mul {V : ℝ} (hφ : IsFlowOn v φ a b) (hV : ∀ s ∈ Icc a b, ∀ y, ‖v s y‖ ≤ V)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (x : E) :
    dist (φ s x) (φ t x) ≤ V * |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]
    exact this ht hs (le_of_not_ge hst)
  have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r hr ↦ (hφ.isIntegralCurveOn x).mono hsub r hr)
    (fun r hr ↦ hV r (hsub (Ico_subset_Icc_self hr)) _) t ⟨hst, le_rfl⟩
  rwa [dist_comm, dist_eq_norm, abs_of_nonpos (sub_nonpos.2 hst), neg_sub]

end IsFlowOn

/-- **Flows on a half-line.** On a Banach space, a field which is continuous in time on `[a, ∞)`
and log-Lipschitz in space there, with a uniform constant, has a map that is a flow on `[a, b]` for
every `b`. -/
theorem exists_forall_isFlowOn_of_logLipschitzWith [CompleteSpace E] {C : ℝ≥0}
    (hcont : ∀ x, ContinuousOn (v · x) (Ici a)) (hLL : ∀ s ∈ Ici a, LogLipschitzWith C (v s)) :
    ∃ φ : ℝ → E → E, ∀ b, IsFlowOn v φ a b := by
  have hLL' (b s : ℝ) (hs : s ∈ Icc a b) : LogLipschitzWith C (v s) := hLL s hs.1
  -- For each `b` choose a flow `ψ b` on `[a, b]`, and follow `ψ t` at time `t`.
  choose ψ hψ using fun b ↦ exists_isFlowOn_of_logLipschitzWith
    (fun x ↦ (hcont x).mono Icc_subset_Ici_self) (hLL' b)
  refine ⟨fun t ↦ ψ t t, fun b ↦ (hψ b).congr (hψ a).initial fun t ht ↦ ?_⟩
  exact (((hψ b).mono ht.2).eqOn_of_logLipschitzWith (hLL' t) (hψ t) ⟨ht.1, le_rfl⟩).symm

end TauCeti
