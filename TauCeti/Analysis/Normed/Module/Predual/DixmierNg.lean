/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Predual.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Analysis.Normed.Module.Dual.Goldstine
import TauCeti.Topology.MapClusterPt

/-!
# The Dixmier–Ng theorem

Let `S` be a set of functionals on a normed space `V` over `ℝ` or `ℂ` that separates the points of
`V`. If the closed unit ball of `V` is compact for pointwise convergence on `S`, then the closed
span of `S` is a predual of `V` (`Submodule.isPredual_topologicalClosure_span`). Conversely, the
closed balls of a space with a predual `P` are compact for pointwise convergence on `P`
(`Submodule.IsPredual.isCompact_image_closedBall`), so this characterizes the preduals
among the subspaces of the dual (`Submodule.isPredual_iff`).

By `Submodule.mem_iff_forall_tendsto_zero`, a predual `P` contains exactly the functionals that are
weak-* continuous at `0` on the unit ball of `V`.

## References

* J. Dixmier, *Sur un théorème de Banach*, Duke Math. J. 15 (1948), 1057–1071.
* K.-F. Ng, *On a theorem of Dixmier*, Math. Scand. 29 (1971), 279–280.
-/

public section

noncomputable section

open Filter Metric NormedSpace Pointwise Topology

namespace Submodule

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- **The Dixmier–Ng theorem.** If the functionals in `S` separate the points of `V`, and the closed
unit ball of `V` is compact for pointwise convergence on `S`, then the closed span of `S` is a
predual of `V`. -/
theorem isPredual_topologicalClosure_span {S : Set (StrongDual 𝕜 V)}
    (hS : ∀ v, (∀ φ ∈ S, φ v = 0) → v = 0)
    (h : IsCompact ((fun v (φ : S) => (φ : StrongDual 𝕜 V) v) '' closedBall 0 1)) :
    IsPredual (span 𝕜 S).topologicalClosure := by
  set P := (span 𝕜 S).topologicalClosure
  have hSP : S ⊆ P := subset_span.trans (le_topologicalClosure _)
  -- Each functional `Φ` on `P` is evaluation at a vector of norm at most `‖Φ‖`.
  have key (Φ : P.SubspaceDual) : ∃ w, ‖w‖ ≤ ‖Φ‖ ∧ evalOn P w = Φ := by
    obtain ⟨Ψ, hΨ, hn⟩ := exists_extension_norm_eq P Φ
    obtain ⟨l, _, hl, ht⟩ := Ψ.exists_neBot_eventually_norm_le_and_tendsto_apply le_rfl
    have hc : IsCompact ((fun v (φ : S) => (φ : StrongDual 𝕜 V) v) '' closedBall 0 ‖Ψ‖) := by
      have hb : closedBall (0 : V) ‖Ψ‖ = (‖Ψ‖ : 𝕜) • closedBall (0 : V) 1 := by
        simp [smul_unitClosedBall]
      convert h.image (continuous_const_smul (‖Ψ‖ : 𝕜)) using 1
      rw [hb, ← Set.image_smul, Set.image_image, Set.image_image]
      simp only [map_smul]
      rfl
    obtain ⟨_, ⟨w, hw, rfl⟩, hwl⟩ := hc.exists_mapClusterPt
      (tendsto_principal.2 <| hl.mono fun v hv => ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩)
    -- `w` and `Ψ` agree on `S`, since both are cluster points there, and hence on the closed span.
    have hle : Set.EqOn (inclusionInDoubleDual 𝕜 V w) Ψ (closure (span 𝕜 S)) :=
      ContinuousLinearMap.eqOn_closure_span fun φ hφ => by
        have := hwl.continuousAt_comp (continuous_apply (⟨φ, hφ⟩ : S)).continuousAt
        rw [dual_def]
        exact (ht φ).mapClusterPt_iff_eq.1 this
    refine ⟨w, (mem_closedBall_zero_iff.1 hw).trans hn.le, ContinuousLinearMap.ext fun φ => ?_⟩
    rw [evalOn_apply, ← hΨ, ← hle φ.property, dual_def]
  refine ⟨isClosed_topologicalClosure _, fun v => (norm_evalOn_le P v).antisymm ?_,
    fun Φ => have ⟨w, _, hw⟩ := key Φ; ⟨w, hw⟩⟩
  obtain ⟨w, hw, hwv⟩ := key (evalOn P v)
  have hv : v - w = 0 := hS _ fun φ hφ => by
    have := DFunLike.congr_fun hwv ⟨φ, hSP hφ⟩
    rw [evalOn_apply, evalOn_apply] at this
    rw [map_sub, this, sub_self]
  exact (congrArg norm (sub_eq_zero.1 hv)).trans_le hw

/-- A subspace `P` of the dual of `V` is a predual of `V` exactly when it is closed, separates the
points of `V`, and the closed unit ball of `V` is compact for pointwise convergence on `P`. -/
theorem isPredual_iff {P : Submodule 𝕜 (StrongDual 𝕜 V)} :
    IsPredual P ↔ IsClosed (P : Set (StrongDual 𝕜 V)) ∧ (∀ v, (∀ φ ∈ P, φ v = 0) → v = 0) ∧
      IsCompact ((fun v (φ : P) => (φ : StrongDual 𝕜 V) v) '' closedBall 0 1) := by
  refine ⟨fun hP => ⟨hP.isClosed, fun v hv => hP.eq_of_forall_mem_apply_eq (by simpa using hv),
    hP.isCompact_image_closedBall 0 1⟩, fun ⟨hc, hs, h⟩ => ?_⟩
  have := isPredual_topologicalClosure_span (S := (P : Set (StrongDual 𝕜 V))) hs h
  rwa [span_eq, hc.submodule_topologicalClosure_eq] at this

end Submodule
