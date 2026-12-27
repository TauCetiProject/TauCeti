/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.PureNash
public import Mathlib.Analysis.Convex.Quasiconvex

/-!
# A one-player game without a pure equilibrium

On the unit interval, `endpointDrop` is quasiconcave but discontinuous at one.
It has no maximizer, so the player always has a profitable deviation.
-/

public section

open Function Set

namespace TauCeti

/-- The identity payoff below one, dropping to zero at the upper endpoint. -/
noncomputable def endpointDrop (t : ℝ) : ℝ := if t < 1 then t else 0

@[simp] theorem endpointDrop_apply (t : ℝ) : endpointDrop t = if t < 1 then t else 0 := (rfl)

/-- Dropping the endpoint preserves quasiconcavity on the unit interval. -/
theorem quasiconcaveOn_endpointDrop : QuasiconcaveOn ℝ (Icc 0 1) endpointDrop := by
  intro r
  rw [convex_iff_ordConnected, ordConnected_iff]
  simp only [endpointDrop_apply, mem_ofPred_eq, mem_Icc, subset_def]
  grind

/-- Every feasible payoff is strictly below another feasible payoff. -/
theorem not_exists_isMaxOn_endpointDrop : ¬ ∃ x ∈ Icc 0 1, IsMaxOn endpointDrop (Icc 0 1) x := by
  rintro ⟨x, hx, hm⟩
  have hb : endpointDrop x ∈ Ico (0 : ℝ) 1 := by
    rw [endpointDrop_apply, mem_Ico]
    split <;> grind
  obtain ⟨t, ht, ht'⟩ := exists_between hb.2
  have hle := isMaxOn_iff.mp hm t ⟨hb.1.trans ht.le, ht'.le⟩
  exact ht.not_ge (by simpa only [endpointDrop_apply, ite_eq_left ht'] using hle)

/-- The endpoint drop makes the payoff discontinuous on the unit interval. -/
theorem not_continuousOn_endpointDrop : ¬ ContinuousOn endpointDrop (Icc 0 1) :=
  fun hc ↦ not_exists_isMaxOn_endpointDrop (isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr zero_le_one) hc)

/-- The one-player game with the endpoint drop has no pure equilibrium. -/
theorem not_isPureNashEquilibrium_endpointDrop (s : Fin 1 → ℝ) :
    ¬ IsPureNashEquilibrium (fun _ ↦ Icc (0 : ℝ) 1) (fun _ q ↦ endpointDrop (q 0)) s := by
  intro hs
  refine not_exists_isMaxOn_endpointDrop ⟨s 0, ?_⟩
  simpa only [mem_argmaxCorr_iff, update_self] using
    isPureNashEquilibrium_iff_forall_mem_argmaxCorr.mp hs 0

end TauCeti
