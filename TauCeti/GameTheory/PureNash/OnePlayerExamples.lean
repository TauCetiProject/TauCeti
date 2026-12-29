/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.PureNash
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# One-player games without a pure equilibrium

In a game with one player, a pure Nash equilibrium is a maximizer of the payoff, so a payoff
without a maximizer gives a game without a pure equilibrium. Two such games show that continuity
and compactness cannot be dropped from the Debreu–Glicksberg–Fan theorem
`TauCeti.exists_isPureNashEquilibrium`.

* On the unit interval, `endpointDrop` is quasiconcave but discontinuous at one. It has no
  maximizer, so the player always has a profitable deviation
  (`TauCeti.not_isPureNashEquilibrium_endpointDrop`).
* On the half-open unit interval `[0, 1)`, the payoff equal to the strategy is continuous and
  linear, but every strategy is beaten by the midpoint between it and one
  (`TauCeti.not_isPureNashEquilibrium_Ico`). The strategy set is nonempty, bounded and convex, so
  closedness is the part of compactness that fails
  (`TauCeti.not_forall_exists_isPureNashEquilibrium_of_isBounded`).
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

/-- The one-player game on the half-open unit interval `[0, 1)` whose payoff is the chosen
strategy has no pure equilibrium: the midpoint between a strategy and one is a feasible profitable
deviation. -/
theorem not_isPureNashEquilibrium_Ico (s : Fin 1 → ℝ) :
    ¬ IsPureNashEquilibrium (fun _ ↦ Ico (0 : ℝ) 1) (fun _ q ↦ q 0) s := by
  intro hs
  have hs₀ := hs.strategy_mem 0
  have hle := hs.deviation_le (i := 0) (t := (s 0 + 1) / 2)
    ⟨by linarith [hs₀.1, hs₀.2], by linarith [hs₀.2]⟩
  rw [update_self] at hle
  linarith [hs₀.2]

/-- **Compactness is needed in the Debreu–Glicksberg–Fan theorem.** A game with one player whose
strategy set is nonempty and bounded, whose payoff is continuous on the profiles and quasiconcave
in the player's own strategy, need not have a pure equilibrium: on `[0, 1)`, take the payoff
equal to the strategy. -/
theorem not_forall_exists_isPureNashEquilibrium_of_isBounded :
    ¬ ∀ (S : Fin 1 → Set ℝ) (u : Fin 1 → (Fin 1 → ℝ) → ℝ), (∀ i, (S i).Nonempty) →
      (∀ i, Bornology.IsBounded (S i)) → (∀ i, ContinuousOn (u i) (univ.pi S)) →
      (∀ i, ∀ s ∈ univ.pi S, QuasiconcaveOn ℝ (S i) fun t ↦ u i (update s i t)) →
      ∃ s, IsPureNashEquilibrium S u s := by
  intro h
  obtain ⟨s, hs⟩ := h (fun _ ↦ Ico 0 1) (fun _ q ↦ q 0) (fun _ ↦ nonempty_Ico.2 zero_lt_one)
    (fun _ ↦ Metric.isBounded_Ico 0 1) (fun _ ↦ (continuous_apply 0).continuousOn)
    fun i s _ ↦ by
      obtain rfl := Subsingleton.elim i 0
      simp only [update_self]
      exact monotoneOn_id.quasiconcaveOn (convex_Ico 0 1)
  exact not_isPureNashEquilibrium_Ico s hs

end TauCeti
