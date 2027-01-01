/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Computability.FriedbergMuchnik.Basic
import TauCeti.Computability.SingleOracle.Trace

/-!
# Regression examples: the original Friedberg–Muchnik construction

These examples exercise the public interface of `TauCeti.Computability.FriedbergMuchnik` from a
downstream module without unfolding stage-machine definitions:

* initial stage sets, column witnesses, inactive restraints, and agreement with `soareMarkers`;
* separation of witness appointment/reappointment stages from attention stages, and disjointness of
  the two constructed c.e. sets;
* label separation of `monitoredInjuryEvents` between even (`R_{2e}`) and odd (`R_{2e+1}`)
  requirements, together with concrete finite-injury bounds at priorities `0`, `1`, and `2`;
* existence of incomparable c.e. sets and Turing degrees strictly between `0` and `0'`;
* the two single-requirement cases of a functional `Φ_e` ignoring its oracle: constantly `1`,
  where `R_{2e}` never requires attention and its witnesses stay out of `A`, and constantly `0`,
  where `R_{2e}` requires attention at every stage whose bounds admit the computation at its
  current witness while that witness is not yet in `A_s`, and its last witness enters `A` while
  `Φ^B_e` gives `0` there, whatever `B` becomes.
-/

open Denumerable TauCeti TauCeti.FriedbergMuchnik TauCeti.Priority TauCeti.Oracle.Single

-- Stage `0` starts with empty approximations, column witnesses `(0, j)`, and inactive restraints,
-- matching Soare's marker recurrence at every priority; stage `0` takes a no-attention `step`.
example (j : ℕ) :
    state 1 = State.init ∧ stage false 0 = ∅ ∧ stage true 0 = ∅ ∧
      witness j 0 = Nat.pair 0 j ∧ restraint j 0 = none ∧
      (witness j 0, restraint j 0) = soareMarkers 0 j :=
  ⟨by rw [state_succ, step_of_attention_eq_none (attention_zero _), state_zero],
    stage_zero false, stage_zero true, witness_zero j, restraint_zero j,
    witness_restraint_eq_soareMarkers 0 j⟩

-- Appointment/reappointment stages never coincide with attention stages, and the two limit sets
-- are disjoint because even and odd priorities enumerate into disjoint pairing columns.
example (j : ℕ) :
    Disjoint (appointmentStages j) (attentionStages action j) ∧
      Disjoint friedbergMuchnikSetA friedbergMuchnikSetB :=
  ⟨disjoint_appointmentStages_attentionStages j,
    disjoint_friedbergMuchnikSetA_friedbergMuchnikSetB⟩

-- Even requirements `R_{2d}` monitor `B` (`true`) while odd requirements `R_{2e+1}` monitor `A`
-- (`false`), so their labelled injury-event sets are disjoint for all `d, e`.
example (d e : ℕ) :
    Disjoint (monitoredInjuryEvents stage monitoredSide restraint (2 * d))
      (monitoredInjuryEvents stage monitoredSide restraint (2 * e + 1)) := by
  refine disjoint_monitoredInjuryEvents_of_target_ne ?_
  simp

-- Concrete finite-injury budgets at priorities `0`, `1`, and `2`.
example :
    injurySet (stage (monitoredSide 0)) restraint 0 = ∅ ∧
      (attentionStages action 1).ncard ≤ 2 ∧
      (monitoredInjuryEvents stage monitoredSide restraint 1).ncard ≤ 1 ∧
      (monitoredInjuryEvents stage monitoredSide restraint 2).ncard ≤ 3 :=
  ⟨injurySet_zero_eq_empty,
    (finite_attentionStages_and_ncard_le 1).2,
    (finite_monitoredInjuryEvents_and_ncard_le 1).2,
    (finite_monitoredInjuryEvents_and_ncard_le 2).2⟩

-- The Friedberg–Muchnik theorem and its Turing-degree form strictly between `0` and `0'`.
example :
    (∃ A B : Set ℕ, REPred (· ∈ A) ∧ REPred (· ∈ B) ∧
      ¬TuringReducible A.oracle B.oracle ∧ ¬TuringReducible B.oracle A.oracle) ∧
    (∃ A B : Set ℕ, REPred (· ∈ A) ∧ REPred (· ∈ B) ∧
      toAntisymmetrization TuringReducible A.oracle ∈
        Set.Ioo (toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle)
          (toAntisymmetrization TuringReducible (∅ : Set ℕ).jump.oracle) ∧
      toAntisymmetrization TuringReducible B.oracle ∈
        Set.Ioo (toAntisymmetrization TuringReducible (∅ : Set ℕ).oracle)
          (toAntisymmetrization TuringReducible (∅ : Set ℕ).jump.oracle) ∧
      ¬(toAntisymmetrization TuringReducible A.oracle ≤
          toAntisymmetrization TuringReducible B.oracle) ∧
      ¬(toAntisymmetrization TuringReducible B.oracle ≤
          toAntisymmetrization TuringReducible A.oracle)) :=
  ⟨friedberg_muchnik, exists_incomparable_ce_turingDegrees_mem_Ioo⟩

-- `Φ_e` ignores its oracle and returns `1` everywhere: `R_{2e}` never requires attention and never
-- acts, and every witness it ever holds stays out of `A` while `Φ^B_e` gives `1` there.
example (e : ℕ) (he : ∀ x, 1 ∈ Code.eval (fun _ => Part.none) (ofNat Code e) x) (s : ℕ) :
    (∀ t d, ¬RequiresAttention (state t) t (2 * e) d) ∧ action s ≠ some (2 * e) ∧
      witness (2 * e) s ∉ friedbergMuchnikSetA ∧
      1 ∈ Code.eval friedbergMuchnikSetB.oracle (ofNat Code e) (witness (2 * e) s) := by
  have hk : 2 * e / 2 = e := by omega
  have h0 : ∀ (Z : Set ℕ) x, 0 ∉ Code.eval Z.oracle (ofNat Code (2 * e / 2)) x := fun Z x h0 =>
    zero_ne_one (Part.mem_unique (hk ▸ h0) (Code.mem_eval_mono_oracle (by simp) (he x)))
  have hA := notMem_set_side_of_forall_zero_notMem_eval h0 (witness_mem_pairColumn (2 * e) s)
  rw [side_two_mul, set_false_eq] at hA
  exact ⟨fun t => not_requiresAttention_of_forall_zero_notMem_eval h0 _ t,
    action_ne_of_forall_zero_notMem_eval h0 s, hA, Code.mem_eval_mono_oracle (by simp) (he _)⟩

-- `Φ_e` ignores its oracle and returns `0` everywhere. At each `x` the query-free computation fits
-- the stage bounds from some stage on. At every stage `s` where it fits at the current witness of
-- `R_{2e}` and this witness is still out of `A_s`, `R_{2e}` requires attention with use `0`, so
-- some `R_j` with `j ≤ 2e` acts.
-- After the higher priorities have stopped acting, the last witness of `R_{2e}` enters `A`, by an
-- action of `R_{2e}`, while `Φ^Z_e` gives `0` there for every `Z`, whatever `B` becomes.
example (e : ℕ) (he : ∀ x, 0 ∈ Code.eval (fun _ => Part.none) (ofNat Code e) x) :
    (∀ x, ∃ s₁, ∀ s ≥ s₁, Code.evalStage (fun _ => none) s (ofNat Code e) x = some ⟨0, 0⟩) ∧
    (∀ s, Code.evalStage (fun _ => none) s (ofNat Code e) (witness (2 * e) s) = some ⟨0, 0⟩ →
      witness (2 * e) s ∉ stage false s →
      RequiresAttention (state s) s (2 * e) ⟨0, 0⟩ ∧ ∃ j ≤ 2 * e, action s = some j) ∧
    ∃ s₀, (∀ s ≥ s₀, ∀ i < 2 * e, action s ≠ some i) ∧
      (∀ s ≥ s₀, witness (2 * e) s = witness (2 * e) s₀) ∧
      witness (2 * e) s₀ ∈ friedbergMuchnikSetA ∧
      (∃ s, action s = some (2 * e) ∧ witness (2 * e) s = witness (2 * e) s₀) ∧
      ∀ Z : Set ℕ, 0 ∈ Code.eval Z.oracle (ofNat Code e) (witness (2 * e) s₀) := by
  have hk : 2 * e / 2 = e := by omega
  refine ⟨fun x => ?_, fun s hrun hx => ?_, ?_⟩
  · obtain ⟨K, hK⟩ := Code.exists_forall_evaln_eq_some_of_mem_eval_none (he x)
    exact Code.exists_forall_evalStage_eq_some (hK _)
  · have hreq := requiresAttention_of_evalStage_none_eq_some (k := 2 * e) (by rwa [hk])
      (by rwa [side_two_mul])
    exact ⟨hreq, exists_le_action_eq_of_requiresAttention hreq⟩
  · obtain ⟨s₀, hno, hw, -⟩ := exists_stabilization_stage (2 * e)
    have hZ : ∀ Z : Set ℕ, 0 ∈ Code.eval Z.oracle (ofNat Code e) (witness (2 * e) s₀) :=
      fun _ => Code.mem_eval_mono_oracle (by simp) (he _)
    have hmem : witness (2 * e) s₀ ∈ FriedbergMuchnik.set (side (2 * e)) := by
      by_contra hx
      exact zero_notMem_eval_of_notMem_set hno hx (by rw [monitoredSide_two_mul, hk]; exact hZ _)
    obtain ⟨s, hs, hws⟩ := mem_enumeratedBy.mp
      ((mem_set_side_iff_mem_enumeratedBy (witness_mem_pairColumn _ _)).mp hmem)
    rw [side_two_mul, set_false_eq] at hmem
    exact ⟨s₀, hno, hw, hmem, ⟨s, hs, hws⟩, hZ⟩

-- Concrete query-free programs: the ordinary constant programs `1` and `0`, translated into
-- oracle programs, satisfy the hypotheses of the two examples above.
example (x : ℕ) :
    1 ∈ Code.eval (fun _ => Part.none)
        (ofNat Code (Encodable.encode (Nat.Partrec.Code.const 1).toSingleOracleCode)) x ∧
      0 ∈ Code.eval (fun _ => Part.none)
        (ofNat Code (Encodable.encode (Nat.Partrec.Code.const 0).toSingleOracleCode)) x := by
  simp [Code.eval_toSingleOracleCode (fun _ => Part.none), Nat.Partrec.Code.eval_const]
