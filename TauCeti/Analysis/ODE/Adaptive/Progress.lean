/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import TauCeti.Analysis.ODE.Adaptive.Run
public import TauCeti.Algebra.Order.Floor.Semifield
public import TauCeti.Algebra.Order.Ring.Basic

import Mathlib.Tactic.Linarith

/-!
# Finite progress of capped adaptive stepping

Uniform small-step acceptance and a preserved positive proposal bound force the native
adaptive run to reach its endpoint within an explicit number of transitions. The indicator
need not be monotone. The run, accepted-step search and mesh identities are supplied by
`TauCeti.Analysis.ODE.Adaptive.Run`.
-/

public section

namespace TauCeti

variable {E : Type*}

/-- Collect the first-acceptance witness and all bounds used by a preterminal transition. -/
private theorem acceptedStep_preterminal {indicator : ℝ → E → ℝ → ℝ}
    {θ T δ m : ℝ} {s : AdaptiveState E}
    (hθ : 0 < θ) (hθ1 : θ < 1) (hm : 0 < m) (hmθδ : m ≤ θ * δ)
    (hms : m ≤ s.proposal) (ht : s.time < T)
    (hsmall : ∀ h, 0 < h → h ≤ s.firstTrial T → h ≤ δ →
      indicator s.time s.value h ≤ 1) :
    ∃ r, FirstAccepted (indicator s.time s.value) 1 θ (s.firstTrial T) r ∧
      acceptedStep indicator θ T s = θ ^ r * s.firstTrial T ∧
      0 < acceptedStep indicator θ T s ∧
      acceptedStep indicator θ T s ≤ s.firstTrial T ∧
      (s.time + acceptedStep indicator θ T s = T ∨ m ≤ acceptedStep indicator θ T s) := by
  have hδ : 0 < δ := pos_of_mul_pos_right (hm.trans_le hmθδ) hθ.le
  have hH : 0 < s.firstTrial T := AdaptiveState.firstTrial_pos (hm.trans_le hms) ht
  obtain ⟨r, hr, hstep⟩ := acceptedStep_spec_of_small hθ hθ1 ht (hm.trans_le hms) hδ hsmall
  have hclip : acceptedStep indicator θ T s ≤ s.firstTrial T :=
    hstep ▸ mul_le_of_le_one_left hH.le (pow_le_one₀ hθ.le hθ1.le)
  have hlower : min (s.firstTrial T) (θ * δ) ≤ acceptedStep indicator θ T s :=
    hstep ▸ hr.min_le_pow_mul hθ.le hθ1.le hsmall
  refine ⟨r, hr, hstep, hstep ▸ mul_pos (pow_pos hθ _) hH, hclip, ?_⟩
  by_cases hrem : m ≤ T - s.time
  · have hfirst : m ≤ s.firstTrial T := by
      rw [AdaptiveState.firstTrial_def]
      exact le_min hms hrem
    exact Or.inr ((le_min hfirst hmθδ).trans hlower)
  · have hshort : T - s.time < m := lt_of_not_ge hrem
    have htrial : s.firstTrial T = T - s.time := by
      rw [AdaptiveState.firstTrial_def]
      exact min_eq_right (hshort.le.trans hms)
    have hscale : T - s.time ≤ θ * δ := hshort.le.trans hmθδ
    have hle : acceptedStep indicator θ T s ≤ T - s.time := htrial ▸ hclip
    have hge : T - s.time ≤ acceptedStep indicator θ T s := by
      simpa only [htrial, min_eq_left hscale] using hlower
    exact Or.inl (by linarith only [hle, hge])

variable [AddCommGroup E] [Module ℝ E]

/-- Uniform small-step acceptance and bounded, nonshrinking proposals force completion
within the stated step bound. Every preterminal step is positive, admissible and first
accepted after finitely many trials; every nonfinal step has length at least `m`.
The acceptance and proposal hypotheses concern the actual reachable states. -/
theorem exists_le_adaptiveRun_time_eq {Φ : ℝ → E → ℝ → E}
    {proposal indicator : ℝ → E → ℝ → ℝ} {θ Hmax T δa δg κ m : ℝ} {s : AdaptiveState E}
    (hθ : 0 < θ) (hθ1 : θ < 1) (hκ : 0 ≤ κ)
    (hm : 0 < m) (hmH : m ≤ Hmax) (hms : m ≤ s.proposal)
    (hmθδa : m ≤ θ * δa) (hmκδg : m ≤ κ * δg) (hsT : s.time ≤ T)
    (hsmall : ∀ k h, 0 < h →
      h ≤ (adaptiveRun Φ indicator proposal θ T Hmax s k).firstTrial T →
      h ≤ δa → indicator (adaptiveRun Φ indicator proposal θ T Hmax s k).time
        (adaptiveRun Φ indicator proposal θ T Hmax s k).value h ≤ 1)
    (hproposal : ∀ k h, (adaptiveRun Φ indicator proposal θ T Hmax s k).time < T →
      let q := adaptiveRun Φ indicator proposal θ T Hmax s k
      0 < h → h ≤ q.firstTrial T → indicator q.time q.value h ≤ 1 →
      κ * h ≤ proposal q.time q.value h ∧
        (h ≤ δg → h ≤ proposal q.time q.value h)) :
    ∃ k ≤ ⌈(T - s.time) / m⌉₊ + 1,
      (adaptiveRun Φ indicator proposal θ T Hmax s k).time = T ∧
      ∀ j, (adaptiveRun Φ indicator proposal θ T Hmax s j).time < T →
        let q := adaptiveRun Φ indicator proposal θ T Hmax s j
        let h := acceptedStep indicator θ T q
        ∃ r, FirstAccepted (indicator q.time q.value) 1 θ (q.firstTrial T) r ∧
          h = θ ^ r * q.firstTrial T ∧ 0 < h ∧ h ≤ q.firstTrial T ∧
          ((adaptiveRun Φ indicator proposal θ T Hmax s (j + 1)).time < T → m ≤ h) := by
  let q := adaptiveRun Φ indicator proposal θ T Hmax s
  have hqsucc (k : ℕ) : q (k + 1) =
      adaptiveTransition Φ indicator proposal θ T Hmax (q k) := adaptiveRun_succ _ _ _ _ _ _ _ k
  have hinv (k : ℕ) : (q k).time ≤ T ∧ ((q k).time < T → m ≤ (q k).proposal) := by
    induction k with
    | zero => simpa only [q, adaptiveRun_zero] using And.intro hsT (fun _ ↦ hms)
    | succ k hk =>
      rw [hqsucc]
      by_cases ht : (q k).time < T
      · obtain ⟨r, hr, hstep, hpos, hclip, hfinal⟩ :=
          acceptedStep_preterminal hθ hθ1 hm hmθδa (hk.2 ht) ht (hsmall k)
        have hp := hproposal k _ ht hpos hclip (by rw [hstep]; exact hr.indicator_le)
        rw [adaptiveTransition_of_lt ht]
        refine ⟨by linarith [hclip.trans ((q k).firstTrial_le_sub T)], fun hnext ↦ ?_⟩
        have hmh : m ≤ acceptedStep indicator θ T (q k) :=
          hfinal.resolve_left (by intro heq; exact hnext.ne heq)
        exact le_min_of_le_of_mul_le hκ hmH hmh hmκδg hp.1 hp.2
      · simpa only [adaptiveTransition_of_le (le_of_not_gt ht)] using hk
  have hq0 : (q 0).time = s.time := by simp only [q, adaptiveRun_zero]
  have hhit : ∃ k ≤ ⌈(T - s.time) / m⌉₊ + 1, (q k).time = T := by
    rw [← hq0]
    apply exists_le_eq_of_forall_lt_imp_eq_or_add_le hm (fun k ↦ (hinv k).1)
    intro k ht
    obtain ⟨_, _, _, _, _, hfinal⟩ :=
      acceptedStep_preterminal hθ hθ1 hm hmθδa ((hinv k).2 ht) ht (hsmall k)
    rw [hqsucc, time_adaptiveTransition_of_lt ht]
    exact hfinal.imp_right (fun h ↦ by linarith)
  obtain ⟨k, hk, heq⟩ := hhit
  refine ⟨k, hk, heq, ?_⟩
  intro j ht
  obtain ⟨r, hr, hstep, hpos, hclip, hfinal⟩ :=
    acceptedStep_preterminal hθ hθ1 hm hmθδa ((hinv j).2 ht) ht (hsmall j)
  refine ⟨r, hr, hstep, hpos, hclip, ?_⟩
  intro hnext
  apply hfinal.resolve_left
  rw [adaptiveRun_succ, time_adaptiveTransition_of_lt ht] at hnext
  exact hnext.ne

end TauCeti
