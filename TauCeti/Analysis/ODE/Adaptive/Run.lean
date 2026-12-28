/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Adaptive.Rejection
public import TauCeti.Analysis.ODE.OneStep.Basic

/-!
# The adaptive run of a one-step method

An adaptive one-step method integrates `y' = f (t, y)` up to a final time `T` by repeating one
accepted step at a time. From an accepted time `t` and state `u`, with a proposed step `H`, it
tries the steps `θ ^ k * min H (T - t)` for `k = 0, 1, 2, ...` (the proposal clipped at the
remaining time and reduced by a fixed factor `θ` after each rejection), and accepts the first trial
`h` whose normalised error indicator satisfies `w t u h ≤ 1`. Rejected trials change neither the
time nor the state. The accepted step advances to the time `t + h` and the state
`u + h • Φ t u h` for the increment function `Φ` of the method, and the next proposal is
`min Hmax (P t u h)` for a proposal rule `P` evaluated at the accepted trial and a cap `Hmax`. At
the final time the method stops without evaluating anything.

The run is a mathematical sequence of accepted states, not an executable solver: the accepted step
is the first accepted trial when one exists, and `0` otherwise. With the fallback `0` neither the
time nor the state moves; the termination theory of adaptive step selection gives conditions
excluding this case before the final time.

## Main definitions

* `TauCeti.AdaptiveState E`: an accepted time, an accepted state in `E` and a proposed step.
* `TauCeti.AdaptiveState.firstTrial T s`: the proposal of `s` clipped at the remaining time
  `T - s.time`.
* `TauCeti.acceptedStep w θ T s`: the first accepted trial of the geometric rejection loop from `s`,
  or `0` if every trial is rejected.
* `TauCeti.adaptiveTransition Φ w P θ T Hmax s`: one accepted step from `s`, or `s` itself when
  `T ≤ s.time`.
* `TauCeti.adaptiveRun Φ w P θ T Hmax s₀ n`: the `n`-th iterate of the transition from `s₀`.
* `TauCeti.adaptiveStepSeq Φ w P θ T Hmax s₀ n`: the `n`-th accepted step length of the run.

## Main results

* `TauCeti.acceptedStep_eq_of_firstAccepted`, `TauCeti.acceptedStep_spec`,
  `TauCeti.acceptedStep_spec_of_small`: the accepted step is the first accepted trial
  `θ ^ k * s.firstTrial T`, every earlier trial being rejected; it exists in particular when every
  admissible step below some `δ > 0` is accepted.
* `TauCeti.acceptedStep_pos`, `TauCeti.acceptedStep_le_firstTrial`,
  `TauCeti.min_le_acceptedStep`: positivity, the upper bound by the clipped proposal, and the
  lower bound `min (s.firstTrial T) (θ * δ)` of the accepted step.
* `TauCeti.min_le_acceptedStep_of_lt_sub`: an accepted step that does not reach the final time is
  at least `min s.proposal (θ * δ)`.
* `TauCeti.adaptiveTransition_of_le`, `TauCeti.adaptiveRun_eq_of_le_time`,
  `TauCeti.adaptiveRun_time_lt_of_succ`: the run is constant once it reaches the final time.
* `TauCeti.adaptiveRun_time_le`, `TauCeti.monotone_adaptiveRun_time`,
  `TauCeti.adaptiveRun_proposal_nonneg`, `TauCeti.adaptiveRun_proposal_le`: the accepted times
  never pass `T` and do not decrease, and the proposals stay between `0` and the cap `Hmax`.
* `TauCeti.adaptiveStepSeq_nonneg`, `TauCeti.adaptiveStepSeq_le`: the accepted steps lie between
  `0` and the cap `Hmax`.
* `TauCeti.adaptiveRun_time_eq_meshNode`, `TauCeti.adaptiveRun_value_eq_oneStepSeq`: the accepted
  times and states are the mesh nodes and the numerical solution `TauCeti.oneStepSeq` of the
  one-step method for the accepted step sequence.

## References

* E. Süli, *B6.1 Numerical Solution of Differential Equations I: Initial-value problems*,
  lecture notes, University of Oxford, 25 February 2022, Section 5: embedded error estimates and
  local step-size selection. <https://people.maths.ox.ac.uk/suli/nsde.pdf>
* E. Hairer, S. P. Nørsett and G. Wanner, *Solving Ordinary Differential Equations I*,
  2nd edition, Springer, 1993, Section II.4: automatic step size control.
-/

public section

namespace TauCeti

/-- An accepted state of an adaptive one-step method: the accepted time, the accepted state, and
the step proposed for the next trial. -/
@[ext]
structure AdaptiveState (E : Type*) where
  /-- The accepted time. -/
  time : ℝ
  /-- The accepted state at `time`. -/
  value : E
  /-- The proposed step for the next trial. -/
  proposal : ℝ

variable {E : Type*}

namespace AdaptiveState

variable {T : ℝ} {s : AdaptiveState E}

/-- The first trial step from `s`: the proposal of `s` clipped at the remaining time
`T - s.time`. -/
def firstTrial (T : ℝ) (s : AdaptiveState E) : ℝ :=
  min s.proposal (T - s.time)

theorem firstTrial_def (T : ℝ) (s : AdaptiveState E) :
    s.firstTrial T = min s.proposal (T - s.time) := (rfl)

/-- The first trial is at most the proposal. -/
theorem firstTrial_le_proposal (T : ℝ) (s : AdaptiveState E) : s.firstTrial T ≤ s.proposal :=
  min_le_left _ _

/-- The first trial does not pass the final time. -/
theorem firstTrial_le_sub (T : ℝ) (s : AdaptiveState E) : s.firstTrial T ≤ T - s.time :=
  min_le_right _ _

/-- A proposal at least as long as the remaining time is clipped to the final time. -/
theorem firstTrial_of_sub_le (h : T - s.time ≤ s.proposal) : s.firstTrial T = T - s.time :=
  min_eq_right h

/-- A proposal at most as long as the remaining time is not clipped. -/
theorem firstTrial_of_le_sub (h : s.proposal ≤ T - s.time) : s.firstTrial T = s.proposal :=
  min_eq_left h

/-- A nonnegative proposal from a time at most `T` gives a nonnegative first trial. -/
theorem firstTrial_nonneg (hp : 0 ≤ s.proposal) (hs : s.time ≤ T) : 0 ≤ s.firstTrial T :=
  le_min hp (sub_nonneg.mpr hs)

/-- A positive proposal from a time before `T` gives a positive first trial. -/
theorem firstTrial_pos (hp : 0 < s.proposal) (hs : s.time < T) : 0 < s.firstTrial T :=
  lt_min hp (sub_pos.mpr hs)

end AdaptiveState

/-! ### The accepted step -/

open scoped Classical in
/-- The accepted step from the state `s`: the first trial `θ ^ k * s.firstTrial T` of the
geometric rejection loop whose normalised indicator `w s.time s.value` is at most `1`, or `0` if
every trial is rejected. -/
noncomputable def acceptedStep (w : ℝ → E → ℝ → ℝ) (θ T : ℝ) (s : AdaptiveState E) : ℝ :=
  if ∃ k : ℕ, w s.time s.value (θ ^ k * s.firstTrial T) ≤ 1 then
    θ ^ sInf {k : ℕ | w s.time s.value (θ ^ k * s.firstTrial T) ≤ 1} * s.firstTrial T
  else 0

variable {w : ℝ → E → ℝ → ℝ} {θ T δ : ℝ} {s : AdaptiveState E} {k : ℕ}

/-- If trial `k` is the first accepted trial, the accepted step is `θ ^ k * s.firstTrial T`. -/
theorem acceptedStep_eq_of_firstAccepted
    (hk : FirstAccepted (w s.time s.value) 1 θ (s.firstTrial T) k) :
    acceptedStep w θ T s = θ ^ k * s.firstTrial T := by
  have hex : ∃ k : ℕ, w s.time s.value (θ ^ k * s.firstTrial T) ≤ 1 := ⟨k, hk.indicator_le⟩
  simp only [acceptedStep, hex, ↓reduceIte, (firstAccepted_iff_isLeast.mp hk).csInf_eq]

/-- If every trial is rejected, the accepted step is the fallback `0`. -/
theorem acceptedStep_of_forall_lt (h : ∀ k : ℕ, 1 < w s.time s.value (θ ^ k * s.firstTrial T)) :
    acceptedStep w θ T s = 0 := by
  simp [acceptedStep, h]

/-- If some trial is accepted, the accepted step is the first accepted trial
`θ ^ k * s.firstTrial T`: trial `k` is accepted and every earlier trial is rejected. -/
theorem acceptedStep_spec (h : ∃ k : ℕ, w s.time s.value (θ ^ k * s.firstTrial T) ≤ 1) :
    ∃ k, FirstAccepted (w s.time s.value) 1 θ (s.firstTrial T) k ∧
      acceptedStep w θ T s = θ ^ k * s.firstTrial T := by
  obtain ⟨k, hk⟩ := exists_firstAccepted_iff.mpr h
  exact ⟨k, hk, acceptedStep_eq_of_firstAccepted hk⟩

/-- If `0 < θ < 1`, `s.time < T`, the proposal is positive and every admissible step
`0 < h ≤ s.firstTrial T` with `h ≤ δ` is accepted for some `δ > 0`, then the accepted step is the
first accepted trial `θ ^ k * s.firstTrial T`. -/
theorem acceptedStep_spec_of_small (hθ : 0 < θ) (hθ1 : θ < 1) (hs : s.time < T)
    (hp : 0 < s.proposal) (hδ : 0 < δ)
    (hsmall : ∀ h, 0 < h → h ≤ s.firstTrial T → h ≤ δ → w s.time s.value h ≤ 1) :
    ∃ k, FirstAccepted (w s.time s.value) 1 θ (s.firstTrial T) k ∧
      acceptedStep w θ T s = θ ^ k * s.firstTrial T := by
  obtain ⟨k, hk⟩ := exists_firstAccepted hθ hθ1 (AdaptiveState.firstTrial_pos hp hs) hδ hsmall
  exact ⟨k, hk, acceptedStep_eq_of_firstAccepted hk⟩

/-- If some trial is accepted, the accepted step passes the acceptance test. -/
theorem apply_acceptedStep_le_one
    (h : ∃ k : ℕ, w s.time s.value (θ ^ k * s.firstTrial T) ≤ 1) :
    w s.time s.value (acceptedStep w θ T s) ≤ 1 := by
  obtain ⟨k, hk, hstep⟩ := acceptedStep_spec h
  exact hstep ▸ hk.indicator_le

/-- The accepted step is either the fallback `0` or a trial `θ ^ k * s.firstTrial T`. -/
theorem acceptedStep_eq_zero_or_exists :
    acceptedStep w θ T s = 0 ∨ ∃ k : ℕ, acceptedStep w θ T s = θ ^ k * s.firstTrial T := by
  by_cases h : ∃ k : ℕ, w s.time s.value (θ ^ k * s.firstTrial T) ≤ 1
  · obtain ⟨k, -, hk⟩ := acceptedStep_spec h
    exact Or.inr ⟨k, hk⟩
  · exact Or.inl (acceptedStep_of_forall_lt (by simpa using h))

/-- For `θ ≥ 0`, a nonnegative proposal and `s.time ≤ T`, the accepted step is nonnegative. -/
theorem acceptedStep_nonneg (hθ : 0 ≤ θ) (hp : 0 ≤ s.proposal) (hs : s.time ≤ T) :
    0 ≤ acceptedStep w θ T s := by
  rcases acceptedStep_eq_zero_or_exists (w := w) (θ := θ) (T := T) (s := s) with h | ⟨k, h⟩
  · exact h.ge
  · rw [h]
    exact mul_nonneg (pow_nonneg hθ k) (AdaptiveState.firstTrial_nonneg hp hs)

/-- If `θ > 0`, the proposal is positive, `s.time < T` and some trial is accepted, the accepted
step is positive. -/
theorem acceptedStep_pos (hθ : 0 < θ) (hp : 0 < s.proposal) (hs : s.time < T)
    (h : ∃ k : ℕ, w s.time s.value (θ ^ k * s.firstTrial T) ≤ 1) :
    0 < acceptedStep w θ T s := by
  obtain ⟨k, -, hk⟩ := acceptedStep_spec h
  rw [hk]
  exact mul_pos (pow_pos hθ k) (AdaptiveState.firstTrial_pos hp hs)

/-- For `0 ≤ θ ≤ 1` and a nonnegative first trial, the accepted step is at most the first
trial. -/
theorem acceptedStep_le_firstTrial (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hH : 0 ≤ s.firstTrial T) :
    acceptedStep w θ T s ≤ s.firstTrial T := by
  rcases acceptedStep_eq_zero_or_exists (w := w) (θ := θ) (T := T) (s := s) with h | ⟨k, h⟩
  · exact h ▸ hH
  · exact h ▸ mul_le_of_le_one_left hH (pow_le_one₀ hθ hθ1)

/-- For `0 ≤ θ ≤ 1`, the accepted step is at most every nonnegative upper bound of the first
trial. -/
theorem acceptedStep_le_of_firstTrial_le {b : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hb : 0 ≤ b)
    (hH : s.firstTrial T ≤ b) : acceptedStep w θ T s ≤ b := by
  rcases le_total 0 (s.firstTrial T) with h₀ | h₀
  · exact (acceptedStep_le_firstTrial hθ hθ1 h₀).trans hH
  · rcases acceptedStep_eq_zero_or_exists (w := w) (θ := θ) (T := T) (s := s) with h | ⟨k, h⟩
    · exact h ▸ hb
    · exact h ▸ (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hθ k) h₀).trans hb

/-- For `0 ≤ θ ≤ 1`, the accepted step is at most every nonnegative upper bound of the proposal. -/
theorem acceptedStep_le {b : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hb : 0 ≤ b) (hp : s.proposal ≤ b) :
    acceptedStep w θ T s ≤ b :=
  acceptedStep_le_of_firstTrial_le hθ hθ1 hb ((s.firstTrial_le_proposal T).trans hp)

/-- For `0 ≤ θ ≤ 1` and `s.time ≤ T`, the accepted step does not pass the final time. -/
theorem acceptedStep_le_sub (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : s.time ≤ T) :
    acceptedStep w θ T s ≤ T - s.time :=
  acceptedStep_le_of_firstTrial_le hθ hθ1 (sub_nonneg.2 hs) (s.firstTrial_le_sub T)

/-- If `0 < θ < 1`, `s.time < T`, the proposal is positive and every admissible step
`0 < h ≤ s.firstTrial T` with `h ≤ δ` is accepted for some `δ > 0`, then the accepted step is at
least `min (s.firstTrial T) (θ * δ)`. -/
theorem min_le_acceptedStep (hθ : 0 < θ) (hθ1 : θ < 1) (hs : s.time < T) (hp : 0 < s.proposal)
    (hδ : 0 < δ) (hsmall : ∀ h, 0 < h → h ≤ s.firstTrial T → h ≤ δ → w s.time s.value h ≤ 1) :
    min (s.firstTrial T) (θ * δ) ≤ acceptedStep w θ T s := by
  obtain ⟨k, hk, hstep⟩ := acceptedStep_spec_of_small hθ hθ1 hs hp hδ hsmall
  exact hstep ▸ hk.min_le_pow_mul hθ.le hθ1.le hsmall

/-- Under the hypotheses of `TauCeti.min_le_acceptedStep`, an accepted step that does not reach
the final time is at least `min s.proposal (θ * δ)`. -/
theorem min_le_acceptedStep_of_lt_sub (hθ : 0 < θ) (hθ1 : θ < 1) (hs : s.time < T)
    (hp : 0 < s.proposal) (hδ : 0 < δ)
    (hsmall : ∀ h, 0 < h → h ≤ s.firstTrial T → h ≤ δ → w s.time s.value h ≤ 1)
    (hlt : acceptedStep w θ T s < T - s.time) :
    min s.proposal (θ * δ) ≤ acceptedStep w θ T s := by
  have h := min_le_acceptedStep hθ hθ1 hs hp hδ hsmall
  rw [AdaptiveState.firstTrial_def, min_le_iff, min_le_iff] at h
  rcases h with (h | h) | h
  · exact min_le_of_left_le h
  · exact absurd hlt h.not_gt
  · exact min_le_of_right_le h

/-! ### The transition -/

section Module

variable [AddCommGroup E] [Module ℝ E] {Φ : ℝ → E → ℝ → E} {P : ℝ → E → ℝ → ℝ} {Hmax : ℝ}

/-- One accepted step of the adaptive method with increment function `Φ`, normalised indicator
`w`, proposal rule `P`, rejection factor `θ`, final time `T` and proposal cap `Hmax`: from the
state `s` with `s.time < T` it advances by the accepted step `h = acceptedStep w θ T s` to the
time `s.time + h` and the state `s.value + h • Φ s.time s.value h`, and proposes
`min Hmax (P s.time s.value h)`; for `T ≤ s.time` it stops at `s`. -/
noncomputable def adaptiveTransition (Φ : ℝ → E → ℝ → E) (w P : ℝ → E → ℝ → ℝ) (θ T Hmax : ℝ)
    (s : AdaptiveState E) : AdaptiveState E :=
  if s.time < T then
    ⟨s.time + acceptedStep w θ T s,
      s.value + acceptedStep w θ T s • Φ s.time s.value (acceptedStep w θ T s),
      min Hmax (P s.time s.value (acceptedStep w θ T s))⟩
  else s

/-- Before the final time, the transition takes the accepted step. -/
theorem adaptiveTransition_of_lt (hs : s.time < T) :
    adaptiveTransition Φ w P θ T Hmax s =
      ⟨s.time + acceptedStep w θ T s,
        s.value + acceptedStep w θ T s • Φ s.time s.value (acceptedStep w θ T s),
        min Hmax (P s.time s.value (acceptedStep w θ T s))⟩ := by
  simp [adaptiveTransition, hs]

/-- At or after the final time, the transition leaves the state unchanged. -/
theorem adaptiveTransition_of_le (hs : T ≤ s.time) : adaptiveTransition Φ w P θ T Hmax s = s := by
  simp [adaptiveTransition, hs.not_gt]

/-- Before the final time, the transition advances the time by the accepted step. -/
theorem time_adaptiveTransition_of_lt (hs : s.time < T) :
    (adaptiveTransition Φ w P θ T Hmax s).time = s.time + acceptedStep w θ T s := by
  rw [adaptiveTransition_of_lt hs]

/-- Before the final time, the transition advances the state by one step of the method. -/
theorem value_adaptiveTransition_of_lt (hs : s.time < T) :
    (adaptiveTransition Φ w P θ T Hmax s).value =
      s.value + acceptedStep w θ T s • Φ s.time s.value (acceptedStep w θ T s) := by
  rw [adaptiveTransition_of_lt hs]

/-- Before the final time, the transition proposes the capped value of the proposal rule at the
accepted step. -/
theorem proposal_adaptiveTransition_of_lt (hs : s.time < T) :
    (adaptiveTransition Φ w P θ T Hmax s).proposal =
      min Hmax (P s.time s.value (acceptedStep w θ T s)) := by
  rw [adaptiveTransition_of_lt hs]

/-- A transition before the final time proposes at most `Hmax`. -/
theorem proposal_adaptiveTransition_le (hs : s.time < T) :
    (adaptiveTransition Φ w P θ T Hmax s).proposal ≤ Hmax := by
  rw [proposal_adaptiveTransition_of_lt hs]
  exact min_le_left _ _

/-- The transition moves the state by its time step: the new time is `s.time + h` and the new
state is `s.value + h • Φ s.time s.value h` for `h` the change of time. This holds also at the
final time, where `h = 0`. -/
theorem value_adaptiveTransition :
    (adaptiveTransition Φ w P θ T Hmax s).value =
      s.value + ((adaptiveTransition Φ w P θ T Hmax s).time - s.time) •
        Φ s.time s.value ((adaptiveTransition Φ w P θ T Hmax s).time - s.time) := by
  rcases lt_or_ge s.time T with hs | hs
  · simp [adaptiveTransition_of_lt hs]
  · simp [adaptiveTransition_of_le hs]

/-- For `0 ≤ θ ≤ 1`, a transition from a time at most `T` ends at a time at most `T`. -/
theorem time_adaptiveTransition_le (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hs : s.time ≤ T) :
    (adaptiveTransition Φ w P θ T Hmax s).time ≤ T := by
  rcases hs.lt_or_eq with hs | hs
  · rw [time_adaptiveTransition_of_lt hs]
    linarith [acceptedStep_le_sub (w := w) hθ hθ1 hs.le]
  · rwa [adaptiveTransition_of_le hs.ge]

/-- For `θ ≥ 0` and a nonnegative proposal, the transition does not decrease the time. -/
theorem time_le_time_adaptiveTransition (hθ : 0 ≤ θ) (hp : 0 ≤ s.proposal) :
    s.time ≤ (adaptiveTransition Φ w P θ T Hmax s).time := by
  rcases lt_or_ge s.time T with hs | hs
  · rw [time_adaptiveTransition_of_lt hs]
    linarith [acceptedStep_nonneg (w := w) hθ hp hs.le]
  · rw [adaptiveTransition_of_le hs]

/-- If `θ ≥ 0`, the cap `Hmax` is nonnegative and the proposal rule `P` is nonnegative at
nonnegative steps, then the transition preserves nonnegativity of the proposal. -/
theorem proposal_adaptiveTransition_nonneg (hθ : 0 ≤ θ) (hHmax : 0 ≤ Hmax)
    (hP : ∀ t u h, 0 ≤ h → 0 ≤ P t u h) (hp : 0 ≤ s.proposal) :
    0 ≤ (adaptiveTransition Φ w P θ T Hmax s).proposal := by
  rcases lt_or_ge s.time T with hs | hs
  · rw [proposal_adaptiveTransition_of_lt hs]
    exact le_min hHmax (hP _ _ _ (acceptedStep_nonneg hθ hp hs.le))
  · rwa [adaptiveTransition_of_le hs]

/-! ### The run -/

/-- The adaptive run from the initial state `s₀`: the `n`-th accepted state is the `n`-th iterate
of `TauCeti.adaptiveTransition` at `s₀`. It is constant once it reaches the final time `T`. -/
noncomputable def adaptiveRun (Φ : ℝ → E → ℝ → E) (w P : ℝ → E → ℝ → ℝ) (θ T Hmax : ℝ)
    (s₀ : AdaptiveState E) (n : ℕ) : AdaptiveState E :=
  (adaptiveTransition Φ w P θ T Hmax)^[n] s₀

variable {s₀ : AdaptiveState E} {n m : ℕ}

/-- The run starts at the initial state. -/
@[simp]
theorem adaptiveRun_zero (Φ : ℝ → E → ℝ → E) (w P : ℝ → E → ℝ → ℝ) (θ T Hmax : ℝ)
    (s₀ : AdaptiveState E) : adaptiveRun Φ w P θ T Hmax s₀ 0 = s₀ := (rfl)

/-- Each state of the run is the transition of the previous one. -/
@[simp]
theorem adaptiveRun_succ (Φ : ℝ → E → ℝ → E) (w P : ℝ → E → ℝ → ℝ) (θ T Hmax : ℝ)
    (s₀ : AdaptiveState E) (n : ℕ) :
    adaptiveRun Φ w P θ T Hmax s₀ (n + 1) =
      adaptiveTransition Φ w P θ T Hmax (adaptiveRun Φ w P θ T Hmax s₀ n) :=
  Function.iterate_succ_apply' _ n s₀

/-- Once the run reaches the final time, it stays at its state. -/
theorem adaptiveRun_eq_of_le_time (hT : T ≤ (adaptiveRun Φ w P θ T Hmax s₀ n).time)
    (hnm : n ≤ m) : adaptiveRun Φ w P θ T Hmax s₀ m = adaptiveRun Φ w P θ T Hmax s₀ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [adaptiveRun, add_comm, Function.iterate_add_apply]
  exact Function.iterate_fixed (adaptiveTransition_of_le hT) m

/-- For `0 ≤ θ ≤ 1` and an initial time at most `T`, the accepted times stay at most `T`. -/
theorem adaptiveRun_time_le (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (h₀ : s₀.time ≤ T) (n : ℕ) :
    (adaptiveRun Φ w P θ T Hmax s₀ n).time ≤ T := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [adaptiveRun_succ]
    exact time_adaptiveTransition_le hθ hθ1 ih

/-- If `θ ≥ 0`, the cap `Hmax` is nonnegative, the proposal rule `P` is nonnegative at
nonnegative steps and the initial proposal is nonnegative, then every proposal of the run is
nonnegative. -/
theorem adaptiveRun_proposal_nonneg (hθ : 0 ≤ θ) (hHmax : 0 ≤ Hmax)
    (hP : ∀ t u h, 0 ≤ h → 0 ≤ P t u h) (hp₀ : 0 ≤ s₀.proposal) (n : ℕ) :
    0 ≤ (adaptiveRun Φ w P θ T Hmax s₀ n).proposal := by
  induction n with
  | zero => exact hp₀
  | succ n ih =>
    rw [adaptiveRun_succ]
    exact proposal_adaptiveTransition_nonneg hθ hHmax hP ih

/-- If the run is before the final time after `n + 1` steps, it was before the final time after
`n` steps: the run does not move once it reaches `T`. -/
theorem adaptiveRun_time_lt_of_succ (h : (adaptiveRun Φ w P θ T Hmax s₀ (n + 1)).time < T) :
    (adaptiveRun Φ w P θ T Hmax s₀ n).time < T := by
  by_contra! hs
  rw [adaptiveRun_succ, adaptiveTransition_of_le hs] at h
  exact h.not_ge hs

/-- If the initial proposal is at most the cap `Hmax`, then every proposal of the run is at most
`Hmax`. -/
theorem adaptiveRun_proposal_le (hp₀ : s₀.proposal ≤ Hmax) (n : ℕ) :
    (adaptiveRun Φ w P θ T Hmax s₀ n).proposal ≤ Hmax := by
  induction n with
  | zero => exact hp₀
  | succ n ih =>
    rw [adaptiveRun_succ]
    rcases lt_or_ge (adaptiveRun Φ w P θ T Hmax s₀ n).time T with hs | hs
    · exact proposal_adaptiveTransition_le hs
    · rwa [adaptiveTransition_of_le hs]

/-- Under the hypotheses of `TauCeti.adaptiveRun_proposal_nonneg`, the accepted times of the run
do not decrease. -/
theorem monotone_adaptiveRun_time (hθ : 0 ≤ θ) (hHmax : 0 ≤ Hmax)
    (hP : ∀ t u h, 0 ≤ h → 0 ≤ P t u h) (hp₀ : 0 ≤ s₀.proposal) :
    Monotone fun n ↦ (adaptiveRun Φ w P θ T Hmax s₀ n).time :=
  monotone_nat_of_le_succ fun n ↦ by
    rw [adaptiveRun_succ]
    exact time_le_time_adaptiveTransition hθ (adaptiveRun_proposal_nonneg hθ hHmax hP hp₀ n)

/-! ### The accepted step sequence -/

/-- The `n`-th accepted step of the adaptive run: the change of time from the `n`-th to the
`(n + 1)`-th accepted state. It is the accepted step before the final time and `0` after it. -/
noncomputable def adaptiveStepSeq (Φ : ℝ → E → ℝ → E) (w P : ℝ → E → ℝ → ℝ) (θ T Hmax : ℝ)
    (s₀ : AdaptiveState E) (n : ℕ) : ℝ :=
  (adaptiveRun Φ w P θ T Hmax s₀ (n + 1)).time - (adaptiveRun Φ w P θ T Hmax s₀ n).time

theorem adaptiveStepSeq_def (Φ : ℝ → E → ℝ → E) (w P : ℝ → E → ℝ → ℝ) (θ T Hmax : ℝ)
    (s₀ : AdaptiveState E) (n : ℕ) :
    adaptiveStepSeq Φ w P θ T Hmax s₀ n =
      (adaptiveRun Φ w P θ T Hmax s₀ (n + 1)).time - (adaptiveRun Φ w P θ T Hmax s₀ n).time :=
  (rfl)

/-- Before the final time, the `n`-th step of the run is the accepted step from the `n`-th
state. -/
theorem adaptiveStepSeq_of_lt (hs : (adaptiveRun Φ w P θ T Hmax s₀ n).time < T) :
    adaptiveStepSeq Φ w P θ T Hmax s₀ n = acceptedStep w θ T (adaptiveRun Φ w P θ T Hmax s₀ n) := by
  rw [adaptiveStepSeq_def, adaptiveRun_succ, time_adaptiveTransition_of_lt hs, add_sub_cancel_left]

/-- At or after the final time, the `n`-th step of the run is `0`. -/
theorem adaptiveStepSeq_of_le (hs : T ≤ (adaptiveRun Φ w P θ T Hmax s₀ n).time) :
    adaptiveStepSeq Φ w P θ T Hmax s₀ n = 0 := by
  rw [adaptiveStepSeq_def, adaptiveRun_succ, adaptiveTransition_of_le hs, sub_self]

/-- Under the hypotheses of `TauCeti.adaptiveRun_proposal_nonneg`, the accepted steps of the run
are nonnegative. -/
theorem adaptiveStepSeq_nonneg (hθ : 0 ≤ θ) (hHmax : 0 ≤ Hmax)
    (hP : ∀ t u h, 0 ≤ h → 0 ≤ P t u h) (hp₀ : 0 ≤ s₀.proposal) (n : ℕ) :
    0 ≤ adaptiveStepSeq Φ w P θ T Hmax s₀ n :=
  sub_nonneg.mpr (monotone_adaptiveRun_time hθ hHmax hP hp₀ n.le_succ)

/-- If `0 ≤ θ ≤ 1` and the initial proposal is at most the cap `Hmax ≥ 0`, then the accepted steps
of the run are at most `Hmax`. The proposal rule is arbitrary: a negative proposal gives a step
`≤ 0`. -/
theorem adaptiveStepSeq_le (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hHmax : 0 ≤ Hmax)
    (hH₀ : s₀.proposal ≤ Hmax) (n : ℕ) : adaptiveStepSeq Φ w P θ T Hmax s₀ n ≤ Hmax := by
  rcases lt_or_ge (adaptiveRun Φ w P θ T Hmax s₀ n).time T with hs | hs
  · rw [adaptiveStepSeq_of_lt hs]
    exact acceptedStep_le hθ hθ1 hHmax (adaptiveRun_proposal_le hH₀ n)
  · rwa [adaptiveStepSeq_of_le hs]

/-- The accepted times of the run are the nodes of the mesh with first node `s₀.time` and the
accepted step sequence. -/
theorem adaptiveRun_time_eq_meshNode (n : ℕ) :
    (adaptiveRun Φ w P θ T Hmax s₀ n).time =
      meshNode s₀.time (adaptiveStepSeq Φ w P θ T Hmax s₀) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [meshNode_succ, ← ih, adaptiveStepSeq_def, add_sub_cancel]

end Module

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : ℝ → E → ℝ → E} {P : ℝ → E → ℝ → ℝ}
  {Hmax : ℝ} {s₀ : AdaptiveState E}

/-- The accepted states of the run are the numerical solution `TauCeti.oneStepSeq` of the one-step
method with increment function `Φ` on the mesh of accepted steps: the rejected trials leave no
trace in the accepted sequence. -/
theorem adaptiveRun_value_eq_oneStepSeq (n : ℕ) :
    (adaptiveRun Φ w P θ T Hmax s₀ n).value =
      oneStepSeq Φ s₀.time (adaptiveStepSeq Φ w P θ T Hmax s₀) s₀.value n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oneStepSeq_succ, ← ih, ← adaptiveRun_time_eq_meshNode, adaptiveStepSeq_def,
      adaptiveRun_succ]
    exact value_adaptiveTransition

end TauCeti
