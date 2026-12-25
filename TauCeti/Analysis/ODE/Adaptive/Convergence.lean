/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Adaptive.Run
public import TauCeti.Analysis.ODE.OneStep.Convergence
public import TauCeti.Analysis.ODE.OneStep.Consistency

/-!
# Convergence of adaptive one-step methods with a vanishing step cap

An embedded error indicator estimates the local error of one step, but a small indicator need not
mean a small error: both outputs of an embedded pair can agree by accident at a long step. This
file proves that an adaptive one-step method converges without any reliability of its indicator,
provided its steps are capped by a bound `H` that tends to `0` with the tolerance.

The accepted states of the adaptive run `TauCeti.adaptiveRun Φ w P θ T H s₀` are the numerical
solution of the one-step method on the mesh of accepted steps, and these steps lie in `[0, H]`. So
if the increment function `Φ` is `L`-Lipschitz in the state and the defect of the curve `y` is at
most `C h ^ (p + 1)` for steps `h ≤ H`, the convergence theorem on variable meshes bounds the error
at every accepted time by

`gronwallBound ‖y a - s₀.value‖ L (C H ^ p) (T - a)`,

whatever the indicator `w`, the proposal rule `P` and the rejection factor `θ` are. For the limit it
is enough that the defect is `o(h)` uniformly in time: then the error tends to `0` with the initial
error and the cap, uniformly over all accepted times. The indicator, the proposal rule, the
rejection factor and the initial state may all depend on the tolerance; the constant `L` and the
bound on the defect may not. No tolerance appears in the statements: they are along a filter on an
arbitrary index type, for instance `𝓝[>] 0` on `ℝ` for a positive tolerance tending to `0`.

These bounds hold on the part of the mesh that the run reaches. That it reaches the final time `T`
is the subject of `TauCeti.Analysis.ODE.Adaptive.Completion`; the hypotheses of the completion
theorems may depend on the tolerance.

## Main results

* `TauCeti.norm_sub_adaptiveRun_value_le`: the error bound at every accepted time.
* `TauCeti.nodal_error_tendsto_zero_of_forall_norm_oneStepDefect_le`: if the defect is `o(h)`, the
  error tends to `0` with the initial error and the step cap, uniformly over all accepted times.
* `TauCeti.nodal_error_tendsto_zero`: the same for a defect of at most `C h ^ (p + 1)` with `p ≠ 0`.
* `TauCeti.tendsto_adaptiveRun_value`: if the runs reach the final time `T`, their final states
  tend to `y T`.

## References

* E. Süli, *B6.1 Numerical Solution of Differential Equations I: Initial-value problems*,
  lecture notes, University of Oxford, 25 February 2022, Theorem 4 for the error bound and
  Section 5 for the adaptive strategy. <https://people.maths.ox.ac.uk/suli/nsde.pdf>
* P. Meisrimel and P. Birken, *Goal oriented time adaptivity using local error estimates*,
  arXiv:1805.03075v1, 2018, Definition 1 for convergence of an adaptive method as its tolerance
  tends to `0`. Their Theorem 3 has no step cap and assumes instead that the principal error
  function of the indicator does not vanish.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : ℝ → E → ℝ → E} {y : ℝ → E}
  {T : ℝ} {L : ℝ≥0}

/-- **The error of a capped adaptive run.** Suppose `0 ≤ θ ≤ 1`, the proposal rule `P` is
nonnegative at nonnegative steps and `0 ≤ s₀.proposal ≤ Hmax`. If the increment function is
`L`-Lipschitz in the state at the accepted times before `T`, for the accepted steps, and the defect
of `y` is at most `C h ^ (p + 1)` for steps `h ∈ [0, Hmax]` inside `[s₀.time, T]`, then the error at
the `n`-th accepted time `t` of the adaptive run is at most
`gronwallBound ‖y s₀.time - s₀.value‖ L (C Hmax ^ p) (t - s₀.time)`. Nothing is assumed on the
indicator `w`. -/
theorem norm_sub_adaptiveRun_value_le {w P : ℝ → E → ℝ → ℝ} {θ Hmax C : ℝ} {p : ℕ}
    {s₀ : AdaptiveState E} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hP : ∀ t u h, 0 ≤ h → 0 ≤ P t u h)
    (hp₀ : 0 ≤ s₀.proposal) (hH₀ : s₀.proposal ≤ Hmax)
    (hΦ : ∀ k, (adaptiveRun Φ w P θ T Hmax s₀ k).time < T → LipschitzWith L fun u ↦
      Φ (adaptiveRun Φ w P θ T Hmax s₀ k).time u (adaptiveStepSeq Φ w P θ T Hmax s₀ k))
    (hdef : ∀ t h, s₀.time ≤ t → 0 ≤ h → h ≤ Hmax → t + h ≤ T →
      ‖oneStepDefect Φ y t h‖ ≤ C * h ^ (p + 1)) (n : ℕ) :
    ‖y (adaptiveRun Φ w P θ T Hmax s₀ n).time - (adaptiveRun Φ w P θ T Hmax s₀ n).value‖ ≤
      gronwallBound ‖y s₀.time - s₀.value‖ L (C * Hmax ^ p)
        ((adaptiveRun Φ w P θ T Hmax s₀ n).time - s₀.time) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hn : ∃ k < n, T ≤ (adaptiveRun Φ w P θ T Hmax s₀ k).time
  · -- After the final time the run does not move.
    obtain ⟨k, hk, hT⟩ := hn
    rw [adaptiveRun_eq_of_le_time hT hk.le]
    exact ih k hk
  push Not at hn
  rcases n.eq_zero_or_pos with rfl | hn₀
  · simp [gronwallBound_x0]
  have h₀ : s₀.time ≤ T := by simpa using (hn 0 hn₀).le
  have hstep (k : ℕ) := adaptiveStepSeq_nonneg (Φ := Φ) (w := w) (T := T) hθ (hp₀.trans hH₀) hP
    hp₀ k
  have hcap (k : ℕ) := adaptiveStepSeq_le (Φ := Φ) (w := w) (P := P) (T := T) hθ hθ1
    (hp₀.trans hH₀) hH₀ k
  have htime := adaptiveRun_time_le (Φ := Φ) (w := w) (P := P) (Hmax := Hmax) hθ hθ1 h₀ n
  rw [adaptiveRun_time_eq_meshNode] at htime
  rw [adaptiveRun_value_eq_oneStepSeq, adaptiveRun_time_eq_meshNode]
  exact norm_sub_oneStepSeq_le s₀.value (fun k _ ↦ ⟨hstep k, hcap k⟩) htime
    (fun k hk ↦ by simpa only [adaptiveRun_time_eq_meshNode] using hΦ k (hn k hk)) hdef le_rfl

variable {ι : Type*} {l : Filter ι} {w P : ι → ℝ → E → ℝ → ℝ} {θ H : ι → ℝ}
  {s₀ : ι → AdaptiveState E} {a h₀ : ℝ}

/-- **Convergence without estimator reliability.** Consider adaptive runs on `[a, T]` with
indicators `w i`, proposal rules `P i`, rejection factors `θ i`, step caps `H i` and initial states
`s₀ i` depending on a parameter `i`, such as the tolerance. Suppose that eventually along `l` the
runs start at the time `a` with `0 ≤ (s₀ i).proposal ≤ H i`, that `0 ≤ θ i ≤ 1` and that `P i` is
nonnegative at nonnegative steps. Let the increment function `Φ` be `L`-Lipschitz in the state for
steps `h ∈ [0, h₀]` inside `[a, T]`, where `h₀ > 0`, and let the defect of `y` be `o(h)` uniformly
in time: for every `τ > 0` it is at most `τ h` for all sufficiently small steps `h` inside `[a, T]`.
If the initial states tend to `y a` and the step caps tend to `0`, then for every `ε > 0` the error
is eventually less than `ε` at all accepted times. Nothing is assumed on the indicators. -/
theorem nodal_error_tendsto_zero_of_forall_norm_oneStepDefect_le (hh₀ : 0 < h₀)
    (hΦ : ∀ t h, a ≤ t → 0 ≤ h → h ≤ h₀ → t + h ≤ T → LipschitzWith L fun u ↦ Φ t u h)
    (hdef : ∀ τ > 0, ∃ δ > 0, ∀ t h, a ≤ t → 0 ≤ h → h ≤ δ → t + h ≤ T →
      ‖oneStepDefect Φ y t h‖ ≤ τ * h)
    (hθ : ∀ᶠ i in l, 0 ≤ θ i ∧ θ i ≤ 1) (hP : ∀ᶠ i in l, ∀ t u h, 0 ≤ h → 0 ≤ P i t u h)
    (hp₀ : ∀ᶠ i in l, 0 ≤ (s₀ i).proposal ∧ (s₀ i).proposal ≤ H i)
    (ha : ∀ᶠ i in l, (s₀ i).time = a) (hy : Tendsto (fun i ↦ (s₀ i).value) l (𝓝 (y a)))
    (hH : Tendsto H l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ n, ‖y (adaptiveRun Φ (w i) (P i) (θ i) T (H i) (s₀ i) n).time -
      (adaptiveRun Φ (w i) (P i) (θ i) T (H i) (s₀ i) n).value‖ < ε := by
  -- The Grönwall bound over the whole interval, of length `x = max (T - a) 0`, tends to the one
  -- without initial error, which is at most `ε / 2` for a small rate `τ`.
  set x := max (T - a) 0
  obtain ⟨τ, hτ, hτε⟩ := exists_pos_gronwallBound_le L x (half_pos hε)
  obtain ⟨δ, hδ, hdefτ⟩ := hdef τ hτ
  have hbound : ∀ᶠ i in l, gronwallBound ‖y a - (s₀ i).value‖ L τ x < ε := by
    have h₁ := ((tendsto_const_nhds.sub hy).norm (a := y a - y a)).mul_const (Real.exp (L * x))
    rw [sub_self, norm_zero, zero_mul] at h₁
    filter_upwards [h₁.eventually (gt_mem_nhds (half_pos hε))] with i hi
    rw [gronwallBound_eq_mul_exp_add_mul] at hτε ⊢
    linarith
  filter_upwards [hbound, hθ, hP, hp₀, ha, hH.eventually (Iic_mem_nhds hh₀),
    hH.eventually (Iic_mem_nhds hδ)] with i hbound hθ hP hp₀ ha hHi hHδ n
  subst ha
  have hH₀ := hp₀.1.trans hp₀.2
  have hle (k : ℕ) (h : (s₀ i).time ≤ T) :=
    adaptiveRun_time_le (Φ := Φ) (w := w i) (P := P i) (Hmax := H i) hθ.1 hθ.2 h k
  have hmono := monotone_adaptiveRun_time (Φ := Φ) (w := w i) (T := T) hθ.1 hH₀ hP hp₀.1
  have hge (k : ℕ) : (s₀ i).time ≤ (adaptiveRun Φ (w i) (P i) (θ i) T (H i) (s₀ i) k).time := by
    simpa using hmono k.zero_le
  refine (norm_sub_adaptiveRun_value_le (L := L) (C := τ) (p := 0) hθ.1 hθ.2 hP hp₀.1 hp₀.2
    (fun k hk ↦ ?_)
    (fun t h ht hh hhH hhT ↦ by simpa using hdefτ t h ht hh (hhH.trans hHδ) hhT) n).trans_lt ?_
  · refine hΦ _ _ (hge k) (adaptiveStepSeq_nonneg hθ.1 hH₀ hP hp₀.1 k)
      ((adaptiveStepSeq_le hθ.1 hθ.2 hH₀ hp₀.2 k).trans hHi) ?_
    rw [adaptiveStepSeq_def, add_sub_cancel]
    exact hle _ ((hge k).trans hk.le)
  · rw [pow_zero, mul_one]
    refine (gronwallBound_mono (norm_nonneg _) hτ.le L.coe_nonneg ?_).trans_lt hbound
    rcases le_total (s₀ i).time T with h | h
    · exact le_max_of_le_left (sub_le_sub_right (hle n h) _)
    · rw [adaptiveRun_eq_of_le_time (n := 0) (by simpa using h) n.zero_le]
      simp [x]

/-- **Convergence without estimator reliability, for a method of positive order.** This is
`TauCeti.nodal_error_tendsto_zero_of_forall_norm_oneStepDefect_le` for a defect of at most
`C h ^ (p + 1)` with `p ≠ 0`. -/
theorem nodal_error_tendsto_zero {C : ℝ} {p : ℕ} (hp : p ≠ 0) (hh₀ : 0 < h₀)
    (hΦ : ∀ t h, a ≤ t → 0 ≤ h → h ≤ h₀ → t + h ≤ T → LipschitzWith L fun u ↦ Φ t u h)
    (hdef : ∀ t h, a ≤ t → 0 ≤ h → h ≤ h₀ → t + h ≤ T →
      ‖oneStepDefect Φ y t h‖ ≤ C * h ^ (p + 1))
    (hθ : ∀ᶠ i in l, 0 ≤ θ i ∧ θ i ≤ 1) (hP : ∀ᶠ i in l, ∀ t u h, 0 ≤ h → 0 ≤ P i t u h)
    (hp₀ : ∀ᶠ i in l, 0 ≤ (s₀ i).proposal ∧ (s₀ i).proposal ≤ H i)
    (ha : ∀ᶠ i in l, (s₀ i).time = a) (hy : Tendsto (fun i ↦ (s₀ i).value) l (𝓝 (y a)))
    (hH : Tendsto H l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ n, ‖y (adaptiveRun Φ (w i) (P i) (θ i) T (H i) (s₀ i) n).time -
      (adaptiveRun Φ (w i) (P i) (θ i) T (H i) (s₀ i) n).value‖ < ε :=
  nodal_error_tendsto_zero_of_forall_norm_oneStepDefect_le hh₀ hΦ
    (fun _ hτ ↦ exists_forall_norm_oneStepDefect_le_of_pow hp hh₀ hdef hτ) hθ hP hp₀ ha hy hH hε

/-- **Convergence at the final time.** Under the hypotheses of
`TauCeti.nodal_error_tendsto_zero_of_forall_norm_oneStepDefect_le`, if the `i`-th run is at the
final time `T` after `N i` accepted steps, then its state there tends to `y T`. -/
theorem tendsto_adaptiveRun_value (hh₀ : 0 < h₀)
    (hΦ : ∀ t h, a ≤ t → 0 ≤ h → h ≤ h₀ → t + h ≤ T → LipschitzWith L fun u ↦ Φ t u h)
    (hdef : ∀ τ > 0, ∃ δ > 0, ∀ t h, a ≤ t → 0 ≤ h → h ≤ δ → t + h ≤ T →
      ‖oneStepDefect Φ y t h‖ ≤ τ * h)
    (hθ : ∀ᶠ i in l, 0 ≤ θ i ∧ θ i ≤ 1) (hP : ∀ᶠ i in l, ∀ t u h, 0 ≤ h → 0 ≤ P i t u h)
    (hp₀ : ∀ᶠ i in l, 0 ≤ (s₀ i).proposal ∧ (s₀ i).proposal ≤ H i)
    (ha : ∀ᶠ i in l, (s₀ i).time = a) (hy : Tendsto (fun i ↦ (s₀ i).value) l (𝓝 (y a)))
    (hH : Tendsto H l (𝓝 0)) {N : ι → ℕ}
    (hN : ∀ᶠ i in l, (adaptiveRun Φ (w i) (P i) (θ i) T (H i) (s₀ i) (N i)).time = T) :
    Tendsto (fun i ↦ (adaptiveRun Φ (w i) (P i) (θ i) T (H i) (s₀ i) (N i)).value) l
      (𝓝 (y T)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [nodal_error_tendsto_zero_of_forall_norm_oneStepDefect_le (w := w) hh₀ hΦ hdef hθ
    hP hp₀ ha hy hH hε, hN] with i hi hN
  simpa only [hN, dist_comm _ (y T), dist_eq_norm] using hi (N i)

end TauCeti
