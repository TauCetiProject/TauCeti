/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Adaptive.Run
public import TauCeti.Analysis.ODE.OneStep.Convergence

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

whatever the indicator `w`, the proposal rule `P` and the rejection factor `θ` are. For `p ≥ 1`
the bound tends to `0` when the initial error and the cap do. The indicator, the proposal rule, the
rejection factor and the initial state may all depend on the tolerance; the constants `L` and `C`
may not. No tolerance appears in the statements: they are along a filter on an arbitrary index
type, for instance `𝓝[>] 0` on `ℝ` for a positive tolerance tending to `0`.

These bounds hold on the part of the mesh that the run reaches. That it reaches the final time `T`
is the subject of `TauCeti.Analysis.ODE.Adaptive.Completion`; the hypotheses of the completion
theorems may depend on the tolerance.

## Main results

* `TauCeti.norm_sub_adaptiveRun_value_le`: the error bound at every accepted time.
* `TauCeti.nodal_error_tendsto_zero`: the maximal error over all accepted times tends to `0` with
  the initial error and the step cap.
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
  {T C : ℝ} {L : ℝ≥0} {p : ℕ}

/-- **The error of a capped adaptive run.** Suppose `0 ≤ θ ≤ 1`, the proposal rule `P` is
nonnegative at nonnegative steps and `0 ≤ s₀.proposal ≤ Hmax`. If, for steps in `[0, Hmax]` inside
`[s₀.time, T]`, the increment function is `L`-Lipschitz in the state and the defect of `y` is at
most `C h ^ (p + 1)`, then the error at the `n`-th accepted time `t` of the adaptive run is at most
`gronwallBound ‖y s₀.time - s₀.value‖ L (C Hmax ^ p) (t - s₀.time)`. Nothing is assumed on the
indicator `w`. -/
theorem norm_sub_adaptiveRun_value_le {w P : ℝ → E → ℝ → ℝ} {θ Hmax : ℝ} {s₀ : AdaptiveState E}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hP : ∀ t u h, 0 ≤ h → 0 ≤ P t u h) (hp₀ : 0 ≤ s₀.proposal)
    (hH₀ : s₀.proposal ≤ Hmax)
    (hΦ : ∀ t h, s₀.time ≤ t → 0 ≤ h → h ≤ Hmax → t + h ≤ T → LipschitzWith L fun u ↦ Φ t u h)
    (hdef : ∀ t h, s₀.time ≤ t → 0 ≤ h → h ≤ Hmax → t + h ≤ T →
      ‖oneStepDefect Φ y t h‖ ≤ C * h ^ (p + 1)) (n : ℕ) :
    ‖y (adaptiveRun Φ w P θ T Hmax s₀ n).time - (adaptiveRun Φ w P θ T Hmax s₀ n).value‖ ≤
      gronwallBound ‖y s₀.time - s₀.value‖ L (C * Hmax ^ p)
        ((adaptiveRun Φ w P θ T Hmax s₀ n).time - s₀.time) := by
  rcases le_total s₀.time T with h₀ | h₀
  · have hstep (k : ℕ) := adaptiveStepSeq_nonneg (Φ := Φ) (w := w) (T := T) hθ (hp₀.trans hH₀) hP
      hp₀ k
    have hcap (k : ℕ) := adaptiveStepSeq_le (Φ := Φ) (w := w) (T := T) hθ hθ1 hP hp₀ hH₀ k
    have htime (k : ℕ) := adaptiveRun_time_le (Φ := Φ) (w := w) (P := P) (Hmax := Hmax) hθ hθ1 h₀ k
    simp only [adaptiveRun_time_eq_meshNode] at htime
    rw [adaptiveRun_value_eq_oneStepSeq, adaptiveRun_time_eq_meshNode]
    refine norm_sub_oneStepSeq_le s₀.value (fun k _ ↦ ⟨hstep k, hcap k⟩) (htime n)
      (fun k _ ↦ hΦ _ _ (self_le_meshNode (fun j _ ↦ hstep j) le_rfl) (hstep k) (hcap k) ?_) hdef
      le_rfl
    simpa only [meshNode_succ] using htime (k + 1)
  · -- After the final time the run does not move.
    rw [adaptiveRun_eq_of_le_time (n := 0) (by simpa using h₀) n.zero_le]
    simp [gronwallBound_x0]

variable {ι : Type*} {l : Filter ι} {w P : ι → ℝ → E → ℝ → ℝ} {θ H : ι → ℝ}
  {s₀ : ι → AdaptiveState E} {a h₀ : ℝ}

/-- The error of the runs at the accepted times is eventually bounded, uniformly in the number of
accepted steps, by a quantity that tends to `0`: the Grönwall bound over the whole interval. -/
private theorem exists_tendsto_zero_forall_norm_sub_adaptiveRun_value_le (hp : p ≠ 0) (hh₀ : 0 < h₀)
    (hΦ : ∀ t h, a ≤ t → 0 ≤ h → h ≤ h₀ → t + h ≤ T → LipschitzWith L fun u ↦ Φ t u h)
    (hdef : ∀ t h, a ≤ t → 0 ≤ h → h ≤ h₀ → t + h ≤ T →
      ‖oneStepDefect Φ y t h‖ ≤ C * h ^ (p + 1))
    (hθ : ∀ᶠ i in l, 0 ≤ θ i ∧ θ i ≤ 1) (hP : ∀ᶠ i in l, ∀ t u h, 0 ≤ h → 0 ≤ P i t u h)
    (hp₀ : ∀ᶠ i in l, 0 ≤ (s₀ i).proposal ∧ (s₀ i).proposal ≤ H i)
    (ha : ∀ᶠ i in l, (s₀ i).time = a) (hy : Tendsto (fun i ↦ (s₀ i).value) l (𝓝 (y a)))
    (hH : Tendsto H l (𝓝 0)) :
    ∃ b : ι → ℝ, Tendsto b l (𝓝 0) ∧ ∀ᶠ i in l, ∀ n,
      ‖y (adaptiveRun Φ (w i) (P i) (θ i) T (H i) (s₀ i) n).time -
        (adaptiveRun Φ (w i) (P i) (θ i) T (H i) (s₀ i) n).value‖ ≤ b i := by
  -- The bound at the end of an interval of length `max (T - a) 0`, with a nonnegative constant.
  set x := max (T - a) 0
  have hbound : Tendsto (fun i ↦ gronwallBound ‖y a - (s₀ i).value‖ L (max C 0 * H i ^ p) x) l
      (𝓝 0) := by
    have h₁ := (tendsto_const_nhds.sub hy).norm (a := y a - y a)
    have h₂ := (hH.pow p).const_mul (max C 0)
    simp only [gronwallBound_eq_mul_exp_add_mul _ _ (_ * _)]
    simpa [zero_pow hp] using (h₁.mul_const (Real.exp (L * x))).add
      (h₂.mul_const (gronwallBound 0 L 1 x))
  refine ⟨_, hbound, ?_⟩
  filter_upwards [hθ, hP, hp₀, ha, hH.eventually (Iic_mem_nhds hh₀)] with i hθ hP hp₀ ha hHi
  subst ha
  refine fun n ↦ (norm_sub_adaptiveRun_value_le (C := max C 0) hθ.1 hθ.2 hP hp₀.1 hp₀.2
    (fun t h ht hh hhH ↦ hΦ t h ht hh (hhH.trans hHi)) (fun t h ht hh hhH hhT ↦
      (hdef t h ht hh (hhH.trans hHi) hhT).trans (by gcongr; exact le_max_left _ _)) n).trans ?_
  refine gronwallBound_mono (norm_nonneg _)
    (mul_nonneg (le_max_right _ _) (pow_nonneg (hp₀.1.trans hp₀.2) p)) L.coe_nonneg ?_
  rcases le_total (s₀ i).time T with h | h
  · exact le_max_of_le_left (sub_le_sub_right (adaptiveRun_time_le hθ.1 hθ.2 h n) _)
  · rw [adaptiveRun_eq_of_le_time (n := 0) (by simpa using h) n.zero_le]
    simp [x]

/-- **Convergence without estimator reliability.** Consider adaptive runs on `[a, T]` with
indicators `w i`, proposal rules `P i`, rejection factors `θ i`, step caps `H i` and initial states
`s₀ i` depending on a parameter `i`, such as the tolerance. Suppose that eventually along `l` the
runs start at the time `a` with `0 ≤ (s₀ i).proposal ≤ H i`, that `0 ≤ θ i ≤ 1` and that `P i` is
nonnegative at nonnegative steps. Let the increment function `Φ` be `L`-Lipschitz in the state and
the defect of `y` at most `C h ^ (p + 1)` with `p ≠ 0`, for steps `h ∈ [0, h₀]` inside `[a, T]`,
where `h₀ > 0`. If the initial states tend to `y a` and the step caps tend to `0`, then the maximal
error over all accepted times tends to `0`. Nothing is assumed on the indicators. -/
theorem nodal_error_tendsto_zero (hp : p ≠ 0) (hh₀ : 0 < h₀)
    (hΦ : ∀ t h, a ≤ t → 0 ≤ h → h ≤ h₀ → t + h ≤ T → LipschitzWith L fun u ↦ Φ t u h)
    (hdef : ∀ t h, a ≤ t → 0 ≤ h → h ≤ h₀ → t + h ≤ T →
      ‖oneStepDefect Φ y t h‖ ≤ C * h ^ (p + 1))
    (hθ : ∀ᶠ i in l, 0 ≤ θ i ∧ θ i ≤ 1) (hP : ∀ᶠ i in l, ∀ t u h, 0 ≤ h → 0 ≤ P i t u h)
    (hp₀ : ∀ᶠ i in l, 0 ≤ (s₀ i).proposal ∧ (s₀ i).proposal ≤ H i)
    (ha : ∀ᶠ i in l, (s₀ i).time = a) (hy : Tendsto (fun i ↦ (s₀ i).value) l (𝓝 (y a)))
    (hH : Tendsto H l (𝓝 0)) :
    Tendsto (fun i ↦ ⨆ n, ‖y (adaptiveRun Φ (w i) (P i) (θ i) T (H i) (s₀ i) n).time -
      (adaptiveRun Φ (w i) (P i) (θ i) T (H i) (s₀ i) n).value‖) l (𝓝 0) := by
  obtain ⟨b, hb, herr⟩ := exists_tendsto_zero_forall_norm_sub_adaptiveRun_value_le (w := w)
    hp hh₀ hΦ hdef hθ hP hp₀ ha hy hH
  exact squeeze_zero' (.of_forall fun i ↦ Real.iSup_nonneg fun n ↦ norm_nonneg _)
    (herr.mono fun i hi ↦ ciSup_le hi) hb

/-- **Convergence at the final time.** Under the hypotheses of `TauCeti.nodal_error_tendsto_zero`,
if the `i`-th run is at the final time `T` after `N i` accepted steps, then its state there tends to
`y T`. -/
theorem tendsto_adaptiveRun_value (hp : p ≠ 0) (hh₀ : 0 < h₀)
    (hΦ : ∀ t h, a ≤ t → 0 ≤ h → h ≤ h₀ → t + h ≤ T → LipschitzWith L fun u ↦ Φ t u h)
    (hdef : ∀ t h, a ≤ t → 0 ≤ h → h ≤ h₀ → t + h ≤ T →
      ‖oneStepDefect Φ y t h‖ ≤ C * h ^ (p + 1))
    (hθ : ∀ᶠ i in l, 0 ≤ θ i ∧ θ i ≤ 1) (hP : ∀ᶠ i in l, ∀ t u h, 0 ≤ h → 0 ≤ P i t u h)
    (hp₀ : ∀ᶠ i in l, 0 ≤ (s₀ i).proposal ∧ (s₀ i).proposal ≤ H i)
    (ha : ∀ᶠ i in l, (s₀ i).time = a) (hy : Tendsto (fun i ↦ (s₀ i).value) l (𝓝 (y a)))
    (hH : Tendsto H l (𝓝 0)) {N : ι → ℕ}
    (hN : ∀ᶠ i in l, (adaptiveRun Φ (w i) (P i) (θ i) T (H i) (s₀ i) (N i)).time = T) :
    Tendsto (fun i ↦ (adaptiveRun Φ (w i) (P i) (θ i) T (H i) (s₀ i) (N i)).value) l
      (𝓝 (y T)) := by
  obtain ⟨b, hb, herr⟩ := exists_tendsto_zero_forall_norm_sub_adaptiveRun_value_le (w := w)
    hp hh₀ hΦ hdef hθ hP hp₀ ha hy hH
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun i ↦ norm_nonneg _) ?_ hb
  filter_upwards [herr, hN] with i hi hN
  simpa only [hN, norm_sub_rev (y T)] using hi (N i)

end TauCeti
