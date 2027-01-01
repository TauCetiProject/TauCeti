/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.ODE.Adaptive.Completion
public import TauCeti.Analysis.ODE.Adaptive.Reconstruction
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A uniform bound for the Heun–Euler indicator and completion of its controller

At a trial state `(t, u)` with step `h`, the two stages of the Heun–Euler pair `heunEulerPair` are
`k₁ = f t u` and `k₂ = f (t + h) (u + h • k₁)`, and the difference `Δ` of its higher and lower
outputs is `(h / 2) • (k₂ - k₁)`. The stage difference `k₁ - k₂` is the residual of the Euler
segment at the end of the step, so the Euler residual envelope `TauCeti.norm_euler_residual_le`
bounds the indicator: if `h ≥ 0`, `f (t + h)` is `K`-Lipschitz and
`‖f (t + h) u - f t u‖ ≤ M h`, then

  `‖Δ‖ ≤ (M + K ‖f t u‖) h² / 2`.

For `f t u = u` with `M = 0` and `K = 1` this is an equality.

A bound `‖k₂ - k₁‖ ≤ C h`, uniform over the admissible trials at the states an adaptive run
reaches, thus gives the power bound `‖Δ‖ ≤ (C / 2) h²` of exponent `2`. An indicator `w` with
`0 ≤ w ≤ c ‖Δ‖`, such as `‖Δ‖ / tol` for a tolerance `tol > 0`, then satisfies the hypothesis of
the completion theorem `TauCeti.indicatorRun_completion` for the clipped I-controller with
`Cw = c C / 2`. This gives finite completion of the embedded Heun–Euler controller directly from
bounds on the field: no exact solution of a restarted problem and no reliability of the indicator
as an error estimate are involved. The step `Φ` that advances the state is arbitrary; the embedded
controller uses Heun's increment `ButcherTableau.heun.increment f`.

## Main results

* `TauCeti.norm_heunEulerPair_highOutput_sub_lowOutput`: `‖Δ‖ = |h| / 2 * ‖k₂ - k₁‖`.
* `TauCeti.norm_heunEulerPair_highOutput_sub_lowOutput_le`: the bound
  `‖Δ‖ ≤ (M + K ‖f t u‖) h² / 2` for a field that is `K`-Lipschitz on a set containing `u` and the
  Euler endpoint `u + h • f t u`.
* `TauCeti.heunEulerRun_completion`: completion of the run with the clipped I-controller of
  exponent `2` for an indicator `0 ≤ w ≤ c ‖Δ‖`, when `‖k₂ - k₁‖ ≤ C h` at every admissible trial
  of every state the run reaches.
* `TauCeti.heunEulerRun_completion_of_lipschitzOnWith`: the same conclusion with `C = Cf` when, at
  every admissible trial of the `n`-th state `(t, u)`, `f (t + h)` is `K n`-Lipschitz on a set
  containing `u` and `u + h • f t u` and `‖f (t + h) u - f t u‖ ≤ M n h`, with
  `M n + K n ‖f t u‖ ≤ Cf` at the states the run reaches before the final time.

## References

* E. Süli, *B6.1 Numerical Solution of Differential Equations I: Initial-value problems*,
  lecture notes, University of Oxford, 25 February 2022, Section 5, Definition 15 and Example 7:
  embedded Runge–Kutta pairs and the Heun–Euler pair. <https://people.maths.ox.ac.uk/suli/nsde.pdf>
-/

public section

open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E → E} {t h : ℝ} {u : E}
  {K : ℝ≥0}

/-! ### The Heun–Euler indicator at a single trial -/

/-- The norm of the difference of the two outputs of the Heun–Euler pair is `|h| / 2` times the
norm of the difference of its two stages `f (t + h) (u + h • f t u)` and `f t u`. -/
theorem norm_heunEulerPair_highOutput_sub_lowOutput (f : ℝ → E → E) (t : ℝ) (u : E) (h : ℝ) :
    ‖heunEulerPair.highOutput f t u h - heunEulerPair.lowOutput f t u h‖ =
      |h| / 2 * ‖f (t + h) (u + h • f t u) - f t u‖ := by
  rw [heunEulerPair_highOutput_sub_lowOutput, norm_smul, Real.norm_eq_abs, abs_div,
    abs_two]
  simp

/-- **The Heun–Euler indicator bound.** Let `h ≥ 0`, let `f (t + h)` be `K`-Lipschitz on a set
containing `u` and the Euler endpoint `u + h • f t u`, and let `‖f (t + h) u - f t u‖ ≤ M h`. Then
the difference of the two outputs of the Heun–Euler pair is at most `(M + K ‖f t u‖) h² / 2`. -/
theorem norm_heunEulerPair_highOutput_sub_lowOutput_le {S : Set E} {M : ℝ} (hh : 0 ≤ h)
    (hf : LipschitzOnWith K (f (t + h)) S) (hu : u ∈ S) (huh : u + h • f t u ∈ S)
    (hM : ‖f (t + h) u - f t u‖ ≤ M * h) :
    ‖heunEulerPair.highOutput f t u h - heunEulerPair.lowOutput f t u h‖ ≤
      (M + K * ‖f t u‖) * h ^ 2 / 2 := by
  rw [norm_heunEulerPair_highOutput_sub_lowOutput, abs_of_nonneg hh, norm_sub_rev]
  calc h / 2 * ‖f t u - f (t + h) (u + h • f t u)‖ ≤ h / 2 * ((M + K * ‖f t u‖) * h) :=
        mul_le_mul_of_nonneg_left (norm_euler_residual_le hh hf hu huh hM) (by positivity)
    _ = (M + K * ‖f t u‖) * h ^ 2 / 2 := by ring

/-! ### Completion of the embedded Heun–Euler controller -/

variable {Φ : ℝ → E → ℝ → E} {w : ℝ → E → ℝ → ℝ} {θ T Hmax : ℝ} {s₀ : AdaptiveState E} {n : ℕ}

/-- **Completion of the embedded Heun–Euler controller.** Let `w` be an indicator with
`0 ≤ w t u h ≤ c ‖Δ‖` at every admissible trial of every state the run reaches, where `Δ` is the
difference of the two outputs of the Heun–Euler pair and `c > 0`; for instance `w = ‖Δ‖ / tol`.
Run the clipped I-controller `TauCeti.indicatorProposal w σ gmin gmax 2`, with `σ > 0`,
`gmin > 0` and `gmax ≥ 1`, with rejection factor `0 < θ < 1` and any step `Φ`, from a state
at a time at most `T` with `0 < s₀.proposal ≤ Hmax`. Suppose that at every state `(t, u)` the run
reaches, every admissible trial `0 < h ≤ Hmax` with `h ≤ T - t` satisfies
`‖f (t + h) (u + h • f t u) - f t u‖ ≤ C h`, with `C > 0`. Then the run reaches `T` after
`⌈(T - s₀.time) / m⌉₊` accepted steps, where `m = min s₀.proposal (min θ (gmin σ) * √(2 / (c C)))`.
-/
theorem heunEulerRun_completion {σ gmin gmax c C : ℝ} (hθ : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ)
    (hgmin : 0 < gmin) (hgmax : 1 ≤ gmax) (hc : 0 < c) (hC : 0 < C)
    (h₀ : s₀.time ≤ T) (hp₀ : 0 < s₀.proposal) (hH₀ : s₀.proposal ≤ Hmax)
    (hw₀ : ∀ n h, 0 < h → h ≤ Hmax →
      h ≤ T - (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time →
      0 ≤ w (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time
        (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value h)
    (hw : ∀ n h, 0 < h → h ≤ Hmax →
      h ≤ T - (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time →
      w (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time
          (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value h ≤
        c * ‖heunEulerPair.highOutput f
              (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time
              (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value h -
            heunEulerPair.lowOutput f
              (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time
              (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value h‖)
    (hk : ∀ n h, 0 < h → h ≤ Hmax →
      h ≤ T - (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time →
      ‖f ((adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time + h)
          ((adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value +
            h • f (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time
              (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value) -
        f (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time
          (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value‖ ≤ C * h)
    (hn : ⌈(T - s₀.time) / min s₀.proposal (min θ (gmin * σ) * √(2 / (c * C)))⌉₊ ≤ n) :
    (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time = T := by
  -- For `gmax < gmin` the clipped factor is constantly `gmax`, as it is for the limits
  -- `gmax ≤ gmax` with the safety factor `gmin * σ / gmax`.
  obtain ⟨g, σ', hg₀, hσ', hg, hgσ, hP⟩ : ∃ g σ' : ℝ, 0 < g ∧ 0 < σ' ∧ g ≤ gmax ∧
      g * σ' = gmin * σ ∧ indicatorProposal w σ' g gmax 2 = indicatorProposal w σ gmin gmax 2 := by
    rcases le_or_gt gmin gmax with hg | hg
    · exact ⟨gmin, σ, hgmin, hσ, hg, rfl, rfl⟩
    refine ⟨gmax, gmin * σ / gmax, by linarith, by positivity, le_rfl, by field_simp, ?_⟩
    funext t u h
    simp only [indicatorProposal_def]
    by_cases hx : w t u h = 0
    · simp [hx]
    rw [proposalFactor_of_ne_zero _ _ _ _ hx, proposalFactor_of_ne_zero _ _ _ _ hx,
      min_eq_left (le_max_left _ _), min_eq_left (hg.le.trans (le_max_left _ _))]
  rw [← hP] at hw₀ hw hk ⊢
  rw [← hgσ] at hn
  have hsqrt (x : ℝ) : x ^ ((2 : ℕ) : ℝ)⁻¹ = √x := by
    rw [Real.sqrt_eq_rpow, Nat.cast_ofNat, one_div]
  have hm : min (θ * (1 / (c * C / 2)) ^ ((2 : ℕ) : ℝ)⁻¹)
      (g * (σ' ^ 2 / (c * C / 2)) ^ ((2 : ℕ) : ℝ)⁻¹) = min θ (g * σ') * √(2 / (c * C)) := by
    have h₁ : 1 / (c * C / 2) = 2 / (c * C) := by field_simp
    have h₂ : σ' ^ 2 / (c * C / 2) = σ' ^ 2 * (2 / (c * C)) := by field_simp
    rw [hsqrt, hsqrt, h₁, h₂, Real.sqrt_mul (sq_nonneg σ'), Real.sqrt_sq hσ'.le, ← mul_assoc,
      min_mul_of_nonneg _ _ (Real.sqrt_nonneg _)]
  refine indicatorRun_completion (Cw := c * C / 2) hθ hθ1 hσ' hg₀ hg hgmax two_ne_zero
    (by positivity) h₀ hp₀ hH₀ hw₀ (fun n h hh hhH hhT ↦ ?_) (hm ▸ hn)
  refine (hw n h hh hhH hhT).trans ?_
  rw [norm_heunEulerPair_highOutput_sub_lowOutput, abs_of_pos hh]
  calc c * (h / 2 * ‖_‖) ≤ c * (h / 2 * (C * h)) := by
        gcongr
        exact hk n h hh hhH hhT
    _ = c * C / 2 * h ^ 2 := by ring

/-- **Completion of the embedded Heun–Euler controller for a locally Lipschitz field.** Under the
hypotheses of `TauCeti.heunEulerRun_completion` on the controller and the indicator, suppose that
at the `n`-th state `(t, u)` of the run every admissible trial `0 < h ≤ Hmax` with `h ≤ T - t`
satisfies the following: `f (t + h)` is `K n`-Lipschitz on a set `S n` containing `u` and the Euler
endpoint `u + h • f t u`, and `‖f (t + h) u - f t u‖ ≤ M n * h`. Suppose also that
`M n + K n ‖f t u‖ ≤ Cf` whenever `t < T`, with `Cf > 0`. Then the run reaches `T` after
`⌈(T - s₀.time) / m⌉₊` accepted steps, where
`m = min s₀.proposal (min θ (gmin σ) * √(2 / (c Cf)))`. -/
theorem heunEulerRun_completion_of_lipschitzOnWith {σ gmin gmax c Cf : ℝ} {M : ℕ → ℝ}
    {K : ℕ → ℝ≥0} {S : ℕ → Set E} (hθ : 0 < θ) (hθ1 : θ < 1) (hσ : 0 < σ) (hgmin : 0 < gmin)
    (hgmax : 1 ≤ gmax) (hc : 0 < c) (hCf : 0 < Cf) (h₀ : s₀.time ≤ T) (hp₀ : 0 < s₀.proposal)
    (hH₀ : s₀.proposal ≤ Hmax)
    (hw₀ : ∀ n h, 0 < h → h ≤ Hmax →
      h ≤ T - (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time →
      0 ≤ w (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time
        (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value h)
    (hw : ∀ n h, 0 < h → h ≤ Hmax →
      h ≤ T - (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time →
      w (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time
          (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value h ≤
        c * ‖heunEulerPair.highOutput f
              (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time
              (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value h -
            heunEulerPair.lowOutput f
              (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time
              (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value h‖)
    (hf : ∀ n h, 0 < h → h ≤ Hmax →
      h ≤ T - (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time →
      LipschitzOnWith (K n)
        (f ((adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time + h)) (S n))
    (hu : ∀ n, (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time < T →
      (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value ∈ S n)
    (huh : ∀ n h, 0 < h → h ≤ Hmax →
      h ≤ T - (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time →
      (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value +
        h • f (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time
          (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value ∈ S n)
    (hM : ∀ n h, 0 < h → h ≤ Hmax →
      h ≤ T - (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time →
      ‖f ((adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time + h)
          (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value -
        f (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time
          (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value‖ ≤ M n * h)
    (hMC : ∀ n, (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time < T →
      M n + K n * ‖f (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time
        (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).value‖ ≤ Cf)
    (hn : ⌈(T - s₀.time) / min s₀.proposal (min θ (gmin * σ) * √(2 / (c * Cf)))⌉₊ ≤ n) :
    (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time = T := by
  refine heunEulerRun_completion hθ hθ1 hσ hgmin hgmax hc hCf h₀ hp₀ hH₀ hw₀ hw
    (fun n h hh hhH hhT ↦ ?_) hn
  have hT : (adaptiveRun Φ w (indicatorProposal w σ gmin gmax 2) θ T Hmax s₀ n).time < T := by
    linarith
  rw [norm_sub_rev]
  refine (norm_euler_residual_le hh.le (hf n h hh hhH hhT) (hu n hT) (huh n h hh hhH hhT)
    (hM n h hh hhH hhT)).trans ?_
  exact mul_le_mul_of_nonneg_right (hMC n hT) hh.le

end TauCeti
