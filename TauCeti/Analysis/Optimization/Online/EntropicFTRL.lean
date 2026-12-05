/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GameTheory.Hedge
import TauCeti.Analysis.MeanInequalities.LogSum
import Mathlib.Tactic.Ring

/-!
# Entropic follow the regularized leader

The negative entropy regularizer on the probability simplex turns cumulative linear losses
into exponential weights. For a nonempty action type, Hedge maximizes payoffs, so its play
against the *negated* losses is the unique minimizer of the entropic objective. The minimum is
minus the logarithm of the partition function. These statements hold for every real learning
rate, including zero.

The objective gap is the finite relative entropy against Hedge's strictly positive strategy;
the log-sum inequality and its equality case give optimality and uniqueness, even for
competitors on the boundary of the simplex.

## References

* F. Orabona, *Online Learning: A Modern Introduction Using Convex Optimization*,
  arXiv:1912.13213, Sections 6.6 and 7.5, for exponential weights as entropic
  follow the regularized leader.
-/

public section

open Finset Matrix Real

namespace TauCeti.OnlineConvexOptimization

variable {ι : Type*} [Fintype ι]

/-- Negative entropy plus the cumulative linear loss, scaled by the learning rate `η`.
At time `t` the sum uses precisely the losses of rounds before `t`. -/
noncomputable def entropicObjective (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (q : ι → ℝ) : ℝ :=
  ∑ a, q a * log (q a) + η * ∑ s ∈ range t, g s ⬝ᵥ q

theorem entropicObjective_def (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) (q : ι → ℝ) :
    entropicObjective η g t q = ∑ a, q a * log (q a) + η * ∑ s ∈ range t, g s ⬝ᵥ q :=
  (rfl)

private theorem entropicObjective_eq_sum_mul_log_div_sub_log
    (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) {q : ι → ℝ} (hq : q ∈ simplex ι) :
    entropicObjective η g t q =
      ∑ a, q a * log (q a / (hedge η).play (fun s ↦ -g s) t a) -
        log (hedgePotential η (fun s ↦ -g s) t) := by
  have : Nonempty ι := ((simplex_def ι) ▸ hq).choose.nonempty
  have hZ : 0 < hedgePotential η (fun s ↦ -g s) t := by
    rw [hedgePotential_apply]
    exact sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  have hlog (a : ι) : log ((hedge η).play (fun s ↦ -g s) t a) =
      -(η * ∑ s ∈ range t, g s a) - log (hedgePotential η (fun s ↦ -g s) t) := by
    rw [hedge_play_apply, ← hedgePotential_apply, log_div (exp_ne_zero _) hZ.ne', log_exp]
    simp
  have hterm (a : ι) : q a * log (q a / (hedge η).play (fun s ↦ -g s) t a) =
      q a * log (q a) + η * (∑ s ∈ range t, g s a) * q a +
        q a * log (hedgePotential η (fun s ↦ -g s) t) := by
    by_cases ha : q a = 0
    · simp [ha]
    have hp : (hedge η).play (fun s ↦ -g s) t a ≠ 0 := by
      rw [hedge_play_apply, ← hedgePotential_apply]
      exact div_ne_zero (exp_ne_zero _) hZ.ne'
    rw [log_div ha hp, hlog]
    ring
  simp_rw [hterm]
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, (mem_simplex_iff.mp hq).2, one_mul]
  rw [entropicObjective_def]
  simp_rw [dotProduct, mul_sum, sum_mul]
  rw [sum_comm]
  simp only [mul_assoc, add_sub_cancel_right]

/-- The entropic objective is bounded below by minus the log partition function of Hedge
against the negated losses. No positivity assumption on the learning rate is needed. -/
theorem neg_log_hedgePotential_le_entropicObjective
    (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) {q : ι → ℝ} (hq : q ∈ simplex ι) :
    -log (hedgePotential η (fun s ↦ -g s) t) ≤ entropicObjective η g t q := by
  have : Nonempty ι := ((simplex_def ι) ▸ hq).choose.nonempty
  have hp := mem_simplex_iff.mp (hedge_play_mem_simplex η (fun s ↦ -g s) t)
  have h := sum_mul_log_div_le (s := univ) (a := q)
    (b := (hedge η).play (fun s ↦ -g s) t) (fun a _ ↦ (mem_simplex_iff.mp hq).1 a)
    (fun a _ ↦ by
      rw [hedge_play_apply]
      exact div_pos (exp_pos _) (sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty))
  rw [(mem_simplex_iff.mp hq).2, hp.2] at h
  simp only [div_self one_ne_zero, log_one, mul_zero] at h
  rw [entropicObjective_eq_sum_mul_log_div_sub_log η g t hq]
  linarith

/-- Equality in the entropic variational bound characterizes exactly Hedge's play against
negated losses, including when competitors have zero coordinates. -/
theorem entropicObjective_eq_neg_log_hedgePotential_iff
    (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) {q : ι → ℝ} (hq : q ∈ simplex ι) :
    entropicObjective η g t q = -log (hedgePotential η (fun s ↦ -g s) t) ↔
      q = (hedge η).play (fun s ↦ -g s) t := by
  have : Nonempty ι := ((simplex_def ι) ▸ hq).choose.nonempty
  have hp := mem_simplex_iff.mp (hedge_play_mem_simplex η (fun s ↦ -g s) t)
  have he := sum_mul_log_div_eq_iff (s := univ) (a := q)
    (b := (hedge η).play (fun s ↦ -g s) t) (fun a _ ↦ (mem_simplex_iff.mp hq).1 a)
    (fun a _ ↦ by
      rw [hedge_play_apply]
      exact div_pos (exp_pos _) (sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty))
  rw [(mem_simplex_iff.mp hq).2, hp.2] at he
  simp only [div_self one_ne_zero, log_one, mul_zero] at he
  rw [entropicObjective_eq_sum_mul_log_div_sub_log η g t hq]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := he.mp (by linarith)
    have hc1 : c = 1 := by
      have hs := sum_congr rfl hc
      rw [(mem_simplex_iff.mp hq).2, ← mul_sum, hp.2, mul_one] at hs
      exact hs.symm
    funext a
    simpa [hc1] using hc a (mem_univ a)
  · rintro rfl
    have hs := he.mpr ⟨1, fun _ _ ↦ by simp⟩
    linarith

/-- The minimum value of the entropic objective is minus the log partition function. -/
@[simp]
theorem entropicObjective_hedge_play_neg
    (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) :
    entropicObjective η g t ((hedge η).play (fun s ↦ -g s) t) =
      -log (hedgePotential η (fun s ↦ -g s) t) := by
  cases isEmpty_or_nonempty ι
  · simp [entropicObjective_def]
  exact (entropicObjective_eq_neg_log_hedgePotential_iff η g t
    (hedge_play_mem_simplex η (fun s ↦ -g s) t)).mpr rfl

/-- Hedge against negated losses minimizes the entropic follow-the-regularized-leader
objective on the probability simplex. -/
theorem hedge_play_neg_isMinOn_entropicObjective
    (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) :
    IsMinOn (entropicObjective η g t) (simplex ι) ((hedge η).play (fun s ↦ -g s) t) := by
  intro q hq
  rw [entropicObjective_hedge_play_neg]
  exact neg_log_hedgePotential_le_entropicObjective η g t hq

/-- Among points of the simplex, the only minimizer of the entropic objective is Hedge
against negated losses. -/
@[simp]
theorem isMinOn_entropicObjective_iff
    (η : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) {q : ι → ℝ} (hq : q ∈ simplex ι) :
    IsMinOn (entropicObjective η g t) (simplex ι) q ↔
      q = (hedge η).play (fun s ↦ -g s) t := by
  have : Nonempty ι := ((simplex_def ι) ▸ hq).choose.nonempty
  constructor
  · intro h
    apply (entropicObjective_eq_neg_log_hedgePotential_iff η g t hq).mp
    apply le_antisymm
    · simpa using h (hedge_play_mem_simplex η (fun s ↦ -g s) t)
    · exact neg_log_hedgePotential_le_entropicObjective η g t hq
  · rintro rfl
    exact hedge_play_neg_isMinOn_entropicObjective η g t

end TauCeti.OnlineConvexOptimization
