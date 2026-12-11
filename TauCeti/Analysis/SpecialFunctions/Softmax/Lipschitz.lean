/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import TauCeti.Analysis.SpecialFunctions.Softmax.Basic
public import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Stability of softmax event probabilities

Normalized exponential weights define probabilities on a nonempty finite type. This file
bounds how much the probability of an event changes when the log weights change, as used to
control the dependence of finite Gibbs distributions on their energies.

## Main results

* `TauCeti.abs_sum_exp_div_sub_sum_exp_div_le` — finite Boltzmann event probabilities change
  by at most one quarter of the width of the changes in their log weights.

## Implementation notes

For a nonempty event with nonempty complement, its Boltzmann probability is the sigmoid of
its log-odds. Log-sum-exp stability and the sigmoid's Lipschitz bound therefore control changes
of these probabilities. The empty and full events are handled directly.
-/

public section

namespace TauCeti

/-- **Boltzmann probabilities under a change of energies.** If the changes `f s - g s` of
log weights lie in `[l, u]`, the normalized exponential probabilities of every event differ
by at most `(u - l) / 4`. In particular a symmetric bound `δ` gives `δ / 2`, while a common
shift has no effect on the probabilities. -/
theorem abs_sum_exp_div_sub_sum_exp_div_le {ι : Type*} [Fintype ι] [Nonempty ι] {f g : ι → ℝ}
    {l u : ℝ} (h : ∀ s, l ≤ f s - g s ∧ f s - g s ≤ u) (A : Finset ι) :
    |(∑ s ∈ A, Real.exp (f s)) / ∑ s, Real.exp (f s) -
        (∑ s ∈ A, Real.exp (g s)) / ∑ s, Real.exp (g s)| ≤ (u - l) / 4 := by
  classical
  have hlu : l ≤ u := (h (Classical.arbitrary ι)).1.trans (h (Classical.arbitrary ι)).2
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simpa using (by linarith : (0 : ℝ) ≤ (u - l) / 4)
  rcases Aᶜ.eq_empty_or_nonempty with hAc | hAc
  · rw [(Finset.compl_eq_empty_iff A).1 hAc,
      div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne',
      div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne']
    simpa using (by linarith : (0 : ℝ) ≤ (u - l) / 4)
  -- The Boltzmann probability of `A` is the sigmoid of the log-odds of `A`.
  have hσ (F : ι → ℝ) : (∑ s ∈ A, Real.exp (F s)) / ∑ s, Real.exp (F s) =
      Real.sigmoid (Real.log (∑ s ∈ A, Real.exp (F s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (F s))) := by
    have hX := Finset.sum_pos (fun s _ ↦ Real.exp_pos (F s)) hA
    have hY := Finset.sum_pos (fun s _ ↦ Real.exp_pos (F s)) hAc
    rw [← Real.log_div hX.ne' hY.ne', Real.sigmoid_log (div_pos hX hY),
      ← Finset.sum_add_sum_compl A]
    field_simp
    ring
  rw [hσ f, hσ g]
  have hL := TauCeti.lipschitzWith_sigmoid.dist_le_mul
    (Real.log (∑ s ∈ A, Real.exp (f s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (f s)))
    (Real.log (∑ s ∈ A, Real.exp (g s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (g s)))
  simp only [Real.dist_eq, NNReal.coe_inv, NNReal.coe_ofNat] at hL
  refine hL.trans ?_
  have h₁ := A.log_sum_exp_sub_log_sum_exp_mem_Icc hA (fun s _ ↦ h s)
  have h₂ := Aᶜ.log_sum_exp_sub_log_sum_exp_mem_Icc hAc (fun s _ ↦ h s)
  have hdiff : |(Real.log (∑ s ∈ A, Real.exp (f s)) - Real.log (∑ s ∈ A, Real.exp (g s))) -
      (Real.log (∑ s ∈ Aᶜ, Real.exp (f s)) - Real.log (∑ s ∈ Aᶜ, Real.exp (g s)))| ≤ u - l := by
    rw [abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  rw [sub_sub_sub_comm]
  calc
    _ ≤ 4⁻¹ * (u - l) := mul_le_mul_of_nonneg_left hdiff (by norm_num)
    _ = _ := by ring

end TauCeti
