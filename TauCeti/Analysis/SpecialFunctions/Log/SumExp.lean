/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Field
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Finite log-sum-exp identities and stability

Subtracting a constant before exponentiating and adding it back after taking the logarithm
preserves log-sum-exp on a nonempty finite set. Choosing the maximum makes every exponential
at most one and their sum lie between one and the cardinality. These exact real identities
underlie max-shift stabilization of log-domain algorithms; they assert no floating-point
error bounds.

`Finset.log_sum_exp_sub_log_sum_exp_mem_Icc` bounds changes of log-sum-exp by the changes of
the log weights. `TauCeti.abs_sum_exp_div_sub_sum_exp_div_le` then bounds the change of a finite
Boltzmann event probability by one quarter of the width of those changes.
-/

public section

open Real

namespace Finset

variable {ι : Type*}

/-- Log-sum-exp is unchanged by subtracting a common shift inside the exponentials and
adding it back outside the logarithm. The nonempty hypothesis excludes `log 0`. -/
theorem log_sum_exp_eq_add_log_sum_exp_sub (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (c : ℝ) :
    log (∑ i ∈ s, exp (f i)) = c + log (∑ i ∈ s, exp (f i - c)) := by
  have hpos : 0 < ∑ i ∈ s, exp (f i) := sum_pos (fun i _ ↦ exp_pos (f i)) hs
  simp_rw [exp_sub, ← sum_div]
  rw [log_div hpos.ne' (exp_ne_zero c), log_exp, add_sub_cancel]

/-- Subtracting the maximum makes each exponential at most one. -/
theorem exp_sub_sup'_le_one (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ)
    {i : ι} (hi : i ∈ s) : exp (f i - s.sup' hs f) ≤ 1 :=
  exp_le_one_iff.mpr (sub_nonpos.mpr (le_sup' f hi))

/-- The sum of exponentials shifted by their maximum is at most the number of terms. -/
theorem sum_exp_sub_sup'_le_card (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    ∑ i ∈ s, exp (f i - s.sup' hs f) ≤ s.card := by
  simpa using sum_le_sum (fun i hi ↦ s.exp_sub_sup'_le_one hs f hi)

/-- The sum of exponentials shifted by their maximum is at least one: a maximizing term
has exponential one. -/
theorem one_le_sum_exp_sub_sup' (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    1 ≤ ∑ i ∈ s, exp (f i - s.sup' hs f) := by
  obtain ⟨i, hi, hmax⟩ := s.exists_mem_eq_sup' hs f
  simpa [hmax] using single_le_sum (fun j _ ↦ exp_nonneg (f j - s.sup' hs f)) hi


/-- The change of log-sum-exp lies between the lower and upper changes of the log weights. -/
theorem log_sum_exp_sub_log_sum_exp_mem_Icc {ι : Type*} (B : Finset ι) (hB : B.Nonempty)
    {f g : ι → ℝ} {l u : ℝ} (h : ∀ s ∈ B, f s - g s ∈ Set.Icc l u) :
    Real.log (∑ s ∈ B, Real.exp (f s)) - Real.log (∑ s ∈ B, Real.exp (g s)) ∈
      Set.Icc l u := by
  have hle {f g : ι → ℝ} {δ : ℝ} (hfg : ∀ s ∈ B, f s ≤ g s + δ) :
      Real.log (∑ s ∈ B, Real.exp (f s)) ≤ Real.log (∑ s ∈ B, Real.exp (g s)) + δ := by
    rw [← Real.log_exp δ, ← Real.log_mul (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hB).ne'
      (Real.exp_pos δ).ne', Finset.sum_mul]
    refine Real.log_le_log (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hB)
      (Finset.sum_le_sum fun s hs ↦ ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (hfg s hs)
  constructor
  · linarith [hle (f := g) (g := f) (δ := -l) fun s hs ↦ by linarith [(h s hs).1]]
  · linarith [hle (f := f) (g := g) (δ := u) fun s hs ↦ by linarith [(h s hs).2]]

end Finset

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
  rw [sub_sub_sub_comm, inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  norm_num [mul_div_cancel₀]
  rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

end TauCeti
