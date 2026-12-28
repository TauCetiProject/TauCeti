/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite log-sum-exp identities and stability

Subtracting a constant before exponentiating and adding it back after taking the logarithm
preserves log-sum-exp on a nonempty finite set. Choosing the maximum makes every exponential
at most one and their sum lie between one and the cardinality. These exact real identities
underlie max-shift stabilization of log-domain algorithms; they assert no floating-point
error bounds.

`Finset.log_sum_exp_sub_log_sum_exp_mem_Icc` bounds changes of log-sum-exp by the changes of
the log weights. `Finset.lipschitzWith_log_sum_mul_exp` is its form for weighted sums: with
nonnegative weights `w`, the function `x ↦ log (∑ i ∈ s, w i * exp (x i))` is `1`-Lipschitz for
the sup norm.
-/

public section

open Real

namespace Finset

variable {ι : Type*}

/-- A sum of exponentials over a nonempty finite set is positive. -/
theorem sum_exp_pos (s : Finset ι) (hs : s.Nonempty) (f : ι → ℝ) :
    0 < ∑ i ∈ s, exp (f i) :=
  sum_pos (fun i _ ↦ exp_pos (f i)) hs

/-- Log-sum-exp is unchanged by subtracting a common shift inside the exponentials and
adding it back outside the logarithm. The nonempty hypothesis excludes `log 0`. -/
theorem log_sum_exp_eq_add_log_sum_exp_sub (s : Finset ι) (hs : s.Nonempty)
    (f : ι → ℝ) (c : ℝ) :
    log (∑ i ∈ s, exp (f i)) = c + log (∑ i ∈ s, exp (f i - c)) := by
  have hpos : 0 < ∑ i ∈ s, exp (f i) := s.sum_exp_pos hs f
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

/-- **Weighted log-sum-exp is `1`-Lipschitz for the sup norm.** The weights may vanish; if they all
do, the function is constant, since `Real.log 0 = 0`. -/
theorem lipschitzWith_log_sum_mul_exp [Fintype ι] (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    LipschitzWith 1 fun x : ι → ℝ ↦ log (∑ i ∈ s, w i * exp (x i)) := by
  classical
  -- Drop the terms of weight zero and move the other weights into the exponent.
  have hsum (x : ι → ℝ) : ∑ i ∈ s, w i * exp (x i) =
      ∑ i ∈ s with w i ≠ 0, exp (log (w i) + x i) := by
    rw [← sum_filter_of_ne fun i _ h ↦ left_ne_zero_of_mul h]
    refine sum_congr rfl fun i hi ↦ ?_
    obtain ⟨his, hi0⟩ := mem_filter.1 hi
    rw [exp_add, exp_log ((hw i his).lt_of_ne' hi0)]
  simp_rw [hsum]
  rcases (s.filter fun i ↦ w i ≠ 0).eq_empty_or_nonempty with hs | hs
  · simpa only [hs, sum_empty] using LipschitzWith.const' (log 0)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, NNReal.coe_one, one_mul]
  refine abs_le.2 (log_sum_exp_sub_log_sum_exp_mem_Icc _ hs fun i _ ↦ ?_)
  rw [add_sub_add_left_eq_sub]
  exact abs_le.1 (dist_le_pi_dist x y i)

end Finset
