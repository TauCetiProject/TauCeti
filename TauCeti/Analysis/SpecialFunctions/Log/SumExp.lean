/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.Convex.Function
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Finite log-sum-exp identities and stability

Subtracting a constant before exponentiating and adding it back after taking the logarithm
preserves log-sum-exp on a nonempty finite set. Choosing the maximum makes every exponential
at most one and their sum lie between one and the cardinality. These exact real identities
underlie max-shift stabilization of log-domain algorithms; they assert no floating-point
error bounds.

`Finset.log_sum_exp_sub_log_sum_exp_mem_Icc` bounds changes of log-sum-exp by the changes of
the log weights, and `Finset.convexOn_log_sum_exp` shows that log-sum-exp is a convex function of
the log weights.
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

/-- **Log-sum-exp is convex.** The map `z ↦ log (∑ i ∈ s, exp (z i))` is convex on all of
`ι → ℝ`. For an empty `s` it is the constant `log 0 = 0`. -/
theorem convexOn_log_sum_exp (s : Finset ι) :
    ConvexOn ℝ Set.univ fun z : ι → ℝ ↦ log (∑ i ∈ s, exp (z i)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have hX := s.sum_exp_pos hs x
  have hY := s.sum_exp_pos hs y
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  rw [log_le_iff_le_exp (s.sum_exp_pos hs _)]
  -- Normalizing by `X = ∑ exp (x i)` and `Y = ∑ exp (y i)`, convexity of `exp` bounds each term
  -- by `exp (a log X + b log Y)` times a convex combination of two probability weights.
  have key (i : ι) : exp (a * x i + b * y i) ≤ exp (a * log (∑ j ∈ s, exp (x j)) +
      b * log (∑ j ∈ s, exp (y j))) * (a * (exp (x i) / ∑ j ∈ s, exp (x j)) +
        b * (exp (y i) / ∑ j ∈ s, exp (y j))) := by
    have h := convexOn_exp.2 (Set.mem_univ (x i - log (∑ j ∈ s, exp (x j))))
      (Set.mem_univ (y i - log (∑ j ∈ s, exp (y j)))) ha hb hab
    simp only [smul_eq_mul, exp_sub, exp_log hX, exp_log hY] at h
    calc exp (a * x i + b * y i)
        = exp (a * log (∑ j ∈ s, exp (x j)) + b * log (∑ j ∈ s, exp (y j))) *
            exp (a * (x i - log (∑ j ∈ s, exp (x j))) +
              b * (y i - log (∑ j ∈ s, exp (y j)))) := by
          rw [← exp_add]
          ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left h (exp_pos _).le
  calc ∑ i ∈ s, exp (a * x i + b * y i)
      ≤ ∑ i ∈ s, exp (a * log (∑ j ∈ s, exp (x j)) + b * log (∑ j ∈ s, exp (y j))) *
          (a * (exp (x i) / ∑ j ∈ s, exp (x j)) + b * (exp (y i) / ∑ j ∈ s, exp (y j))) :=
        sum_le_sum fun i _ ↦ key i
    _ = exp (a * log (∑ j ∈ s, exp (x j)) + b * log (∑ j ∈ s, exp (y j))) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_div, ← sum_div,
          div_self hX.ne', div_self hY.ne', mul_one, mul_one, hab, mul_one]

end Finset
