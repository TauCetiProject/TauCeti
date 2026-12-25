/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.ApproximateUnit.StrictlyPositive
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# Compressions of a strictly positive element that sum to one

Let `h` be a nonnegative element of a (possibly nonunital) C⋆-algebra `A`, with its canonical
sequence `e N = h * ((N + 1)⁻¹ + h)⁻¹`
(`TauCeti.CStarAlgebra.strictlyPositiveApproximateUnit`). There are nonnegative elements `r n`
of `A` with `∑ n < N + 1, r n * h * r n = e N * e N` for every `N`
(`TauCeti.CStarAlgebra.exists_seq_sum_mul_mul_eq`). When `h` is strictly positive, `e` is an
approximate unit, so `∑ n < N, (r n * h * r n) * a` converges to `a` for every `a : A`
(`TauCeti.CStarAlgebra.IsStrictlyPositive.exists_seq_tendsto_sum_mul_mul`).

If `h` were invertible, a single term `r = h ^ (-1 / 2)` would do. In general that element is
not available even as a multiplier, and the sum is needed.

The elements are `r n = f n (h)`, where `(f n t) ^ 2 * t = (g (n + 1) t) ^ 2 - (g n t) ^ 2` and
`g n t = n * t / (1 + n * t)`. The square makes `f n` vanish at `0`, so that only the nonunital
functional calculus is used.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 7.
-/

public section

open Filter Topology
open scoped NNReal

namespace TauCeti.CStarAlgebra

/-- The function `t * (n / (1 + n * t)) ^ 2`, whose product with `t` is the square of
`n * t / (1 + n * t)`. -/
private noncomputable def weight (n : ℕ) (t : ℝ≥0) : ℝ≥0 := t * (n * (1 + n * t)⁻¹) ^ 2

private theorem continuous_weight (n : ℕ) : Continuous (weight n) := by
  unfold weight
  fun_prop (disch := intro; positivity)

private theorem weight_zero_right (n : ℕ) : weight n 0 = 0 := by simp [weight]

private theorem weight_zero_left (t : ℝ≥0) : weight 0 t = 0 := by simp [weight]

private theorem monotone_weight (t : ℝ≥0) : Monotone fun n ↦ weight n t := by
  intro m n hmn
  have hmn' : (m : ℝ≥0) ≤ n := by exact_mod_cast hmn
  refine mul_le_mul_right (pow_le_pow_left₀ zero_le ?_ 2) t
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  calc (m : ℝ≥0) * (1 + n * t) = m + m * n * t := by ring
    _ ≤ n + m * n * t := by gcongr
    _ = n * (1 + m * t) := by ring

/-- The square root of the increment of `weight` from `n` to `n + 1`. -/
private noncomputable def root (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  NNReal.sqrt (weight (n + 1) t - weight n t)

private theorem continuous_root (n : ℕ) : Continuous (root n) :=
  NNReal.continuous_sqrt.comp ((continuous_weight (n + 1)).sub (continuous_weight n))

private theorem root_zero_right (n : ℕ) : root n 0 = 0 := by simp [root, weight_zero_right]

private theorem root_mul_mul_root (n : ℕ) (t : ℝ≥0) :
    root n t * t * root n t = (weight (n + 1) t - weight n t) * t := by
  rw [mul_right_comm, root, NNReal.mul_self_sqrt]

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

private theorem cfcₙ_root_mul_mul {h : A} (hh : 0 ≤ h) (n : ℕ) :
    cfcₙ (root n) h * h * cfcₙ (root n) h =
      cfcₙ (fun t ↦ (weight (n + 1) t - weight n t) * t) h := by
  have hr := (continuous_root n).continuousOn (s := quasispectrum ℝ≥0 h)
  conv_lhs => rw [← cfcₙ_id' ℝ≥0 h]
  rw [cfcₙ_id' ℝ≥0 h, ← funext (root_mul_mul_root n),
    cfcₙ_mul (fun t ↦ root n t * t) (root n) h (hr.mul continuousOn_id)
      (by simp) hr (root_zero_right n),
    cfcₙ_mul (root n) (fun t ↦ t) h hr (root_zero_right n) continuousOn_id rfl, cfcₙ_id' ℝ≥0 h]

private theorem sum_cfcₙ_root_mul_mul {h : A} (hh : 0 ≤ h) (N : ℕ) :
    ∑ n ∈ Finset.range N, cfcₙ (root n) h * h * cfcₙ (root n) h =
      cfcₙ (fun t ↦ weight N t * t) h := by
  induction N with
  | zero => simp [weight_zero_left]
  | succ N ih =>
    have hN : ContinuousOn (fun t ↦ weight N t * t) (quasispectrum ℝ≥0 h) :=
      ((continuous_weight N).mul continuous_id).continuousOn
    have hN' : ContinuousOn (fun t ↦ (weight (N + 1) t - weight N t) * t) (quasispectrum ℝ≥0 h) :=
      (((continuous_weight (N + 1)).sub (continuous_weight N)).mul continuous_id).continuousOn
    rw [Finset.sum_range_succ, ih, cfcₙ_root_mul_mul hh,
      ← cfcₙ_add _ _ h hN (by simp) hN' (by simp)]
    congr 1 with t
    rw [← add_mul, add_tsub_cancel_of_le (monotone_weight t N.le_succ)]

/-- There are nonnegative elements `r n` of `A` for which the partial sums of `∑ n, r n * h * r n`
are the squares of the terms `h * ((N + 1)⁻¹ + h)⁻¹` of `strictlyPositiveApproximateUnit h`. (These
terms are `0` unless `0 ≤ h`.) -/
theorem exists_seq_sum_mul_mul_eq (h : A) :
    ∃ r : ℕ → A, (∀ n, 0 ≤ r n) ∧ ∀ N, ∑ n ∈ Finset.range (N + 1), r n * h * r n =
      strictlyPositiveApproximateUnit h N * strictlyPositiveApproximateUnit h N := by
  by_cases hh : 0 ≤ h
  swap
  · exact ⟨0, fun _ ↦ le_rfl, fun N ↦ by simp [hh]⟩
  refine ⟨fun n ↦ cfcₙ (root n) h, fun n ↦ cfcₙ_nonneg_of_predicate, fun N ↦ ?_⟩
  have hc : Continuous fun t : ℝ≥0 ↦ t * (((N + 1 : ℕ) : ℝ≥0)⁻¹ + t)⁻¹ := by
    fun_prop (disch := intro; positivity)
  rw [sum_cfcₙ_root_mul_mul hh, strictlyPositiveApproximateUnit_def,
    ← cfcₙ_mul _ _ h hc.continuousOn (by simp) hc.continuousOn (by simp)]
  congr 1 with t
  unfold weight
  have hN : ((N + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
  have h₂ : ((N + 1 : ℕ) : ℝ≥0)⁻¹ + t =
      ((N + 1 : ℕ) : ℝ≥0)⁻¹ * (1 + ((N + 1 : ℕ) : ℝ≥0) * t) := by
    rw [mul_add, mul_one, inv_mul_cancel_left₀ hN]
  rw [h₂, mul_inv, inv_inv]
  ring_nf

/-- **A strictly positive element is compressed to an approximate unit.** If `h` is strictly
positive, there are nonnegative elements `r n` of `A` for which the partial sums of
`∑ n, r n * h * r n` have norm at most `1` and `∑ n < N, r n * h * r n * a → a` for every
`a : A`. -/
theorem IsStrictlyPositive.exists_seq_tendsto_sum_mul_mul {h : A}
    (hh : CStarAlgebra.IsStrictlyPositive h) :
    ∃ r : ℕ → A, (∀ n, 0 ≤ r n) ∧ (∀ N, ‖∑ n ∈ Finset.range N, r n * h * r n‖ ≤ 1) ∧
      ∀ a : A, Tendsto (fun N ↦ (∑ n ∈ Finset.range N, r n * h * r n) * a) atTop (𝓝 a) := by
  obtain ⟨r, hr, hsum⟩ := exists_seq_sum_mul_mul_eq h
  have he (N : ℕ) := norm_strictlyPositiveApproximateUnit_le_one h N
  refine ⟨r, hr, fun N ↦ ?_, fun a ↦ ?_⟩
  · cases N with
    | zero => simp
    | succ N =>
      rw [hsum]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (he N)).trans (he N))
  · rw [← tendsto_add_atTop_iff_nat 1]
    simp only [hsum]
    have ht : Tendsto (fun N ↦ strictlyPositiveApproximateUnit h N * a) atTop (𝓝 a) :=
      hh.isIncreasingApproximateUnit.tendsto_mul_right a
    rw [tendsto_iff_norm_sub_tendsto_zero] at ht ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by simpa using ht.add ht)
    set e := strictlyPositiveApproximateUnit h N
    calc ‖e * e * a - a‖ = ‖e * (e * a - a) + (e * a - a)‖ := by
          rw [mul_sub, mul_assoc, sub_add_sub_cancel]
      _ ≤ ‖e * a - a‖ + ‖e * a - a‖ := by
          refine (norm_add_le _ _).trans (add_le_add_left ((norm_mul_le _ _).trans ?_) _)
          exact mul_le_of_le_one_left (norm_nonneg _) (he N)

end TauCeti.CStarAlgebra
