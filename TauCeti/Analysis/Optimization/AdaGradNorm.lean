/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.LipschitzSmooth
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# AdaGrad-Norm

AdaGrad-Norm is gradient descent whose step size adapts to the gradients seen so far through a
single scalar accumulator. With a step parameter `η` and gradients `g k = ∇ f (x k)`, it updates

`b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)`, `x (k + 1) = x k - (η / b (k + 1)) • g k`,

so that `b k ^ 2 = b 0 ^ 2 + ∑_{i < k} ‖g i‖ ^ 2`. The step `η / b (k + 1)` needs no knowledge of
the smoothness constant of `f`.

For a `K`-smooth `f` bounded below by `m` and every `η > 0` and every initial accumulator
`b 0`, the accumulator stays bounded. While `b k < η * K` there is nothing to prove. Once
`η * K ≤ b k₀`, every later step is at most `1 / K`, and sufficient decrease makes the potential
`f (x k) + η / 2 * b k` nonincreasing from `k₀` on, because
`‖g k‖ ^ 2 / b (k + 1) ≥ b (k + 1) - b k`. Hence `b k ≤ b k₀ + 2 * (f (x k₀) - m) / η` for all
`k`. A bounded accumulator bounds the sum of the squared gradient norms, so these are summable
and the gradients tend to `0`, whatever `η` and `b 0` are: unlike gradient descent with a fixed
step, the method needs no tuning to converge.

## Main statements

* `TauCeti.adaGradNorm_monotone`, `TauCeti.adaGradNorm_sq_eq_add_sum`: the accumulator is
  nondecreasing, and its square is the initial square plus the squared norms seen so far.
* `TauCeti.adaGradNorm_apply_succ_add_le`: once `η * K ≤ b k`, the step from `x k` decreases the
  potential `f (x k) + η / 2 * b k`.
* `TauCeti.adaGradNorm_le_add`: if `η * K ≤ b k₀`, then
  `b k ≤ b k₀ + 2 * (f (x k₀) - m) / η` for every `k`.
* `TauCeti.adaGradNorm_bddAbove`, `TauCeti.adaGradNorm_tendsto`: the accumulator is bounded and
  converges.
* `TauCeti.adaGradNorm_summable`, `TauCeti.tendsto_gradient_adaGradNorm`: the squared gradient
  norms are summable and the gradients tend to `0`.

## References

* R. Ward, X. Wu and L. Bottou, *AdaGrad stepsizes: sharp convergence over nonconvex
  landscapes*, ICML 2019, arXiv:1806.01811, Theorem 2.2 and its proof.
-/

public section

open Filter Finset Topology
open scoped NNReal Gradient

namespace TauCeti

section Accumulator

variable {F : Type*} [Norm F] {g : ℕ → F} {b : ℕ → ℝ}

/-- The accumulator `b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)` of AdaGrad-Norm is nondecreasing, whatever
the sign of `b 0`. -/
theorem adaGradNorm_monotone (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)) : Monotone b := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [hb]
  calc b k ≤ |b k| := le_abs_self _
    _ = √(b k ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √(b k ^ 2 + ‖g k‖ ^ 2) := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- After the first step, the accumulator of AdaGrad-Norm is nonnegative. -/
theorem adaGradNorm_succ_nonneg (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)) (k : ℕ) :
    0 ≤ b (k + 1) := by
  rw [hb]
  exact Real.sqrt_nonneg _

/-- The square of the accumulator of AdaGrad-Norm is the initial square plus the squared norms
seen so far: `b k ^ 2 = b 0 ^ 2 + ∑_{i < k} ‖g i‖ ^ 2`. -/
theorem adaGradNorm_sq_eq_add_sum (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)) (k : ℕ) :
    b k ^ 2 = b 0 ^ 2 + ∑ i ∈ range k, ‖g i‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hb, Real.sq_sqrt (by positivity), sum_range_succ, ih, add_assoc]

/-- The increment of the accumulator of AdaGrad-Norm is controlled by the new squared norm:
`b (k + 1) * (b (k + 1) - b k) ≤ ‖g k‖ ^ 2` when `0 ≤ b k`. -/
private theorem adaGradNorm_mul_sub_le (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)) {k : ℕ}
    (hk : 0 ≤ b k) : b (k + 1) * (b (k + 1) - b k) ≤ ‖g k‖ ^ 2 := by
  have hsq : b (k + 1) ^ 2 = b k ^ 2 + ‖g k‖ ^ 2 := by
    rw [hb, Real.sq_sqrt (by positivity)]
  have hmono : b k ≤ b (k + 1) := adaGradNorm_monotone hb k.le_succ
  -- The defect `‖g k‖ ^ 2 - b (k + 1) * (b (k + 1) - b k)` is `b k * (b (k + 1) - b k)`.
  nlinarith [mul_nonneg hk (sub_nonneg.2 hmono)]

end Accumulator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {f : E → ℝ} {η m : ℝ} {x : ℕ → E} {b : ℕ → ℝ}

/-- **The potential of AdaGrad-Norm decreases once the accumulator is large.** Let `f` be
`K`-smooth, `0 ≤ η`, and let `x` and `b` follow AdaGrad-Norm. If `η * K ≤ b k`, then
`f (x (k + 1)) + η / 2 * b (k + 1) ≤ f (x k) + η / 2 * b k`. -/
theorem adaGradNorm_apply_succ_add_le (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η)
    (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖∇ f (x k)‖ ^ 2))
    (hx : ∀ k, x (k + 1) = x k - (η / b (k + 1)) • ∇ f (x k)) {k : ℕ} (hk : η * K ≤ b k) :
    f (x (k + 1)) + η / 2 * b (k + 1) ≤ f (x k) + η / 2 * b k := by
  have hbk : 0 ≤ b k := (mul_nonneg hη K.coe_nonneg).trans hk
  have hmono : b k ≤ b (k + 1) := adaGradNorm_monotone hb k.le_succ
  have hdec := hf.apply_sub_smul_gradient_le (x k) (η / b (k + 1))
  rw [← hx] at hdec
  rcases (adaGradNorm_succ_nonneg hb k).eq_or_lt with h0 | hpos
  · -- The accumulator is still `0`, so the step size is `0` and nothing moves.
    have hbk0 : b k = 0 := le_antisymm (h0 ▸ hmono) hbk
    rw [← h0, div_zero, zero_mul, zero_mul, sub_zero] at hdec
    rw [← h0, hbk0]
    linarith
  · set s := η / b (k + 1) with hs_def
    have hs : 0 ≤ s := div_nonneg hη hpos.le
    -- The step `s` is at most `1 / K`, so sufficient decrease removes `s / 2 * ‖∇ f (x k)‖ ^ 2`.
    have hsK : s * K ≤ 1 := by
      rw [hs_def, div_mul_eq_mul_div]
      exact div_le_one_of_le₀ (hk.trans hmono) hpos.le
    have hhalf : s / 2 * ‖∇ f (x k)‖ ^ 2 ≤ s * (1 - K * s / 2) * ‖∇ f (x k)‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    -- The removed amount is at least `η / 2 * (b (k + 1) - b k)`.
    have hgain : η * (b (k + 1) - b k) ≤ s * ‖∇ f (x k)‖ ^ 2 := by
      calc η * (b (k + 1) - b k) = s * (b (k + 1) * (b (k + 1) - b k)) := by
            rw [hs_def]
            field_simp
        _ ≤ s * ‖∇ f (x k)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (adaGradNorm_mul_sub_le hb hbk) hs
    linarith

/-- Telescoped decrease of the potential of AdaGrad-Norm: if `η * K ≤ b k₀`, then
`f (x (k₀ + n)) + η / 2 * b (k₀ + n) ≤ f (x k₀) + η / 2 * b k₀` for every `n`. -/
theorem adaGradNorm_apply_add_le (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η)
    (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖∇ f (x k)‖ ^ 2))
    (hx : ∀ k, x (k + 1) = x k - (η / b (k + 1)) • ∇ f (x k)) {k₀ : ℕ} (hk₀ : η * K ≤ b k₀)
    (n : ℕ) : f (x (k₀ + n)) + η / 2 * b (k₀ + n) ≤ f (x k₀) + η / 2 * b k₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hk : η * K ≤ b (k₀ + n) := hk₀.trans (adaGradNorm_monotone hb (Nat.le_add_right _ _))
    rw [← add_assoc]
    exact (adaGradNorm_apply_succ_add_le hf hη hb hx hk).trans ih

/-- **The accumulator of AdaGrad-Norm is bounded.** Let `f` be `K`-smooth and bounded below by `m`,
let `0 < η`, and let `x` and `b` follow AdaGrad-Norm. If `η * K ≤ b k₀`, then
`b k ≤ b k₀ + 2 * (f (x k₀) - m) / η` for every `k`, before and after `k₀`. No first index is
needed: any `k₀` with `η * K ≤ b k₀` gives a bound. -/
theorem adaGradNorm_le_add (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (hη : 0 < η)
    (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖∇ f (x k)‖ ^ 2))
    (hx : ∀ k, x (k + 1) = x k - (η / b (k + 1)) • ∇ f (x k)) {k₀ : ℕ} (hk₀ : η * K ≤ b k₀)
    (k : ℕ) : b k ≤ b k₀ + 2 * (f (x k₀) - m) / η := by
  have hgap : 0 ≤ 2 * (f (x k₀) - m) / η := div_nonneg (by linarith [hm (x k₀)]) hη.le
  rcases le_total k k₀ with h | h
  · linarith [adaGradNorm_monotone hb h]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
    have hpot := adaGradNorm_apply_add_le hf hη.le hb hx hk₀ n
    rw [← sub_le_iff_le_add', le_div_iff₀ hη]
    linarith [hm (x (k₀ + n))]

/-- For a `K`-smooth function bounded below and `0 < η`, the accumulator of AdaGrad-Norm is
bounded above, for every initial accumulator `b 0`. -/
theorem adaGradNorm_bddAbove (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (hη : 0 < η)
    (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖∇ f (x k)‖ ^ 2))
    (hx : ∀ k, x (k + 1) = x k - (η / b (k + 1)) • ∇ f (x k)) : BddAbove (Set.range b) := by
  by_cases h : ∃ k₀, η * K ≤ b k₀
  · obtain ⟨k₀, hk₀⟩ := h
    exact ⟨_, Set.forall_mem_range.2 (adaGradNorm_le_add hf hm hη hb hx hk₀)⟩
  · push Not at h
    exact ⟨η * K, Set.forall_mem_range.2 fun k ↦ (h k).le⟩

/-- For a `K`-smooth function bounded below and `0 < η`, the accumulator of AdaGrad-Norm converges
to its supremum. -/
theorem adaGradNorm_tendsto (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (hη : 0 < η)
    (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖∇ f (x k)‖ ^ 2))
    (hx : ∀ k, x (k + 1) = x k - (η / b (k + 1)) • ∇ f (x k)) :
    Tendsto b atTop (𝓝 (⨆ k, b k)) :=
  tendsto_atTop_ciSup (adaGradNorm_monotone hb) (adaGradNorm_bddAbove hf hm hη hb hx)

/-- **AdaGrad-Norm converges on smooth functions without tuning.** For a `K`-smooth function
bounded below, every `0 < η` and every initial accumulator `b 0`, the squared gradient norms along
AdaGrad-Norm are summable. -/
theorem adaGradNorm_summable (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (hη : 0 < η)
    (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖∇ f (x k)‖ ^ 2))
    (hx : ∀ k, x (k + 1) = x k - (η / b (k + 1)) • ∇ f (x k)) :
    Summable fun k ↦ ‖∇ f (x k)‖ ^ 2 := by
  obtain ⟨B, hB⟩ := adaGradNorm_bddAbove hf hm hη hb hx
  refine summable_of_sum_range_le (c := B ^ 2) (fun _ ↦ sq_nonneg _) fun k ↦ ?_
  have hsq := adaGradNorm_sq_eq_add_sum hb (k + 1)
  rw [sum_range_succ] at hsq
  have hle : b (k + 1) ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (adaGradNorm_succ_nonneg hb k) (hB ⟨k + 1, rfl⟩) 2
  nlinarith [sq_nonneg (b 0), sq_nonneg ‖∇ f (x k)‖]

/-- For a `K`-smooth function bounded below, every `0 < η` and every initial accumulator `b 0`,
the gradients along AdaGrad-Norm tend to `0`. -/
theorem tendsto_gradient_adaGradNorm (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y)
    (hη : 0 < η) (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖∇ f (x k)‖ ^ 2))
    (hx : ∀ k, x (k + 1) = x k - (η / b (k + 1)) • ∇ f (x k)) :
    Tendsto (fun k ↦ ∇ f (x k)) atTop (𝓝 0) := by
  have h := (adaGradNorm_summable hf hm hη hb hx).tendsto_atTop_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa using h.sqrt

end TauCeti
