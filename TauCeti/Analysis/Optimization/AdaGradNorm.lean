/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.LipschitzSmooth
import TauCeti.Analysis.Optimization.GradientDescent.Basic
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
`η * K ≤ b k₀`, every later step `s` satisfies `s * K ≤ 1`, and sufficient decrease makes the
potential `f (x k) + η / 2 * b k` nonincreasing from `k₀` on, because
`‖g k‖ ^ 2 / b (k + 1) ≥ b (k + 1) - b k`. Hence `b k ≤ b k₀ + 2 * (f (x k₀) - m) / η` for all
`k`. A bounded accumulator bounds the sum of the squared gradient norms, so these are summable
and the gradients tend to `0`, whatever `η` and `b 0` are: unlike gradient descent with a fixed
step, the method needs no tuning to converge.

## Main statements

* `TauCeti.adaGradNorm_monotone`, `TauCeti.adaGradNorm_sq_eq_add_sum`: the accumulator is
  nondecreasing, and its square is the initial square plus the squared norms seen so far.
* `TauCeti.adaGradNorm_div_mul_le_one`: once `η * K ≤ b k`, the next step size `s = η / b (k + 1)`
  satisfies `s * K ≤ 1`, the step-size condition of sufficient decrease for a `K`-smooth function.
* `TauCeti.adaGradNorm_norm_sub_le`: every step of AdaGrad-Norm has length at most `η`, whatever
  the initial accumulator.
* `TauCeti.adaGradNorm_apply_succ_add_le`: once `η * K ≤ b k`, the step from `x k` decreases the
  potential `f (x k) + η / 2 * b k`.
* `TauCeti.adaGradNorm_le_add`: if `η * K ≤ b k₀`, then
  `b (k₀ + n) ≤ b k₀ + 2 * (f (x k₀) - m) / η` for every `n`.
* `TauCeti.adaGradNorm_le_add_of_mul_le`: if `η * K ≤ b k₀`, then
  `b k ≤ b k₀ + 2 * (f (x k₀) - m) / η` for every `k`, before or after `k₀`.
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

variable {F : Type*} [Norm F] {g : ℕ → F} {b : ℕ → ℝ} {k : ℕ}

/-- One step of the accumulator `b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)` of AdaGrad-Norm does not
decrease it, whatever the sign of `b k`. -/
theorem adaGradNorm_le_succ (hb : b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)) : b k ≤ b (k + 1) :=
  hb ▸ Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

/-- The accumulator `b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)` of AdaGrad-Norm is nondecreasing, whatever
the sign of `b 0`. -/
theorem adaGradNorm_monotone (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)) : Monotone b :=
  monotone_nat_of_le_succ fun k ↦ adaGradNorm_le_succ (hb k)

/-- The accumulator `b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)` of AdaGrad-Norm is at least the norm of
the gradient it has just absorbed, whatever the sign of `b k`. -/
theorem adaGradNorm_norm_le_succ (hb : b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)) : ‖g k‖ ≤ b (k + 1) :=
  hb ▸ Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- **The step size of AdaGrad-Norm is small once the accumulator is large.** If
`b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)` and `η * c ≤ b k`, then the step size `η / b (k + 1)`
satisfies `η / b (k + 1) * c ≤ 1`. For a `K`-smooth function and `c = K`, this is the step-size
condition of sufficient decrease for gradient descent. -/
theorem adaGradNorm_div_mul_le_one {η c : ℝ} (hb : b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2))
    (hk : η * c ≤ b k) : η / b (k + 1) * c ≤ 1 := by
  rw [div_mul_eq_mul_div]
  exact div_le_one_of_le₀ (hk.trans (adaGradNorm_le_succ hb)) (hb ▸ Real.sqrt_nonneg _)

/-- The square of the accumulator of AdaGrad-Norm is the initial square plus the squared norms
seen so far: `b k ^ 2 = b 0 ^ 2 + ∑_{i < k} ‖g i‖ ^ 2`. Only the first `k` updates are used. -/
theorem adaGradNorm_sq_eq_add_sum (hb : ∀ i < k, b (i + 1) = √(b i ^ 2 + ‖g i‖ ^ 2)) :
    b k ^ 2 = b 0 ^ 2 + ∑ i ∈ range k, ‖g i‖ ^ 2 := by
  rw [eq_sum_range_sub (fun i ↦ b i ^ 2) k]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  rw [hb i (mem_range.1 hi), Real.sq_sqrt (by positivity), add_sub_cancel_left]

/-- The increment of the accumulator of AdaGrad-Norm is controlled by the new squared norm:
`b (k + 1) * (b (k + 1) - b k) ≤ ‖g k‖ ^ 2` when `0 ≤ b k`. -/
private theorem adaGradNorm_mul_sub_le (hb : b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2))
    (hk : 0 ≤ b k) : b (k + 1) * (b (k + 1) - b k) ≤ ‖g k‖ ^ 2 := by
  have hsq : b (k + 1) ^ 2 = b k ^ 2 + ‖g k‖ ^ 2 := by
    rw [hb, Real.sq_sqrt (by positivity)]
  have hmono : b k ≤ b (k + 1) := adaGradNorm_le_succ hb
  -- The defect `‖g k‖ ^ 2 - b (k + 1) * (b (k + 1) - b k)` is `b k * (b (k + 1) - b k)`.
  nlinarith [mul_nonneg hk (sub_nonneg.2 hmono)]

end Accumulator

section Step

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g x : ℕ → F} {b : ℕ → ℝ} {η : ℝ}
  {k : ℕ}

/-- **The steps of AdaGrad-Norm have length at most `η`.** If
`b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2)`, `x (k + 1) = x k - (η / b (k + 1)) • g k` and `0 ≤ η`, then
`‖x (k + 1) - x k‖ ≤ η`, whatever `b k` is: the accumulator `b (k + 1)` is at least `‖g k‖`. -/
theorem adaGradNorm_norm_sub_le (hη : 0 ≤ η) (hb : b (k + 1) = √(b k ^ 2 + ‖g k‖ ^ 2))
    (hx : x (k + 1) = x k - (η / b (k + 1)) • g k) : ‖x (k + 1) - x k‖ ≤ η := by
  have hg := adaGradNorm_norm_le_succ hb
  have h0 : 0 ≤ b (k + 1) := (norm_nonneg _).trans hg
  rw [hx, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hη h0),
    div_mul_eq_mul_div, mul_div_assoc]
  exact mul_le_of_le_one_right hη (div_le_one_of_le₀ hg h0)

end Step

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {K : ℝ≥0} {f : E → ℝ} {η m : ℝ} {x : ℕ → E} {b : ℕ → ℝ}

/-- **The potential of AdaGrad-Norm decreases once the accumulator is large.** Let `f` be
`K`-smooth, `0 ≤ η`, and let `x (k + 1)` and `b (k + 1)` be obtained from `x k` and `b k` by one
step of AdaGrad-Norm. If `η * K ≤ b k`, then
`f (x (k + 1)) + η / 2 * b (k + 1) ≤ f (x k) + η / 2 * b k`. -/
theorem adaGradNorm_apply_succ_add_le (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η) {k : ℕ}
    (hb : b (k + 1) = √(b k ^ 2 + ‖∇ f (x k)‖ ^ 2))
    (hx : x (k + 1) = x k - (η / b (k + 1)) • ∇ f (x k)) (hk : η * K ≤ b k) :
    f (x (k + 1)) + η / 2 * b (k + 1) ≤ f (x k) + η / 2 * b k := by
  have hbk : 0 ≤ b k := (mul_nonneg hη K.coe_nonneg).trans hk
  have hmono : b k ≤ b (k + 1) := adaGradNorm_le_succ (g := fun i ↦ ∇ f (x i)) hb
  set s := η / b (k + 1) with hs_def
  have hs : 0 ≤ s := div_nonneg hη (hbk.trans hmono)
  -- The step `s` satisfies `s * K ≤ 1`, so sufficient decrease removes `s / 2 * ‖∇ f (x k)‖ ^ 2`.
  have hsK : s * K ≤ 1 := adaGradNorm_div_mul_le_one (g := fun i ↦ ∇ f (x i)) hb hk
  have hdec := hf.apply_gradientStep_le hs hsK (x k)
  rw [gradientStep_def, ← hx] at hdec
  -- The removed amount is at least `η / 2 * (b (k + 1) - b k)`.
  have hgain : η * (b (k + 1) - b k) ≤ s * ‖∇ f (x k)‖ ^ 2 := by
    rcases (hbk.trans hmono).eq_or_lt with h0 | hpos
    · -- The accumulator is still `0`, so it does not grow.
      rw [← h0, le_antisymm (h0 ▸ hmono) hbk, sub_zero, mul_zero]
      exact mul_nonneg hs (sq_nonneg _)
    · calc η * (b (k + 1) - b k) = s * (b (k + 1) * (b (k + 1) - b k)) := by
            rw [hs_def]
            field_simp
        _ ≤ s * ‖∇ f (x k)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (adaGradNorm_mul_sub_le (g := fun i ↦ ∇ f (x i)) hb hbk) hs
  linarith

/-- Telescoped decrease of the potential of AdaGrad-Norm: if `η * K ≤ b k₀` and the `n` steps
after `k₀` follow AdaGrad-Norm, then
`f (x (k₀ + n)) + η / 2 * b (k₀ + n) ≤ f (x k₀) + η / 2 * b k₀`. -/
theorem adaGradNorm_apply_add_le (hf : LipschitzSmoothWith ℝ K f) (hη : 0 ≤ η) {k₀ n : ℕ}
    (hb : ∀ i < n, b (k₀ + i + 1) = √(b (k₀ + i) ^ 2 + ‖∇ f (x (k₀ + i))‖ ^ 2))
    (hx : ∀ i < n, x (k₀ + i + 1) = x (k₀ + i) - (η / b (k₀ + i + 1)) • ∇ f (x (k₀ + i)))
    (hk₀ : η * K ≤ b k₀) : f (x (k₀ + n)) + η / 2 * b (k₀ + n) ≤ f (x k₀) + η / 2 * b k₀ := by
  -- Along the way, the accumulator stays above `η * K`.
  suffices h : η * K ≤ b (k₀ + n) ∧
      f (x (k₀ + n)) + η / 2 * b (k₀ + n) ≤ f (x k₀) + η / 2 * b k₀ from h.2
  induction n with
  | zero => exact ⟨hk₀, le_rfl⟩
  | succ n ih =>
    obtain ⟨hk, hpot⟩ := ih (fun i hi ↦ hb i (by omega)) (fun i hi ↦ hx i (by omega))
    have hbn := hb n n.lt_succ_self
    rw [← add_assoc]
    exact ⟨hk.trans (adaGradNorm_le_succ (g := fun i ↦ ∇ f (x i)) hbn),
      (adaGradNorm_apply_succ_add_le hf hη hbn (hx n n.lt_succ_self) hk).trans hpot⟩

/-- **The accumulator of AdaGrad-Norm is bounded.** Let `f` be `K`-smooth and bounded below by `m`,
let `0 < η`, and let the `n` steps after `k₀` follow AdaGrad-Norm. If `η * K ≤ b k₀`, then
`b (k₀ + n) ≤ b k₀ + 2 * (f (x k₀) - m) / η`. No first index is needed: any `k₀` with
`η * K ≤ b k₀` gives a bound. If the accumulator recurrence also holds before `k₀`, then
`adaGradNorm_monotone` extends the bound to `b k` for `k ≤ k₀`. -/
theorem adaGradNorm_le_add (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (hη : 0 < η)
    {k₀ n : ℕ} (hb : ∀ i < n, b (k₀ + i + 1) = √(b (k₀ + i) ^ 2 + ‖∇ f (x (k₀ + i))‖ ^ 2))
    (hx : ∀ i < n, x (k₀ + i + 1) = x (k₀ + i) - (η / b (k₀ + i + 1)) • ∇ f (x (k₀ + i)))
    (hk₀ : η * K ≤ b k₀) : b (k₀ + n) ≤ b k₀ + 2 * (f (x k₀) - m) / η := by
  have hpot := adaGradNorm_apply_add_le hf hη.le hb hx hk₀
  rw [← sub_le_iff_le_add', le_div_iff₀ hη]
  linarith [hm (x (k₀ + n))]

/-- **The explicit bound on the accumulator of AdaGrad-Norm.** Let `f` be `K`-smooth and bounded
below by `m`, let `0 < η`, and let the whole sequence follow AdaGrad-Norm. If `η * K ≤ b k₀`, then
`b k ≤ b k₀ + 2 * (f (x k₀) - m) / η` for every `k`: for `k ≥ k₀` by `adaGradNorm_le_add`, and
for `k ≤ k₀` because the accumulator is nondecreasing and `m ≤ f (x k₀)`. Taking for `k₀` the
first index with `η * K ≤ b k₀`, when there is one, gives the bound of Ward, Wu and Bottou. -/
theorem adaGradNorm_le_add_of_mul_le (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y)
    (hη : 0 < η) (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖∇ f (x k)‖ ^ 2))
    (hx : ∀ k, x (k + 1) = x k - (η / b (k + 1)) • ∇ f (x k)) {k₀ : ℕ} (hk₀ : η * K ≤ b k₀)
    (k : ℕ) : b k ≤ b k₀ + 2 * (f (x k₀) - m) / η := by
  rcases le_total k k₀ with hk | hk
  · have : 0 ≤ 2 * (f (x k₀) - m) / η := div_nonneg (by linarith [hm (x k₀)]) hη.le
    linarith [adaGradNorm_monotone hb hk]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact adaGradNorm_le_add hf hm hη (fun i _ ↦ hb (k₀ + i)) (fun i _ ↦ hx (k₀ + i)) hk₀

/-- For a `K`-smooth function bounded below and `0 < η`, the accumulator of AdaGrad-Norm is
bounded above, for every initial accumulator `b 0`. -/
theorem adaGradNorm_bddAbove (hf : LipschitzSmoothWith ℝ K f) (hm : ∀ y, m ≤ f y) (hη : 0 < η)
    (hb : ∀ k, b (k + 1) = √(b k ^ 2 + ‖∇ f (x k)‖ ^ 2))
    (hx : ∀ k, x (k + 1) = x k - (η / b (k + 1)) • ∇ f (x k)) : BddAbove (Set.range b) := by
  by_cases h : ∃ k₀, η * K ≤ b k₀
  · obtain ⟨k₀, hk₀⟩ := h
    exact ⟨_, Set.forall_mem_range.2 (adaGradNorm_le_add_of_mul_le hf hm hη hb hx hk₀)⟩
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
  have hsq := adaGradNorm_sq_eq_add_sum (k := k + 1) fun i _ ↦ hb i
  rw [sum_range_succ] at hsq
  have hle : b (k + 1) ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (by rw [hb k]; exact Real.sqrt_nonneg _) (hB ⟨k + 1, rfl⟩) 2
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
