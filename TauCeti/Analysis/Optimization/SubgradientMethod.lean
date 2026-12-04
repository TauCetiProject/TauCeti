/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.InnerProductSpace.CompleteSquare

/-!
# The subgradient method

Let `f : E → ℝ` be a function on a real inner product space. The subgradient method with steps
`η i` moves from the iterate `x i` against a vector `g i`:

`x (i + 1) = x i - η i • g i`.

The vector `g i` is meant to be a subgradient of `f` at `x i`. The results below use only the
subgradient inequality `f (x i) + ⟪g i, u - x i⟫ ≤ f u` at a single comparator `u`, typically a
minimizer of `f`. By `TauCeti.mem_subdifferential_coe_iff`, this inequality holds for every `u`
exactly when `g i` lies in the subdifferential
`TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) (x i)`.

The bounds control the best objective value among the iterates `x 0, …, x k`: if `η i > 0` and
`‖g i‖ ≤ G` for `i ≤ k`, then some `i ≤ k` has

`f (x i) - f u ≤ (‖x 0 - u‖ ^ 2 + G ^ 2 * ∑_{j ≤ k} η j ^ 2) / (2 * ∑_{j ≤ k} η j)`,

and with the constant step `R / (G * √(k + 1))`, where `‖x 0 - u‖ ≤ R`, some `i ≤ k` has
`f (x i) - f u ≤ R * G / √(k + 1)`.

## Main results

* `TauCeti.norm_sub_smul_sub_sq_le`: one step with `η ≥ 0` from `x` against a vector `g` satisfying
  the subgradient inequality at `u` gives
  `‖x - η • g - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 - 2 * η * (f x - f u) + η ^ 2 * ‖g‖ ^ 2`.
* `TauCeti.subgradientMethod_sum_mul_sub_le`: for non-negative steps, the weighted objective gaps
  satisfy
  `2 * ∑_{i < n} η i * (f (x i) - f u) + ‖x n - u‖ ^ 2 ≤
    ‖x 0 - u‖ ^ 2 + ∑_{i < n} η i ^ 2 * ‖g i‖ ^ 2`.
* `TauCeti.subgradientMethod_rate`: the bound on the best of the iterates `x 0, …, x k` for any
  positive steps.
* `TauCeti.subgradientMethod_rate_mul_div_sqrt`: the bound `R * G / √(k + 1)` for the constant
  step `R / (G * √(k + 1))`.

## References

* Yu. Nesterov, *Lectures on convex optimization*, 2nd ed., Springer, 2018, Section 3.2.3.
-/

public section

open Finset
open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → ℝ} {u : E}

/-- **One step of the subgradient method.** If `η ≥ 0` and `g` satisfies the subgradient
inequality `f x + ⟪g, u - x⟫ ≤ f u` at the comparator `u`, then the step from `x` to
`x - η • g` satisfies
`‖x - η • g - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 - 2 * η * (f x - f u) + η ^ 2 * ‖g‖ ^ 2`. -/
theorem norm_sub_smul_sub_sq_le {x g : E} {η : ℝ} (hη : 0 ≤ η) (hf : f x + ⟪g, u - x⟫ ≤ f u) :
    ‖x - η • g - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 - 2 * η * (f x - f u) + η ^ 2 * ‖g‖ ^ 2 := by
  have hstep := norm_add_smul_sub_sq x g u (-η)
  rw [neg_smul, ← sub_eq_add_neg] at hstep
  -- The subgradient inequality at `u` bounds the gap at `x` by `⟪g, x - u⟫`.
  have hgap : f x - f u ≤ ⟪g, x - u⟫ := by
    rw [← neg_sub x u, inner_neg_right] at hf
    linarith
  rw [hstep]
  linear_combination 2 * mul_le_mul_of_nonneg_left hgap hη

variable {η : ℕ → ℝ} {g x : ℕ → E}

/-- **The weighted descent inequality of the subgradient method.** Let
`x (i + 1) = x i - η i • g i` with `η i ≥ 0` for `i < n`, and let each `g i` with `i < n` satisfy
the subgradient inequality `f (x i) + ⟪g i, u - x i⟫ ≤ f u` at the comparator `u`. Then
`2 * ∑_{i < n} η i * (f (x i) - f u) + ‖x n - u‖ ^ 2 ≤
  ‖x 0 - u‖ ^ 2 + ∑_{i < n} η i ^ 2 * ‖g i‖ ^ 2`. -/
theorem subgradientMethod_sum_mul_sub_le {n : ℕ} (hx : ∀ i < n, x (i + 1) = x i - η i • g i)
    (hη : ∀ i < n, 0 ≤ η i) (hf : ∀ i < n, f (x i) + ⟪g i, u - x i⟫ ≤ f u) :
    2 * ∑ i ∈ range n, η i * (f (x i) - f u) + ‖x n - u‖ ^ 2 ≤
      ‖x 0 - u‖ ^ 2 + ∑ i ∈ range n, η i ^ 2 * ‖g i‖ ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih := ih (fun i hi ↦ hx i (hi.trans n.lt_succ_self))
      (fun i hi ↦ hη i (hi.trans n.lt_succ_self)) (fun i hi ↦ hf i (hi.trans n.lt_succ_self))
    have hstep := norm_sub_smul_sub_sq_le (hη n n.lt_succ_self) (hf n n.lt_succ_self)
    rw [← hx n n.lt_succ_self] at hstep
    rw [sum_range_succ, sum_range_succ]
    linear_combination ih + hstep

/-- **The rate of the subgradient method.** Let `x (i + 1) = x i - η i • g i` for `i < k`, let
`η i > 0` for `i ≤ k`, and let each `g i` with `i ≤ k` satisfy `‖g i‖ ≤ G` and the subgradient
inequality `f (x i) + ⟪g i, u - x i⟫ ≤ f u` at the comparator `u`. Then some iterate `x i` with
`i ≤ k` satisfies
`f (x i) - f u ≤ (‖x 0 - u‖ ^ 2 + G ^ 2 * ∑_{j ≤ k} η j ^ 2) / (2 * ∑_{j ≤ k} η j)`. -/
theorem subgradientMethod_rate {G : ℝ} {k : ℕ} (hx : ∀ i < k, x (i + 1) = x i - η i • g i)
    (hη : ∀ i ≤ k, 0 < η i) (hf : ∀ i ≤ k, f (x i) + ⟪g i, u - x i⟫ ≤ f u)
    (hG : ∀ i ≤ k, ‖g i‖ ≤ G) :
    ∃ i ≤ k, f (x i) - f u ≤
      (‖x 0 - u‖ ^ 2 + G ^ 2 * ∑ j ∈ range (k + 1), η j ^ 2) /
        (2 * ∑ j ∈ range (k + 1), η j) := by
  -- The descent inequality over the first `k` steps and one more step from `x k` bound the
  -- weighted gaps of `x 0, …, x k`.
  have hsum : 2 * ∑ i ∈ range (k + 1), η i * (f (x i) - f u) ≤
      ‖x 0 - u‖ ^ 2 + ∑ i ∈ range (k + 1), η i ^ 2 * ‖g i‖ ^ 2 := by
    have h := subgradientMethod_sum_mul_sub_le hx (fun i hi ↦ (hη i hi.le).le)
      fun i hi ↦ hf i hi.le
    have hk := norm_sub_smul_sub_sq_le (hη k le_rfl).le (hf k le_rfl)
    rw [sum_range_succ, sum_range_succ]
    linear_combination h + hk + sq_nonneg ‖x k - η k • g k - u‖
  have hG2 : ∑ i ∈ range (k + 1), η i ^ 2 * ‖g i‖ ^ 2 ≤
      G ^ 2 * ∑ j ∈ range (k + 1), η j ^ 2 := by
    rw [mul_comm (G ^ 2), sum_mul]
    gcongr with i hi
    exact hG i (Nat.lt_succ_iff.1 (mem_range.1 hi))
  set S := ∑ j ∈ range (k + 1), η j with hS
  set B := (‖x 0 - u‖ ^ 2 + G ^ 2 * ∑ j ∈ range (k + 1), η j ^ 2) / (2 * S) with hB
  have hSpos : 0 < S := by
    rw [hS]
    exact sum_pos (fun i hi ↦ hη i (Nat.lt_succ_iff.1 (mem_range.1 hi))) nonempty_range_add_one
  -- The weighted average of the gaps is at most `B`, so one of the gaps is at most `B`.
  have hle : ∑ i ∈ range (k + 1), η i * (f (x i) - f u) ≤ ∑ i ∈ range (k + 1), η i * B := by
    have hSB : S * B = (‖x 0 - u‖ ^ 2 + G ^ 2 * ∑ j ∈ range (k + 1), η j ^ 2) / 2 := by
      rw [hB]
      field_simp
    rw [← sum_mul, ← hS, hSB]
    linarith
  obtain ⟨i, hi, hiB⟩ := exists_le_of_sum_le nonempty_range_add_one hle
  have hik := Nat.lt_succ_iff.1 (mem_range.1 hi)
  exact ⟨i, hik, le_of_mul_le_mul_left hiB (hη i hik)⟩

/-- **The rate of the subgradient method with a constant step.** Let `‖x 0 - u‖ ≤ R` and let
`x (i + 1) = x i - (R / (G * √(k + 1))) • g i` for `i < k`, where each `g i` with `i ≤ k`
satisfies `‖g i‖ ≤ G` and the subgradient inequality `f (x i) + ⟪g i, u - x i⟫ ≤ f u` at the
comparator `u`. Then some iterate `x i` with `i ≤ k` satisfies
`f (x i) - f u ≤ R * G / √(k + 1)`. -/
theorem subgradientMethod_rate_mul_div_sqrt {R G : ℝ} {k : ℕ}
    (hx : ∀ i < k, x (i + 1) = x i - (R / (G * √(k + 1))) • g i)
    (hf : ∀ i ≤ k, f (x i) + ⟪g i, u - x i⟫ ≤ f u) (hG : ∀ i ≤ k, ‖g i‖ ≤ G)
    (hR : ‖x 0 - u‖ ≤ R) :
    ∃ i ≤ k, f (x i) - f u ≤ R * G / √(k + 1) := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR
  have hG0 : 0 ≤ G := (norm_nonneg _).trans (hG 0 k.zero_le)
  -- The subgradient inequality and the Cauchy–Schwarz inequality bound the gap at the start by
  -- `R * G`, which settles the cases `R = 0` and `G = 0`, where the step vanishes.
  have hstart : f (x 0) - f u ≤ R * G := by
    have h := hf 0 k.zero_le
    have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm (g 0) (u - x 0))
    have hGR : ‖g 0‖ * ‖u - x 0‖ ≤ G * R := by
      rw [norm_sub_rev]
      exact mul_le_mul (hG 0 k.zero_le) hR (norm_nonneg _) hG0
    linarith
  rcases hR0.eq_or_lt with rfl | hRpos
  · exact ⟨0, k.zero_le, by simpa using hstart⟩
  rcases hG0.eq_or_lt with rfl | hGpos
  · exact ⟨0, k.zero_le, by simpa using hstart⟩
  obtain ⟨i, hi, h⟩ := subgradientMethod_rate hx (fun _ _ ↦ by positivity) hf hG
  refine ⟨i, hi, h.trans ?_⟩
  have hk2 : √((k : ℝ) + 1) ^ 2 = k + 1 := Real.sq_sqrt (by positivity)
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  calc (‖x 0 - u‖ ^ 2 + G ^ 2 * ((k + 1) * (R / (G * √((k : ℝ) + 1))) ^ 2)) /
        (2 * ((k + 1) * (R / (G * √((k : ℝ) + 1)))))
      ≤ (R ^ 2 + G ^ 2 * ((k + 1) * (R / (G * √((k : ℝ) + 1))) ^ 2)) /
        (2 * ((k + 1) * (R / (G * √((k : ℝ) + 1))))) := by
        gcongr
    _ = R * G / √((k : ℝ) + 1) := by
        field_simp
        linear_combination hk2

end TauCeti
