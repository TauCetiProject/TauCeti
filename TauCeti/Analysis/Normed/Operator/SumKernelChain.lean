/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import TauCeti.Algebra.Module.LinearMap.SumKernelChain
import Mathlib.Tactic.Ring

/-!
# Norm bounds for finite chains of kernels

A pointwise norm bound for each kernel gives a product bound for the chain. Each step
charges the cardinality of its input index type. For exponential bounds, these costs add
in the exponent.
-/

public section

open Finset Real

namespace TauCeti

variable {𝕜 : Type*} {I V : ℕ → Type*} [∀ j, Fintype (I j)]

/-- If the inputs have norm at most `M` and the kernel maps at step `j` multiply norms
by at most `q j`, each output is bounded by `M` times the product of those factors and
the corresponding input cardinalities. Zero factors are allowed. -/
theorem norm_sumKernelChain_le_mul_prod [Semiring 𝕜] [∀ j, SeminormedAddCommGroup (V j)]
    [∀ j, Module 𝕜 (V j)] (K : ∀ j, I j → I (j + 1) → V j →ₗ[𝕜] V (j + 1))
    {v : I 0 → V 0} {n : ℕ} {M : ℝ} {q : ℕ → ℝ}
    (hv : ∀ a, ‖v a‖ ≤ M) (hq : ∀ j < n, 0 ≤ q j)
    (hK : ∀ j < n, ∀ a b u, ‖K j a b u‖ ≤ q j * ‖u‖) (b : I n) :
    ‖sumKernelChain K v n b‖ ≤ M * ∏ j ∈ range n, ((Fintype.card (I j) : ℝ) * q j) := by
  induction n with
  | zero => simpa using hv b
  | succ n ih =>
    rw [sumKernelChain_succ_apply, prod_range_succ]
    have hn := Nat.lt_succ_self n
    have hprev := ih (fun j hj ↦ hq j (hj.trans hn)) (fun j hj ↦ hK j (hj.trans hn))
    calc
      _ ≤ ∑ _a : I n, q n * (M * ∏ j ∈ range n, ((Fintype.card (I j) : ℝ) * q j)) :=
        norm_sum_le_of_le _ fun a _ ↦
          (hK n hn a b _).trans (mul_le_mul_of_nonneg_left (hprev a) (hq n hn))
      _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul]
        ring

/-- In the exponential form of the chain bound, add the logarithmic cardinality cost `c j`
and the logarithmic kernel cost `r j` for each step `j < n`. -/
theorem norm_sumKernelChain_le_exp [Semiring 𝕜] [∀ j, SeminormedAddCommGroup (V j)]
    [∀ j, Module 𝕜 (V j)] (K : ∀ j, I j → I (j + 1) → V j →ₗ[𝕜] V (j + 1))
    {v : I 0 → V 0} {n : ℕ} {B : ℝ} {c r : ℕ → ℝ}
    (hv : ∀ a, ‖v a‖ ≤ exp B)
    (hc : ∀ j < n, (Fintype.card (I j) : ℝ) ≤ exp (c j))
    (hK : ∀ j < n, ∀ a b u, ‖K j a b u‖ ≤ exp (r j) * ‖u‖) (b : I n) :
    ‖sumKernelChain K v n b‖ ≤ exp (B + ∑ j ∈ Finset.range n, (c j + r j)) := by
  calc
    _ ≤ exp B * ∏ j ∈ range n, ((Fintype.card (I j) : ℝ) * exp (r j)) :=
      norm_sumKernelChain_le_mul_prod K hv (fun j _ ↦ exp_nonneg (r j)) hK b
    _ ≤ exp B * ∏ j ∈ range n, exp (c j + r j) := by
      refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun j _ ↦ by positivity) ?_) (exp_nonneg B)
      intro j hj
      rw [exp_add]
      exact mul_le_mul_of_nonneg_right (hc j (mem_range.mp hj)) (exp_nonneg (r j))
    _ = _ := by rw [exp_add, exp_sum]

end TauCeti
