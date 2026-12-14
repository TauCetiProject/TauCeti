/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
import TauCeti.Analysis.Normed.Module.Basic

/-!
# Norm bounds for successive finite kernel sums

For a chain of finite kernel sums, a pointwise norm bound pays one factor for the size of
each input index set. Combining several such chains adds only a factor given by the sum of
the coefficient norms. The cardinality factors allow for all terms pointing in the same
direction.
-/

public section

open Finset

namespace TauCeti

variable {X V : ℕ → Type*} [∀ j, SeminormedAddCommGroup (V j)]

/-- A pointwise bound on the initial summation set propagates through successive kernel sums.
The product counts inputs at each step, including at the first step but not at the terminal
point. For an empty chain, only the bound at the queried point is required. -/
theorem norm_le_mul_prod_of_kernel_steps (classes : ∀ j, Finset (X j)) (u : ∀ j, X j → V j)
    (K : ∀ j, X (j + 1) → X j → V j → V (j + 1))
    {B : ℝ} {M : ℕ → ℝ} {n : ℕ}
    (hinit : 0 < n → ∀ p ∈ classes 0, ‖u 0 p‖ ≤ B) (hM : ∀ j < n, 0 ≤ M j)
    (hstep : ∀ j < n, ∀ q, u (j + 1) q = ∑ p ∈ classes j, K j q p (u j p))
    (hK : ∀ j < n, ∀ q p, p ∈ classes j → ‖K j q p (u j p)‖ ≤ M j * ‖u j p‖) (q : X n)
    (hzero : n = 0 → ‖u n q‖ ≤ B) :
    ‖u n q‖ ≤ B * ∏ j ∈ range n, ((classes j).card : ℝ) * M j := by
  induction n with
  | zero => simpa using hzero rfl
  | succ n ih =>
    have hn : n < n + 1 := Nat.lt_succ_self n
    have hfirst := hinit (Nat.succ_pos n)
    have hu (p : X n) (hp : p ∈ classes n) :=
      ih (fun _ ↦ hfirst) (fun j hj ↦ hM j (hj.trans hn))
        (fun j hj ↦ hstep j (hj.trans hn)) (fun j hj ↦ hK j (hj.trans hn)) p
        (fun h ↦ by subst n; exact hfirst p hp)
    rw [hstep n hn, prod_range_succ]
    calc
      _ ≤ ∑ _p ∈ classes n, M n * (B * ∏ j ∈ range n, ((classes j).card : ℝ) * M j) :=
        norm_sum_le_of_le _ fun p hp ↦
          (hK n hn q p hp).trans (mul_le_mul_of_nonneg_left (hu p hp) (hM n hn))
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- A finite linear combination of kernel chains is bounded by the coefficient `ℓ¹` norm times
the common bound for a single chain. The kernels and initial data may vary with the summand.
For a nonempty chain, the initial bound is required only on `classes 0`; for an empty chain,
it is required only at `q`. -/
theorem norm_sum_smul_le_mul_prod_of_kernel_steps {𝕜 η : Type*} [SeminormedAddGroup 𝕜]
    {n : ℕ} [SMulZeroClass 𝕜 (V n)] [IsBoundedSMul 𝕜 (V n)]
    (classes : ∀ j, Finset (X j)) (s : Finset η) (c : η → 𝕜)
    (u : η → ∀ j, X j → V j) (K : η → ∀ j, X (j + 1) → X j → V j → V (j + 1))
    {B : ℝ} {M : ℕ → ℝ} (hM : ∀ j < n, 0 ≤ M j)
    (hinit : 0 < n → ∀ t ∈ s, ∀ p ∈ classes 0, ‖u t 0 p‖ ≤ B)
    (hstep : ∀ t ∈ s, ∀ j < n, ∀ q, u t (j + 1) q = ∑ p ∈ classes j, K t j q p (u t j p))
    (hK : ∀ t ∈ s, ∀ j < n, ∀ q p, p ∈ classes j → ‖K t j q p (u t j p)‖ ≤ M j * ‖u t j p‖)
    (q : X n) (hzero : n = 0 → ∀ t ∈ s, ‖u t n q‖ ≤ B) :
    ‖∑ t ∈ s, c t • u t n q‖ ≤
      (∑ t ∈ s, ‖c t‖) * (B * ∏ j ∈ range n, ((classes j).card : ℝ) * M j) :=
  norm_sum_smul_le_sum_norm_mul fun t ht ↦
    norm_le_mul_prod_of_kernel_steps classes (u t) (K t) (fun hn ↦ hinit hn t ht)
      hM (hstep t ht) (hK t ht) q (fun hn ↦ hzero hn t ht)

end TauCeti
