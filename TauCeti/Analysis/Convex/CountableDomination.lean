/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.ENNReal
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Domination of a sequence in a convex set of functions closed under lower limits

Let `𝓔` be a convex set of functions with values in `[0, ∞]` which is closed under the pointwise
lower limit of sequences. A sequence `X` in `𝓔` need not be bounded by an element of `𝓔`, but its
growth is controlled by one: there is `W ∈ 𝓔` with `X n ≤ 2 ^ (n + 1) * W` for all `n`. In
particular, at every point where `W` is finite, `c n * X n` tends to `0` for all weights `c n` which
decrease faster than `2 ^ (-n)`.

## Main results

* `Convex.exists_forall_le_two_pow_mul_of_liminf_mem`: the domination of a sequence.
-/

public section

open Filter
open scoped ENNReal

namespace Convex

variable {α : Type*} {𝓔 : Set (α → ℝ≥0∞)}

/-- Finitely many terms of a sequence in a convex set of functions with values in `[0, ∞]` are
dominated by an element of the set, with the constants `2 ^ (k + 1)`. -/
private theorem exists_forall_le_two_pow_mul (h𝓔 : Convex ℝ≥0∞ 𝓔) (n : ℕ)
    {X : ℕ → α → ℝ≥0∞} (hX : ∀ n, X n ∈ 𝓔) :
    ∃ V ∈ 𝓔, ∀ k ≤ n, ∀ a, X k a ≤ 2 ^ (k + 1) * V a := by
  induction n generalizing X with
  | zero =>
    refine ⟨X 0, hX 0, fun k hk a ↦ ?_⟩
    obtain rfl := Nat.le_zero.1 hk
    exact le_mul_of_one_le_left zero_le (by norm_num)
  | succ n ih =>
    obtain ⟨V, hV, hXV⟩ := ih fun k ↦ hX (k + 1)
    refine ⟨(2⁻¹ : ℝ≥0∞) • X 0 + (2⁻¹ : ℝ≥0∞) • V, h𝓔 (hX 0) hV zero_le zero_le
      ENNReal.inv_two_add_inv_two, fun k hk a ↦ ?_⟩
    have h2 (b : ℝ≥0∞) : 2 * (2⁻¹ * b) = b :=
      ENNReal.mul_inv_cancel_left two_ne_zero ENNReal.ofNat_ne_top
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    cases k with
    | zero => simp [mul_add, h2]
    | succ k =>
      calc X (k + 1) a ≤ 2 ^ (k + 1) * V a := hXV k (by omega) a
        _ = 2 ^ (k + 1 + 1) * (2⁻¹ * V a) := by rw [pow_succ _ (k + 1), mul_assoc, h2]
        _ ≤ _ := by gcongr; exact le_add_self

/-- For a sequence `X` in a convex set `𝓔` of functions with values in `[0, ∞]` which is closed
under the lower limit of sequences, there is `W ∈ 𝓔` with `X n ≤ 2 ^ (n + 1) * W` for all `n`. -/
theorem exists_forall_le_two_pow_mul_of_liminf_mem (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → α → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun a ↦ liminf (X · a) atTop) ∈ 𝓔)
    {X : ℕ → α → ℝ≥0∞} (hX : ∀ n, X n ∈ 𝓔) :
    ∃ W ∈ 𝓔, ∀ n a, X n a ≤ 2 ^ (n + 1) * W a := by
  choose V hV hXV using fun n ↦ h𝓔.exists_forall_le_two_pow_mul n hX
  refine ⟨_, h_liminf V hV, fun n a ↦ ?_⟩
  rw [← ENNReal.liminf_const_mul_of_ne_top (by finiteness)]
  exact le_liminf_of_le (by isBoundedDefault)
    ((eventually_ge_atTop n).mono fun m hm ↦ hXV m n hm a)

end Convex
