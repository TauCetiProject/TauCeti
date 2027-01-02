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
# Domination of sequences in a convex set of functions

Let `𝓔` be a convex set of functions with values in `[0, ∞]`. Finitely many functions
`X 0, …, X n` in `𝓔` are controlled by one element `V` of `𝓔`: `X k ≤ 2 ^ (k + 1) * V` for all
`k ≤ n`. The constants do not depend on `n`. If `𝓔` is also closed under the pointwise lower limit
of sequences, then for a whole sequence `X` in `𝓔` there is `W ∈ 𝓔` with `X n ≤ 2 ^ (n + 1) * W` for
all `n`. In particular, at every point where `W` is finite, `c n * X n` tends to `0` for all weights
`c n` such that `2 ^ n * c n` tends to `0`. If every element of `𝓔` is finite almost everywhere for
a measure, this holds almost everywhere.

## Main results

* `Convex.exists_forall_le_two_pow_mul`: the domination of finitely many functions, in any convex
  set.
* `Convex.exists_forall_le_two_pow_mul_of_liminf_mem`: the domination of a sequence, in a convex set
  closed under lower limits.
* `Convex.exists_forall_eq_top_of_liminf_mem`: for a sequence in such a set, an element of the set
  is infinite wherever a term of the sequence is.
* `Convex.exists_forall_tendsto_mul_zero_of_liminf_mem`: the convergence of `c n * X n` to `0`
  wherever a particular element `W` of the set, which dominates the sequence `X`, is finite.
-/

public section

open Filter
open scoped ENNReal Topology

namespace Convex

variable {α : Type*} {𝓔 : Set (α → ℝ≥0∞)}

/-- Finitely many functions `X 0, …, X n` in a convex set `𝓔` of functions with values in `[0, ∞]`
are dominated by one element `V` of `𝓔`, with constants which do not depend on `n`:
`X k ≤ 2 ^ (k + 1) * V` for all `k ≤ n`. -/
theorem exists_forall_le_two_pow_mul (h𝓔 : Convex ℝ≥0∞ 𝓔) (n : ℕ)
    {X : ℕ → α → ℝ≥0∞} (hX : ∀ k ≤ n, X k ∈ 𝓔) :
    ∃ V ∈ 𝓔, ∀ k ≤ n, ∀ a, X k a ≤ 2 ^ (k + 1) * V a := by
  induction n generalizing X with
  | zero =>
    refine ⟨X 0, hX 0 le_rfl, fun k hk a ↦ ?_⟩
    obtain rfl := Nat.le_zero.1 hk
    exact le_mul_of_one_le_left zero_le (by norm_num)
  | succ n ih =>
    obtain ⟨V, hV, hXV⟩ := ih fun k hk ↦ hX (k + 1) (by omega)
    refine ⟨(2⁻¹ : ℝ≥0∞) • X 0 + (2⁻¹ : ℝ≥0∞) • V, h𝓔 (hX 0 (Nat.zero_le _)) hV zero_le zero_le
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
  choose V hV hXV using fun n ↦ h𝓔.exists_forall_le_two_pow_mul n fun k _ ↦ hX k
  refine ⟨_, h_liminf V hV, fun n a ↦ ?_⟩
  rw [← ENNReal.liminf_const_mul_of_ne_top (by finiteness)]
  exact le_liminf_of_le (by isBoundedDefault)
    ((eventually_ge_atTop n).mono fun m hm ↦ hXV m n hm a)

/-- For a sequence `X` in a convex set of functions which is closed under the lower limit of
sequences, an element of the set is infinite wherever a term of `X` is. -/
theorem exists_forall_eq_top_of_liminf_mem (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → α → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun ω ↦ liminf (X · ω) atTop) ∈ 𝓔)
    {X : ℕ → α → ℝ≥0∞} (hX : ∀ n, X n ∈ 𝓔) :
    ∃ Z ∈ 𝓔, ∀ n ω, X n ω = ∞ → Z ω = ∞ := by
  obtain ⟨W, hW, hXW⟩ := h𝓔.exists_forall_le_two_pow_mul_of_liminf_mem h_liminf hX
  exact ⟨W, hW, fun n ω hω ↦ by simpa [hω, ENNReal.mul_eq_top] using hXW n ω⟩

/-- Let `X` be a sequence in a convex set `𝓔` of functions with values in `[0, ∞]` which is closed
under the lower limit of sequences, and `c` a sequence of weights such that `2 ^ n * c n` tends to
`0`. There is `W ∈ 𝓔` such that `c n * X n` tends to `0` at every point where `W` is finite. In
particular, if every element of `𝓔` is finite almost everywhere for some measure, then `c n * X n`
tends to `0` almost everywhere. -/
theorem exists_forall_tendsto_mul_zero_of_liminf_mem (h𝓔 : Convex ℝ≥0∞ 𝓔)
    (h_liminf : ∀ X : ℕ → α → ℝ≥0∞, (∀ n, X n ∈ 𝓔) → (fun a ↦ liminf (X · a) atTop) ∈ 𝓔)
    {X : ℕ → α → ℝ≥0∞} (hX : ∀ n, X n ∈ 𝓔) {c : ℕ → ℝ≥0∞}
    (hc : Tendsto (fun n ↦ 2 ^ n * c n) atTop (𝓝 0)) :
    ∃ W ∈ 𝓔, ∀ a, W a ≠ ∞ → Tendsto (fun n ↦ c n * X n a) atTop (𝓝 0) := by
  obtain ⟨W, hW, hXW⟩ := h𝓔.exists_forall_le_two_pow_mul_of_liminf_mem h_liminf hX
  refine ⟨W, hW, fun a ha ↦ ?_⟩
  have h_lim : Tendsto (fun n ↦ 2 ^ n * c n * (2 * W a)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hc (.inr (by finiteness : 2 * W a ≠ ∞))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_lim (fun _ ↦ zero_le)
    fun n ↦ ?_
  calc c n * X n a ≤ c n * (2 ^ (n + 1) * W a) := by gcongr; exact hXW n a
    _ = 2 ^ n * c n * (2 * W a) := by ring

end Convex
