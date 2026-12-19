/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Algebra.Order.GroupWithZero.Basic

/-!
# Sequences with a power recursion cannot decay at the negative end

Let `x : ℤ → 𝕜` be a sequence in a normed division ring with `x i ^ Q = x (i + d)` for all `i`,
where `Q` and `d` are positive. Going back by `d` steps takes a `Q`-th root, so the norms along a
backward progression stay bounded below by `min 1 ‖x i‖` when `x i ≠ 0`. Hence a nonzero such
sequence cannot satisfy `‖x i‖ * ρ ^ i → 0` as `i → -∞` for any radius `0 < ρ ≤ 1`. This is the
mechanism that rules out nonzero sections of a negative twist on a ring of power series in
characteristic `p`, where `Q` is a power of `p`.

## Main results

* `TauCeti.forall_eq_zero_of_pow_eq_of_tendsto_atBot`: a sequence with `x i ^ Q = x (i + d)` for
  all `i`, whose weighted norms `‖x i‖ * ρ ^ i` tend to zero at `-∞`, is zero.

## References

L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
arXiv:2102.13459 (2021).
-/

open Filter Topology

namespace TauCeti

public section

variable {𝕜 : Type*} [NormedDivisionRing 𝕜]

/-- Along the backward progression `i - d * k`, the norms stay above `min 1 ‖x i‖`. -/
private theorem min_one_norm_le_norm_of_pow_eq {Q d : ℕ} (hQ : 0 < Q) {x : ℤ → 𝕜}
    (hx : ∀ i, x i ^ Q = x (i + d)) (i : ℤ) (k : ℕ) :
    min 1 ‖x i‖ ≤ ‖x (i - ((d * k : ℕ) : ℤ))‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : i - ((d * (k + 1) : ℕ) : ℤ) + (d : ℤ) = i - ((d * k : ℕ) : ℤ) := by
      push_cast
      ring
    have hp : ‖x (i - ((d * (k + 1) : ℕ) : ℤ))‖ ^ Q = ‖x (i - ((d * k : ℕ) : ℤ))‖ := by
      rw [← norm_pow, hx, e]
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ‖x (i - ((d * (k + 1) : ℕ) : ℤ))‖ < 1 := hlt.trans_le (min_le_left _ _)
    have h2 := pow_le_of_le_one (norm_nonneg (x (i - ((d * (k + 1) : ℕ) : ℤ)))) h1.le hQ.ne'
    linarith

/-- A sequence `x : ℤ → 𝕜` with `x i ^ Q = x (i + d)` for all `i` is zero as soon as
`‖x i‖ * ρ ^ i` tends to zero at `-∞` for one radius `0 < ρ ≤ 1`. -/
theorem forall_eq_zero_of_pow_eq_of_tendsto_atBot {Q d : ℕ} (hQ : 0 < Q) (hd : 0 < d)
    {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) {x : ℤ → 𝕜} (hx : ∀ i, x i ^ Q = x (i + d))
    (hdecay : Tendsto (fun i : ℤ ↦ ‖x i‖ * ρ ^ i) atBot (𝓝 0)) (i : ℤ) : x i = 0 := by
  by_contra hi
  obtain ⟨m, hm⟩ : ∃ m, m = min 1 ‖x i‖ := ⟨_, rfl⟩
  have hm₀ : 0 < m := by
    rw [hm]
    exact lt_min one_pos (norm_pos_iff.2 hi)
  obtain ⟨N, hN⟩ := eventually_atBot.1 (hdecay.eventually (gt_mem_nhds hm₀))
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (i - min N 0).toNat ≤ k := ⟨_, le_rfl⟩
  have hj : i - ((d * k : ℕ) : ℤ) ≤ min N 0 := by
    have h1 : i - min N 0 ≤ ((i - min N 0).toNat : ℤ) := Int.self_le_toNat _
    have h2 : (i - min N 0).toNat ≤ d * k := hk.trans (Nat.le_mul_of_pos_left k hd)
    have h3 : (((i - min N 0).toNat : ℕ) : ℤ) ≤ ((d * k : ℕ) : ℤ) := by exact_mod_cast h2
    linarith
  have hf : ‖x (i - ((d * k : ℕ) : ℤ))‖ * ρ ^ (i - ((d * k : ℕ) : ℤ)) < m :=
    hN _ (hj.trans (min_le_left _ _))
  have hρ : 1 ≤ ρ ^ (i - ((d * k : ℕ) : ℤ)) := by
    have := zpow_le_zpow_right_of_le_one₀ hρ₀ hρ₁ (hj.trans (min_le_right _ _))
    simpa using this
  have hle := le_mul_of_one_le_right (norm_nonneg (x (i - ((d * k : ℕ) : ℤ)))) hρ
  have hlow := min_one_norm_le_norm_of_pow_eq hQ hx i k
  rw [← hm] at hlow
  linarith

end

end TauCeti
