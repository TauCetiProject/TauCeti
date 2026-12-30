/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# First-order recursions with a vanishing multiplier

Let `u` and `a` be sequences in a seminormed commutative group, and suppose that the increment
`u (n + 1) - a n` is eventually bounded by `c n * ‖u n‖` with `c n → 0`. If `a` converges, then `u`
converges to the same limit. In particular the solutions of `u (n + 1) = a n + b n • u n` with
`b n → 0` have the limit of `a`, whatever the initial value.

## Main results

* `TauCeti.tendsto_of_eventually_norm_sub_le_mul_norm`: the limit of such a sequence.

The statement generalizes `tendsto_one_of_eq_one_add_mul` of B. Braams, `lean-DLMF`, file
`DLMF/Coulomb/RhoEtaLimits/SmallParameterAndLargeOrder.lean`
(<https://github.com/bjbraams/lean-DLMF>), which is the real recursion with `a = 1`.
-/

public section

open Filter Topology

namespace TauCeti

/-- If eventually `‖u (n + 1) - a n‖ ≤ c n * ‖u n‖` with `c n → 0` and `a n → L`, then
`u n → L`. -/
theorem tendsto_of_eventually_norm_sub_le_mul_norm {E : Type*} [SeminormedAddCommGroup E]
    {u a : ℕ → E} {c : ℕ → ℝ} {L : E} (hu : ∀ᶠ n in atTop, ‖u (n + 1) - a n‖ ≤ c n * ‖u n‖)
    (hc : Tendsto c atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 L)) : Tendsto u atTop (𝓝 L) := by
  -- Once `c n ≤ 1/2` and `‖a n‖ ≤ M`, the norms stay below `max ‖u N‖ (2 M)`.
  obtain ⟨M, hM⟩ := ha.norm.isBoundedUnder_le
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hu.and ((hc.eventually_le_const one_half_pos).and (eventually_map.1 hM)))
  have hB : ∀ n, N ≤ n → ‖u n‖ ≤ max ‖u N‖ (2 * M) := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ n hn ih =>
      obtain ⟨h₁, h₂, h₃⟩ := hN n hn
      have h₄ : c n * ‖u n‖ ≤ 1 / 2 * max ‖u N‖ (2 * M) := by gcongr
      linarith [norm_le_norm_add_norm_sub' (u (n + 1)) (a n), le_max_right ‖u N‖ (2 * M)]
  have hbd : IsBoundedUnder (· ≤ ·) atTop fun n ↦ ‖‖u n‖‖ :=
    isBoundedUnder_of_eventually_le (a := max ‖u N‖ (2 * M))
      ((eventually_ge_atTop N).mono fun n hn ↦ by simpa only [norm_norm] using hB n hn)
  have h := (squeeze_zero_norm' hu (hc.zero_mul_isBoundedUnder_le hbd)).add ha
  simp only [sub_add_cancel, zero_add] at h
  exact (tendsto_add_atTop_iff_nat 1).1 h

end TauCeti
