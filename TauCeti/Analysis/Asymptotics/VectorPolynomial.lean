/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Polynomials with vector coefficients that vanish at infinity

A polynomial `t ↦ ∑ i < n, t ^ i • a i` over a normed field, with coefficients in a Hausdorff
topological vector space, that tends to `0` as `t` goes to infinity has all its coefficients equal
to `0`. The limit may be taken along any nontrivial filter on which `‖t‖ → ∞`, for example `atTop`
on `ℝ`.

## Main results

* `TauCeti.eq_zero_of_tendsto_sum_pow_smul`: the coefficients vanish.
-/

public section

open Bornology Filter Finset Topology

namespace TauCeti

/-- A polynomial `t ↦ ∑ i < n, t ^ i • a i` with vector coefficients that tends to `0` along a
nontrivial filter on which `‖t‖ → ∞` has all its coefficients equal to `0`. -/
theorem eq_zero_of_tendsto_sum_pow_smul {𝕜 F : Type*} [NormedField 𝕜] [AddCommGroup F]
    [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [T2Space F]
    {l : Filter 𝕜} [l.NeBot] (hl : l ≤ cobounded 𝕜) {n : ℕ} {a : ℕ → F}
    (h : Tendsto (fun t ↦ ∑ i ∈ range n, t ^ i • a i) l (𝓝 0)) : ∀ i < n, a i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hinv : Tendsto (fun t : 𝕜 ↦ t⁻¹) l (𝓝 0) := tendsto_inv₀_cobounded.mono_left hl
    have hne : ∀ᶠ t in l, t ≠ 0 := hl (eventually_ne_cobounded 0)
    -- Divide by `t ^ n`: every term but the leading coefficient tends to `0`.
    have hn : a n = 0 := by
      have h1 : Tendsto (fun t ↦ t⁻¹ ^ n • ∑ i ∈ range (n + 1), t ^ i • a i -
          ∑ i ∈ range n, t⁻¹ ^ (n - i) • a i) l (𝓝 0) := by
        have h2 : Tendsto (fun t : 𝕜 ↦ ∑ i ∈ range n, t⁻¹ ^ (n - i) • a i) l (𝓝 0) := by
          rw [← sum_const_zero (s := range n) (M := F)]
          refine tendsto_finsetSum _ fun i hi ↦ ?_
          have hi' : n - i ≠ 0 := by have := mem_range.mp hi; omega
          simpa [hi'] using (hinv.pow (n - i)).smul_const (a i)
        simpa using ((hinv.pow n).smul h).sub h2
      refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h1
      filter_upwards [hne] with t ht
      have hlead : t⁻¹ ^ n • t ^ n • a n = a n := by
        rw [inv_pow, inv_smul_smul₀ (pow_ne_zero n ht)]
      have hlower : t⁻¹ ^ n • ∑ i ∈ range n, t ^ i • a i =
          ∑ i ∈ range n, t⁻¹ ^ (n - i) • a i := by
        rw [smul_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [smul_smul, inv_pow_sub₀ ht (mem_range.mp hi).le, inv_pow]
      rw [sum_range_succ, smul_add, hlower, hlead, add_sub_cancel_left]
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact ih (by simpa [sum_range_succ, hn] using h) i hi
    · exact hn

end TauCeti
