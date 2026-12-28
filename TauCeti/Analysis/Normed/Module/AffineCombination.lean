/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Module.BigOperators

/-!
# Limits of affine combinations with bounded coefficients

If finitely many families `x i` in a normed module converge to the same point `y` along a filter,
then so do their combinations `∑ i ∈ s, c i k • x i k`, for coefficients that are bounded and sum to
`1` (`TauCeti.tendsto_sum_smul_of_sum_eq_one`). The coefficients need not converge, nor be positive.
-/

public section

open Filter Topology

namespace TauCeti

/-- **Affine combinations with bounded coefficients of families with a common limit** have the same
limit: if every `x i`, `i ∈ s`, tends to `y` along `l`, and eventually along `l` the coefficients
`c i k`, `i ∈ s`, sum to `1`, each `c i` being bounded along `l`, then `∑ i ∈ s, c i k • x i k`
tends to `y`. -/
theorem tendsto_sum_smul_of_sum_eq_one {κ α 𝕜 E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {s : Finset κ} {l : Filter α}
    {c : κ → α → 𝕜} {x : κ → α → E} {y : E}
    (hc : ∀ i ∈ s, IsBoundedUnder (· ≤ ·) l (norm ∘ c i)) (hsum : ∀ᶠ k in l, ∑ i ∈ s, c i k = 1)
    (hx : ∀ i ∈ s, Tendsto (x i) l (𝓝 y)) :
    Tendsto (fun k => ∑ i ∈ s, c i k • x i k) l (𝓝 y) := by
  have h : Tendsto (fun k => ∑ i ∈ s, c i k • (x i k - y)) l (𝓝 0) := by
    rw [← Finset.sum_const_zero (s := s)]
    exact tendsto_finsetSum _ fun i hi =>
      (tendsto_sub_nhds_zero_iff.2 (hx i hi)).op_zero_isBoundedUnder_le (hc i hi)
        (flip (· • ·)) fun v a => (norm_smul_le a v).trans_eq (mul_comm _ _)
  refine tendsto_sub_nhds_zero_iff.1 (h.congr' ?_)
  filter_upwards [hsum] with k hk
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hk, one_smul]

end TauCeti
