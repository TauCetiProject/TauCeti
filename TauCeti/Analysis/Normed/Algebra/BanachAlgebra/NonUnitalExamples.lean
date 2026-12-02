/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# A nonunital example: finitely supported functions on a discrete source in the uniform topology

`TauCeti.mem_closure_finsupp_iff_tendsto_zero` identifies `c₀` as the closure of the finitely
supported sequences in `ℓ∞`. The inclusion into the bounded sequences is
`ZeroAtInftyContinuousMap.toBCF`.
-/

public section

open Filter Set Topology ZeroAtInftyContinuousMap
open scoped BoundedContinuousFunction

namespace TauCeti

/-- A bounded sequence is a uniform limit of finitely supported sequences if and only if it
tends to zero. The statement only uses the pseudometric and the distinguished value `0`. -/
theorem mem_closure_finsupp_iff_tendsto_zero {E : Type*} [PseudoMetricSpace E] [Zero E]
    (f : ℕ →ᵇ E) : f ∈ closure {g : ℕ →ᵇ E | Function.HasFiniteSupport g} ↔
      Tendsto f atTop (𝓝 0) := by
  have lift (u : ℕ → E) (hu : u.HasFiniteSupport) :
      ∃ g : ZeroAtInftyContinuousMap ℕ E, ⇑g.toBCF = u := by
    have hzero : Tendsto u cofinite (pure 0) := tendsto_cofinite_pure_iff.mpr hu
    exact ⟨mkOfDiscrete u (hzero.mono_right (pure_le_nhds 0)), funext fun _ ↦ by
      simp only [toBCF_apply, coe_mkOfDiscrete]⟩
  rw [← Nat.cofinite_eq_atTop]
  refine ⟨?_, fun hf ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  · intro hf
    have hsubset : {g : ℕ →ᵇ E | Function.HasFiniteSupport g} ⊆
        range (ZeroAtInftyContinuousMap.toBCF : ZeroAtInftyContinuousMap ℕ E → ℕ →ᵇ E) := by
      intro g hg
      obtain ⟨u, hu⟩ := lift g hg
      exact ⟨u, BoundedContinuousFunction.ext fun n ↦ congrFun hu n⟩
    obtain ⟨g, rfl⟩ := closure_minimal hsubset ZeroAtInftyContinuousMap.isClosed_range_toBCF hf
    exact g.tendsto_cofinite
  · let s : Set ℕ := {n | ¬dist (f n) 0 < ε / 2}
    have hs : s.Finite := eventually_cofinite.mp (Metric.tendsto_nhds.mp hf _ (half_pos hε))
    have hg : (s.indicator f).HasFiniteSupport := hs.subset support_indicator_subset
    obtain ⟨g, hcoe⟩ := lift (s.indicator f) hg
    refine ⟨g.toBCF, by simpa only [mem_ofPred_eq, hcoe] using hg,
      lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    refine BoundedContinuousFunction.dist_le_iff_of_nonempty.mpr fun n ↦ ?_
    rw [congrFun hcoe n]
    by_cases hn : n ∈ s
    · simpa only [indicator_of_mem hn, dist_self] using (half_pos hε).le
    · simpa only [indicator_of_notMem hn] using (not_not.mp hn).le

end TauCeti
