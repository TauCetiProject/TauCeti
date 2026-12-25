/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.StrongStable
public import TauCeti.Dynamics.StableSet

/-!
# Stable sets of a flow and of its time maps

For a flow `g` of `ℝ` and a time `T > 0`, this file compares the strong stable set of a point `x`
for `g` (`Flow.strongStableSet`) with the stable set of `x` for the map `g T` (`TauCeti.stableSet`).
The first is contained in the second. On a compact space the two are equal, because the maps `g s`,
`0 ≤ s ≤ T`, are uniformly equicontinuous there. A rate below `c` for the flow is a rate below
`T * c` for the time-`T` map.

## Main results

* `Flow.strongStableSet_subset_stableSet_apply`, `Flow.strongStableSet_eq_stableSet_apply`: the
  inclusion, and the equality on a compact space.
* `Flow.strongUnstableSet_eq_unstableSet_toHomeomorph`: the same equality for the unstable sets.
* `Flow.strongStableSetRateLT_subset_stableSetRateLT_apply`: the comparison of the rates.
-/

public section

open Filter Set
open scoped Topology

namespace Flow

variable {X : Type*} [PseudoMetricSpace X] {T : ℝ}

/-- The strong stable set of a point for a flow lies in its stable set for each time-`T` map,
`T > 0`. -/
theorem strongStableSet_subset_stableSet_apply (g : Flow ℝ X) (hT : 0 < T) (x : X) :
    g.strongStableSet x ⊆ TauCeti.stableSet (g T) x := by
  intro y hy
  have hlim : Tendsto (fun n : ℕ ↦ n • T) atTop atTop := tendsto_id.atTop_nsmul_const hT
  simpa only [TauCeti.mem_stableSet_iff, Function.comp_def, g.map_nsmul] using
    (mem_strongStableSet_iff.1 hy).comp hlim

/-- The points approaching the orbit of `x` under a flow at a rate below `c` approach it under the
time-`T` map, `T > 0`, at a rate below `T * c`. -/
theorem strongStableSetRateLT_subset_stableSetRateLT_apply (g : Flow ℝ X) (hT : 0 < T) (c : ℝ)
    (x : X) : g.strongStableSetRateLT c x ⊆ TauCeti.stableSetRateLT (g T) (T * c) x := by
  intro y hy
  obtain ⟨a, hac, C, hC, h⟩ := mem_strongStableSetRateLT_iff_exists.1 hy
  refine TauCeti.mem_stableSetRateLT_iff_exists.2 ⟨Real.exp (T * a),
    ⟨Real.exp_pos _, Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hac hT)⟩, C, hC, fun n ↦ ?_⟩
  rw [← g.map_nsmul, ← Real.exp_natCast_mul]
  refine (h (n • T) (by positivity)).trans_eq ?_
  rw [nsmul_eq_mul]
  ring_nf

/-- On a compact space, the strong stable set of a point for a flow is its stable set for each
time-`T` map, `T > 0`. -/
theorem strongStableSet_eq_stableSet_apply [CompactSpace X] (g : Flow ℝ X) (hT : 0 < T) (x : X) :
    g.strongStableSet x = TauCeti.stableSet (g T) x := by
  refine (g.strongStableSet_subset_stableSet_apply hT x).antisymm fun y hy ↦ ?_
  refine mem_strongStableSet_iff.2 (Metric.tendsto_atTop.2 fun ε hε ↦ ?_)
  -- points that are `δ`-close stay `ε`-close at all the times in `[0, T]`
  have hunif : UniformContinuousOn (fun p : ℝ × X ↦ g p.1 p.2) (Icc 0 T ×ˢ univ) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous (by fun_prop)
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuousOn_iff.1 hunif ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (TauCeti.mem_stableSet_iff.1 hy) δ hδ
  refine ⟨N * T, fun t ht ↦ ?_⟩
  -- write `t = s + n • T` with `0 ≤ s < T` and `n ≥ N`
  have ht₀ : 0 ≤ t := (by positivity : (0 : ℝ) ≤ N * T).trans ht
  have hn : N ≤ ⌊t / T⌋₊ := Nat.le_floor ((le_div_iff₀ hT).2 ht)
  have hs₀ : 0 ≤ t - ⌊t / T⌋₊ • T := by
    rw [nsmul_eq_mul, sub_nonneg, ← le_div_iff₀ hT]
    exact Nat.floor_le (by positivity)
  have hsT : t - ⌊t / T⌋₊ • T ≤ T := by
    have := (div_lt_iff₀ hT).1 (Nat.lt_floor_add_one (t / T))
    rw [nsmul_eq_mul]
    linarith
  have hd := hN _ hn
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg] at hd ⊢
  have key := hδε (t - ⌊t / T⌋₊ • T, (g T)^[⌊t / T⌋₊] y) ⟨⟨hs₀, hsT⟩, mem_univ _⟩
    (t - ⌊t / T⌋₊ • T, (g T)^[⌊t / T⌋₊] x) ⟨⟨hs₀, hsT⟩, mem_univ _⟩
    (by rwa [Prod.dist_eq, dist_self, max_eq_right dist_nonneg])
  simpa only [← g.map_nsmul, ← g.map_add, sub_add_cancel] using key

/-- On a compact space, the strong unstable set of a point for a flow is its unstable set for the
homeomorphism `g.toHomeomorph T`, for each `T > 0`. -/
theorem strongUnstableSet_eq_unstableSet_toHomeomorph [CompactSpace X] (g : Flow ℝ X) (hT : 0 < T)
    (x : X) : g.strongUnstableSet x = (g.toHomeomorph T).unstableSet x := by
  rw [← Homeomorph.stableSet_symm, coe_toHomeomorph_symm, ← strongStableSet_reverse,
    strongStableSet_eq_stableSet_apply _ hT, coe_reverse_apply]

end Flow
