/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.StrongStable
public import TauCeti.Dynamics.StableSet
import TauCeti.Dynamics.TopologicalEntropy.Flow

/-!
# Stable sets of a flow and of its time maps

For a flow `g` of `ℝ` and a time `T > 0`, this file compares the strong stable set of a point `x`
for `g` (`Flow.strongStableSet`) with the stable set of `x` for the map `g T` (`TauCeti.stableSet`).
The first is contained in the second. If the forward orbit of `x` eventually stays in a compact set,
for instance if the space is compact or `x` lies in a compact invariant set, the two are equal,
because the maps `g s`, `0 ≤ s ≤ T`, are uniformly equicontinuous at the points of a compact set. A
rate below `c` for the flow is a rate below `T * c` for the time-`T` map.

## Main results

* `Flow.strongStableSet_subset_stableSet_timeMap`, `Flow.strongStableSet_eq_stableSet_timeMap`: the
  inclusion, and the equality when the forward orbit of `x` eventually stays in a compact set.
* `Flow.strongUnstableSet_subset_unstableSet_toHomeomorph`,
  `Flow.strongUnstableSet_eq_unstableSet_toHomeomorph`: the same for the unstable sets.
* `Flow.strongStableSetRateLT_subset_stableSetRateLT_timeMap`: the comparison of the rates.
-/

public section

open Filter Set
open scoped Topology

namespace Flow

variable {X : Type*} [PseudoMetricSpace X] {T : ℝ} {x : X}

/-- The strong stable set of a point for a flow lies in its stable set for each time-`T` map,
`T > 0`. -/
theorem strongStableSet_subset_stableSet_timeMap (g : Flow ℝ X) (hT : 0 < T) (x : X) :
    g.strongStableSet x ⊆ TauCeti.stableSet (g T) x := by
  intro y hy
  have hlim : Tendsto (fun n : ℕ ↦ n • T) atTop atTop := tendsto_id.atTop_nsmul_const hT
  simpa only [TauCeti.mem_stableSet_iff, Function.comp_def, g.map_nsmul] using
    (mem_strongStableSet_iff.1 hy).comp hlim

/-- If the distance `dist (g t y) (g t x)` has an exponential growth rate below `c` as `t → ∞`, then
for `T > 0` the distance of the iterates `(g T)^[n] y` and `(g T)^[n] x` has an exponential growth
rate below `T * c` as `n → ∞`. -/
theorem strongStableSetRateLT_subset_stableSetRateLT_timeMap (g : Flow ℝ X) (hT : 0 < T) (c : ℝ)
    (x : X) : g.strongStableSetRateLT c x ⊆ TauCeti.stableSetRateLT (g T) (T * c) x := by
  intro y hy
  obtain ⟨a, hac, C, hC, h⟩ := mem_strongStableSetRateLT_iff_exists.1 hy
  refine TauCeti.mem_stableSetRateLT_iff_exists.2 ⟨Real.exp (T * a),
    ⟨Real.exp_pos _, Real.exp_lt_exp.2 (mul_lt_mul_of_pos_left hac hT)⟩, C, hC, fun n ↦ ?_⟩
  rw [← g.map_nsmul, ← Real.exp_natCast_mul]
  refine (h (n • T) (by positivity)).trans_eq ?_
  rw [nsmul_eq_mul]
  ring_nf

/-- If the forward orbit of `x` under a flow eventually stays in a compact set, the strong stable
set of `x` is its stable set for each time-`T` map, `T > 0`. On a compact space this holds for every
`x`, with `K = univ`. -/
theorem strongStableSet_eq_stableSet_timeMap (g : Flow ℝ X) (hT : 0 < T) {K : Set X}
    (hK : IsCompact K) (hx : ∀ᶠ t in atTop, g t x ∈ K) :
    g.strongStableSet x = TauCeti.stableSet (g T) x := by
  refine (g.strongStableSet_subset_stableSet_timeMap hT x).antisymm fun y hy ↦ ?_
  refine mem_strongStableSet_iff.2 (Metric.tendsto_atTop.2 fun ε hε ↦ ?_)
  -- points that are `δ`-close to a point of `K` stay `ε`-close to it at all the times in `[0, T]`
  obtain ⟨V, hV, hVε⟩ :=
    TauCeti.exists_mem_uniformity_forall_mem_flow_mem_of_isCompact_of_isCompact g
      (isCompact_Icc (a := (0 : ℝ)) (b := T)) hK (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_uniformity_dist.1 hV
  have hxK : ∀ᶠ n : ℕ in atTop, (g T)^[n] x ∈ K := by
    simpa only [g.map_nsmul, id] using (tendsto_id.atTop_nsmul_const hT).eventually hx
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hxK.and ((TauCeti.mem_stableSet_iff.1 hy).eventually_lt_const hδ))
  refine ⟨N • T, fun t ht ↦ ?_⟩
  obtain ⟨n, hn, s, hs, -, hts⟩ := g.exists_apply_eq_apply_iterate hT ht
  obtain ⟨hnK, hnδ⟩ := hN n hn
  rw [dist_zero_right, Real.norm_of_nonneg dist_nonneg, hts, hts, dist_comm]
  exact hVε _ hnK _ (hδV (by rwa [dist_comm])) s (Ico_subset_Icc_self hs)

/-- The strong unstable set of a point for a flow lies in its unstable set for the homeomorphism
`g.toHomeomorph T`, for each `T > 0`. -/
theorem strongUnstableSet_subset_unstableSet_toHomeomorph (g : Flow ℝ X) (hT : 0 < T) (x : X) :
    g.strongUnstableSet x ⊆ (g.toHomeomorph T).unstableSet x := by
  rw [← Homeomorph.stableSet_symm, coe_toHomeomorph_symm, ← strongStableSet_reverse,
    ← coe_reverse_apply]
  exact g.reverse.strongStableSet_subset_stableSet_timeMap hT x

/-- If the backward orbit of `x` under a flow eventually stays in a compact set, the strong unstable
set of `x` is its unstable set for the homeomorphism `g.toHomeomorph T`, for each `T > 0`. On a
compact space this holds for every `x`, with `K = univ`. -/
theorem strongUnstableSet_eq_unstableSet_toHomeomorph (g : Flow ℝ X) (hT : 0 < T) {K : Set X}
    (hK : IsCompact K) (hx : ∀ᶠ t in atTop, g (-t) x ∈ K) :
    g.strongUnstableSet x = (g.toHomeomorph T).unstableSet x := by
  rw [← Homeomorph.stableSet_symm, coe_toHomeomorph_symm, ← strongStableSet_reverse,
    g.reverse.strongStableSet_eq_stableSet_timeMap hT hK (by simpa only [reverse_apply] using hx),
    coe_reverse_apply]

end Flow
