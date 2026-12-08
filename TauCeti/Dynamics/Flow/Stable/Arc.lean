/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Topology.Path.Extend.Real

/-!
# Half orbits converging to a fixed point are arcs

Let `φ` be a real flow on a Hausdorff space and `x ≠ q` a point whose trajectory converges to `q`
as time tends to `+∞`. Then `q` is fixed (`Flow.fixed_of_mem_stableSet`), `x` is not periodic
(`Flow.eq_of_mem_stableSet_of_periodic`) and `t ↦ φ t x` is injective
(`Flow.orbit_injective_of_mem_stableSet_of_ne`). The forward half orbit of `x`, closed up by `q`,
is therefore an arc: it is the range of an injective path from `x` to `q`
(`Flow.exists_injective_path_range_eq_of_mem_stableSet`). The path runs along `t ↦ φ (exp s) x`
for `s ∈ ℝ`, completed by its two limits `x` and `q` (`Path.ofTendstoAtBotAtTop`). Time reversal
gives the same for the backward half orbit of a point converging to `q` as time tends to `-∞`
(`Flow.exists_injective_path_range_eq_of_mem_unstableSet`).

Arcs of this kind are the pieces from which Jordan curves through fixed points are glued, for
instance the curve formed by two orbits running between the same two fixed points.

## Main results

* `Flow.exists_injective_path_range_eq_of_mem_stableSet`: a forward half orbit converging to `q`,
  together with `q`, is an arc from its initial point to `q`.
* `Flow.exists_injective_path_range_eq_of_mem_unstableSet`: the same for a backward half orbit.
-/

public section

open Filter Set Topology

namespace Flow

variable {α : Type*} [TopologicalSpace α] [T2Space α] {φ : _root_.Flow ℝ α} {x q : α}

/-- **A forward half orbit converging to a point is an arc.** If the trajectory of `x ≠ q`
converges to `q` in forward time, then the forward half orbit of `x` together with `q` is the range
of an injective path from `x` to `q`. -/
theorem exists_injective_path_range_eq_of_mem_stableSet (hx : x ∈ stableSet φ q) (hxq : x ≠ q) :
    ∃ γ : Path x q, Function.Injective γ ∧ range γ = (fun t ↦ φ t x) '' Ici 0 ∪ {q} := by
  have hinj := orbit_injective_of_mem_stableSet_of_ne hx hxq
  have hcont : Continuous fun s ↦ φ (Real.exp s) x :=
    φ.continuous Real.continuous_exp continuous_const
  have hbot : Tendsto (fun s ↦ φ (Real.exp s) x) atBot (𝓝 x) := by
    simpa [Function.comp_def, φ.map_zero_apply] using
      ((φ.continuous_eval_const x).tendsto 0).comp Real.tendsto_exp_atBot
  have htop : Tendsto (fun s ↦ φ (Real.exp s) x) atTop (𝓝 q) :=
    (mem_stableSet.1 hx).comp Real.tendsto_exp_atTop
  have hrange : range (fun s ↦ φ (Real.exp s) x) = (fun t ↦ φ t x) '' Ioi 0 := by
    rw [← Real.range_exp, ← range_comp]
    rfl
  refine ⟨Path.ofTendstoAtBotAtTop hcont hbot htop,
    Path.injective_ofTendstoAtBotAtTop hcont hbot htop (hinj.comp Real.exp_injective) ?_ ?_ hxq,
    ?_⟩
  · -- The trajectory returns to `x` only at time `0`, which is not an exponential.
    rintro ⟨s, hs⟩
    exact (Real.exp_pos s).ne' (hinj (hs.trans (φ.map_zero_apply x).symm))
  · -- The trajectory never reaches the fixed point `q`, since `x ≠ q`.
    rintro ⟨s, hs⟩
    refine hxq ?_
    simp only at hs
    rw [← φ.map_neg_apply_map (Real.exp s) x, hs, fixed_of_mem_stableSet hx]
  · rw [Path.range_ofTendstoAtBotAtTop, hrange, union_singleton, ← insert_Ioi, image_insert_eq,
      φ.map_zero_apply, insert_comm]

/-- **A backward half orbit converging to a point is an arc.** If the trajectory of `x ≠ q`
converges to `q` in backward time, then the backward half orbit of `x` together with `q` is the
range of an injective path from `x` to `q`. -/
theorem exists_injective_path_range_eq_of_mem_unstableSet (hx : x ∈ unstableSet φ q)
    (hxq : x ≠ q) :
    ∃ γ : Path x q, Function.Injective γ ∧ range γ = (fun t ↦ φ t x) '' Iic 0 ∪ {q} := by
  obtain ⟨γ, hγ, hrange⟩ :=
    exists_injective_path_range_eq_of_mem_stableSet (φ := φ.reverse) (stableSet_reverse φ q ▸ hx)
      hxq
  refine ⟨γ, hγ, ?_⟩
  rw [hrange, coe_reverse]
  congr 1
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, neg_nonpos.2 ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨-t, neg_nonneg.2 ht, by simp only [neg_neg]⟩

end Flow
