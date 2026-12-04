/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.TopologicalMixing
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Factors, conjugates and iterates of topologically mixing maps

This file proves the structural properties of topological mixing
(`TauCeti.IsTopologicallyMixing`) used for maps and for the time-`t` maps of flows.

## Main results

* `TauCeti.IsTopologicallyMixing.of_semiconj`: mixing passes to factors by continuous surjective
  semiconjugacies; `TauCeti.isTopologicallyMixing_conj_iff` gives invariance under conjugacy by a
  homeomorphism.
* `TauCeti.IsTopologicallyMixing.iterate`: every iterate `T^[k]` with `k ≥ 1` of a mixing map is
  mixing.
* `TauCeti.IsTopologicallyMixing.of_iterate`, `TauCeti.isTopologicallyMixing_iterate_iff`: for
  an open map `T`, for instance a homeomorphism, mixing of one iterate `T^[k]` with `k ≥ 1` gives
  mixing of `T`. A time `n` is `q k + j` with `j < k`, and `T^[j] '' U` is again a nonempty open
  set, so finitely many applications of the mixing of `T^[k]` cover all large `n`.
-/

public section

namespace TauCeti

open Filter Set Function

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {T : X → X} {S : Y → Y}

/-- **Factors.** Topological mixing passes from `T` to `S` along a continuous surjection `e` with
`e ∘ T = S ∘ e`. -/
theorem IsTopologicallyMixing.of_semiconj {e : X → Y} (he : Continuous e)
    (hs : Surjective e) (hc : Semiconj e T S) (h : IsTopologicallyMixing T) :
    IsTopologicallyMixing S := by
  refine isTopologicallyMixing_iff.2 fun U V hU hU₀ hV hV₀ ↦ ?_
  filter_upwards [isTopologicallyMixing_iff.1 h (hU.preimage he) (hU₀.preimage hs)
    (hV.preimage he) (hV₀.preimage hs)] with n ⟨_, ⟨x, hx, rfl⟩, hxV⟩
  exact ⟨e (T^[n] x), ⟨e x, hx, (hc.iterate_right n x).symm⟩, hxV⟩

/-- **Conjugacy invariance.** For a homeomorphism `e`, the conjugate `e ∘ T ∘ e.symm` is
topologically mixing if and only if `T` is. -/
theorem isTopologicallyMixing_conj_iff (e : X ≃ₜ Y) :
    IsTopologicallyMixing (e ∘ T ∘ e.symm) ↔ IsTopologicallyMixing T :=
  ⟨IsTopologicallyMixing.of_semiconj e.symm.continuous e.symm.surjective fun y ↦ by simp,
    IsTopologicallyMixing.of_semiconj e.continuous e.surjective fun x ↦ by simp⟩

/-- **Iterates.** For `k ≥ 1`, the iterate `T^[k]` of a topologically mixing map is topologically
mixing. -/
theorem IsTopologicallyMixing.iterate (h : IsTopologicallyMixing T) {k : ℕ} (hk : 0 < k) :
    IsTopologicallyMixing T^[k] := by
  refine isTopologicallyMixing_iff.2 fun U V hU hU₀ hV hV₀ ↦ ?_
  have hlim : Tendsto (fun n : ℕ ↦ k * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n hk) tendsto_id
  filter_upwards [hlim.eventually (isTopologicallyMixing_iff.1 h hU hU₀ hV hV₀)] with n hn
  rwa [← iterate_mul]

/-- Iterates of an open map are open maps. -/
private theorem isOpenMap_iterate (hT : IsOpenMap T) : ∀ j : ℕ, IsOpenMap T^[j]
  | 0 => IsOpenMap.id
  | j + 1 => by rw [iterate_succ]; exact (isOpenMap_iterate hT j).comp hT

/-- **Mixing from one iterate.** If `T` is an open map and `T^[k]` is topologically mixing for
some `k ≥ 1`, then `T` is topologically mixing. -/
theorem IsTopologicallyMixing.of_iterate (hT : IsOpenMap T) {k : ℕ} (hk : 0 < k)
    (h : IsTopologicallyMixing T^[k]) : IsTopologicallyMixing T := by
  refine isTopologicallyMixing_iff.2 fun U V hU hU₀ hV hV₀ ↦ ?_
  have hj : ∀ j ∈ Finset.range k, ∀ᶠ q in atTop, (T^[k]^[q] '' (T^[j] '' U) ∩ V).Nonempty :=
    fun j _ ↦ isTopologicallyMixing_iff.1 h (isOpenMap_iterate hT j U hU) (hU₀.image _) hV hV₀
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 ((Finset.eventually_all _).2 hj)
  filter_upwards [eventually_ge_atTop (Q * k)] with n hn
  obtain ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hyV⟩ :=
    hQ (n / k) ((Nat.le_div_iff_mul_le hk).2 hn) (n % k) (Finset.mem_range.2 (Nat.mod_lt n hk))
  refine ⟨_, ⟨x, hx, ?_⟩, hyV⟩
  rw [← iterate_mul, ← iterate_add_apply, Nat.div_add_mod]

/-- For an open map `T`, for instance a homeomorphism, and `k ≥ 1`, the iterate `T^[k]` is
topologically mixing if and only if `T` is. -/
theorem isTopologicallyMixing_iterate_iff (hT : IsOpenMap T) {k : ℕ} (hk : 0 < k) :
    IsTopologicallyMixing T^[k] ↔ IsTopologicallyMixing T :=
  ⟨IsTopologicallyMixing.of_iterate hT hk, fun h ↦ h.iterate hk⟩

end TauCeti
