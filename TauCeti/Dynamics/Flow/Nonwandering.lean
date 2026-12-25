/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Dynamics.OmegaLimit
public import Mathlib.Algebra.Order.Archimedean.Basic
import TauCeti.Dynamics.Flow.Basic

/-!
# The non-wandering set of a flow

A point `x` is *non-wandering* for a flow `φ` when every neighbourhood `U` of `x` meets its own
image `φ t '' U` at arbitrarily late times `t`. For continuous time the late times are essential:
at small times every neighbourhood of `x` meets its image. This file defines the set of
non-wandering points of a flow by an ordered time monoid, which covers semiflows as well, and
proves that ω-limit points and periodic points are non-wandering. The non-wandering set of a
self-map is `TauCeti.nonwanderingSet`.

## Main definitions

* `Flow.nonwanderingSet φ`: the set of non-wandering points of `φ`.

## Main results

* `Flow.isClosed_nonwanderingSet`: the non-wandering set is closed.
* `Flow.isInvariant_nonwanderingSet`: the non-wandering set is invariant.
* `Flow.omegaLimit_subset_nonwanderingSet`: every ω-limit point of a point is non-wandering.
* `Flow.mem_nonwanderingSet_of_apply_eq_self`: a point that returns to itself at a positive time
  is non-wandering.

## References

* L. Feng, Y. Wang, J. Wu, *Semiflows "monotone with respect to high-rank cones" on a Banach
  space*, SIAM J. Math. Anal. 49 (2017); arXiv:1603.05129, §3.
-/

public section

open Filter Set Topology
open scoped omegaLimit

namespace Flow

variable {τ X : Type*} [TopologicalSpace τ] [TopologicalSpace X]

section Preorder

variable [AddZero τ] [Preorder τ]

/-- The *non-wandering set* of a flow `φ`: the points `x` such that every neighbourhood `U` of `x`
meets its image `φ t '' U` at arbitrarily late times `t`. -/
def nonwanderingSet (φ : Flow τ X) : Set X :=
  {x | ∀ U ∈ 𝓝 x, ∃ᶠ t in atTop, (φ t '' U ∩ U).Nonempty}

variable {φ : Flow τ X} {x : X}

/-- Unfolding lemma for `Flow.nonwanderingSet`. -/
theorem mem_nonwanderingSet_iff :
    x ∈ φ.nonwanderingSet ↔ ∀ U ∈ 𝓝 x, ∃ᶠ t in atTop, (φ t '' U ∩ U).Nonempty :=
  Iff.rfl

/-- A point is non-wandering when every neighbourhood `U` contains, for arbitrarily late times `t`,
a point `y` with `φ t y ∈ U`. -/
theorem mem_nonwanderingSet_iff_exists_apply_mem :
    x ∈ φ.nonwanderingSet ↔ ∀ U ∈ 𝓝 x, ∃ᶠ t in atTop, ∃ y ∈ U, φ t y ∈ U := by
  simp only [mem_nonwanderingSet_iff, inter_nonempty, exists_mem_image]

/-- The non-wandering set is closed. -/
theorem isClosed_nonwanderingSet (φ : Flow τ X) : IsClosed φ.nonwanderingSet := by
  refine isClosed_of_closure_subset fun x hx U hU ↦ ?_
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 hx V hV hxV
  exact (hy V (hV.mem_nhds hyV)).mono fun _ ht ↦
    ht.mono (inter_subset_inter (image_mono hVU) hVU)

/-- If the orbit of `x` returns to `x` at arbitrarily late times, then `x` is non-wandering. -/
theorem mem_nonwanderingSet_of_frequently_apply_eq_self (h : ∃ᶠ t in atTop, φ t x = x) :
    x ∈ φ.nonwanderingSet :=
  fun _ hU ↦ h.mono fun _ ht ↦ ⟨x, ⟨x, mem_of_mem_nhds hU, ht⟩, mem_of_mem_nhds hU⟩

end Preorder

/-- The non-wandering set is invariant. -/
theorem isInvariant_nonwanderingSet [AddCommMonoid τ] [Preorder τ] (φ : Flow τ X) :
    IsInvariant φ φ.nonwanderingSet := by
  intro s x hx
  rw [mem_nonwanderingSet_iff_exists_apply_mem] at hx ⊢
  intro U hU
  refine (hx _ ((φ.continuous_toFun s).continuousAt hU)).mono fun t ⟨y, hy, hty⟩ ↦
    ⟨φ s y, hy, ?_⟩
  rwa [φ.apply_comm]

/-- Every ω-limit point of a point is non-wandering. -/
theorem omegaLimit_subset_nonwanderingSet [AddCommMonoid τ] [Preorder τ]
    [IsOrderedCancelAddMonoid τ] [ExistsAddOfLE τ] [IsDirectedOrder τ] (φ : Flow τ X) (x : X) :
    ω atTop φ {x} ⊆ φ.nonwanderingSet := by
  intro p hp
  rw [mem_nonwanderingSet_iff_exists_apply_mem]
  intro U hU
  have h := ((mem_omegaLimit_singleton_iff_mapClusterPt _ _ _ _).1 hp).frequently hU
  -- The orbit of `x` visits `U` at a time `a`, and again at a time later than `a + T`.
  obtain ⟨a, ha⟩ := h.exists
  refine frequently_atTop.2 fun T ↦ ?_
  obtain ⟨b, hb, hbU⟩ := frequently_atTop.1 h (a + T)
  obtain ⟨c, rfl⟩ := exists_add_of_le hb
  refine ⟨T + c, le_add_of_nonneg_right ((le_add_iff_nonneg_right (a + T)).1 hb), φ a x, ha, ?_⟩
  rwa [← map_add, add_comm, ← add_assoc]

/-- A point that returns to itself at a positive time is non-wandering. -/
theorem mem_nonwanderingSet_of_apply_eq_self [AddCommMonoid τ] [PartialOrder τ]
    [IsOrderedAddMonoid τ] [Archimedean τ] {φ : Flow τ X} {x : X} {T : τ} (hT : 0 < T)
    (hx : φ T x = x) : x ∈ φ.nonwanderingSet := by
  have htends : Tendsto (fun n : ℕ ↦ n • T) atTop atTop := tendsto_atTop.2 fun s ↦
    let ⟨n, hn⟩ := Archimedean.arch s hT
    (eventually_ge_atTop n).mono fun _ h ↦ hn.trans (nsmul_le_nsmul_left hT.le h)
  exact mem_nonwanderingSet_of_frequently_apply_eq_self
    (htends.frequently (.of_forall fun n ↦ nsmul_apply_eq_self hx n))

end Flow
