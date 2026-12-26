/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.ExtremelyAmenable.Basic
import Mathlib.Topology.Instances.Shrink
import TauCeti.Topology.Algebra.MulAction.Orbit.Closure
import TauCeti.Topology.Algebra.MulAction.ULift

/-!
# Extreme amenability does not depend on the universe

The definition of `TauCeti.ExtremelyAmenable.{u, v} G`, for a topological group `G` in the universe
`u`, tests the actions of `G` on compact Hausdorff spaces in a second universe `v`. The points of an
orbit closure are limits of the orbit map along ultrafilters on `G`, so an orbit closure has at most
as many points as there are ultrafilters on `G`, and is homeomorphic to a space in the universe `u`.
Hence the spaces in the universe of `G` suffice, and all universes that contain `u` give the same
notion.

## Main results

* `TauCeti.ExtremelyAmenable.of_self_universe`: a group that has fixed points in the compact
  Hausdorff spaces of its own universe has them in those of every universe.
* `TauCeti.extremelyAmenable_max_iff`: extreme amenability is the same notion in all universes that
  contain the universe of the group.
-/

public section

open MulAction Topology

universe u v

namespace TauCeti

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **The spaces in the universe of the group suffice for extreme amenability**: if every continuous
action of `G` on a nonempty compact Hausdorff space in the universe of `G` has a fixed point, then
so does every continuous action of `G` on a nonempty compact Hausdorff space in any universe. -/
theorem ExtremelyAmenable.of_self_universe (h : ExtremelyAmenable.{u, u} G) :
    ExtremelyAmenable.{u, v} G := by
  refine (extremelyAmenable_iff G).2 fun X _ _ _ ⟨x₀⟩ _ _ => ?_
  let S := orbitClosure G x₀
  -- each point of `S` is the limit of the orbit map along some ultrafilter on `G`
  have hlim (y : S) :
      ∃ U : Ultrafilter G, Filter.Tendsto (fun g => g • x₀) (U : Filter G) (𝓝 (y : X)) := by
    have : (Filter.comap (fun g : G => g • x₀) (𝓝 (y : X))).NeBot :=
      Filter.comap_neBot_iff_frequently.2 (mem_closure_iff_frequently.1 <|
        mem_orbitClosure.1 y.property)
    exact ⟨.of _, Filter.tendsto_iff_comap.2 (Ultrafilter.of_le _)⟩
  choose U hU using hlim
  have : Small.{u} S := small_of_injective (f := U) fun y z hyz =>
    Subtype.ext (tendsto_nhds_unique (hU y) (hyz ▸ hU z))
  -- so `G` acts on a copy of `S` in the universe `u`, and a fixed point there is one in `S`
  let e : S ≃ₜ Shrink.{u} S := Shrink.homeomorph S
  -- `Shrink.homeomorph S` is defined as `equivShrink S` with its continuity, so its equivariance is
  -- that of `equivShrink S`
  have hsmul (g : G) (y : Shrink.{u} S) : e.symm (g • y) = g • e.symm y :=
    equivShrink_symm_smul g y
  have : CompactSpace (Shrink.{u} S) := e.compactSpace
  have : T2Space (Shrink.{u} S) := e.t2Space
  have : Nonempty (Shrink.{u} S) := ⟨e ⟨x₀, self_mem_orbitClosure G x₀⟩⟩
  have : ContinuousSMul G (Shrink.{u} S) :=
    e.symm.isInducing.continuousSMul continuous_id (hsmul _ _)
  obtain ⟨y, hy⟩ := h.exists_forall_smul_eq (Shrink.{u} S)
  exact ⟨e.symm y, fun g => by rw [← SubMulAction.val_smul, ← hsmul, hy g]⟩

/-- **Extreme amenability does not depend on the universe of the spaces**, as long as it contains
the universe of the group. -/
theorem extremelyAmenable_max_iff :
    ExtremelyAmenable.{u, max u v} G ↔ ExtremelyAmenable.{u, u} G := by
  refine ⟨fun h => (extremelyAmenable_iff G).2 fun X _ _ _ _ _ _ => ?_, fun h => h.of_self_universe⟩
  obtain ⟨x, hx⟩ := h.exists_forall_smul_eq (ULift.{v} X)
  exact ⟨x.down, fun g => congrArg ULift.down (hx g)⟩

end TauCeti
