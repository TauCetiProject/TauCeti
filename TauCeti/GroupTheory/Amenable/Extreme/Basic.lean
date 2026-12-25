/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Topology.Algebra.MulAction.Orbit.Closure
import Mathlib.Algebra.Group.Shrink
import Mathlib.Logic.Small.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Shrink
import TauCeti.Topology.Algebra.MulAction.ULift

/-!
# Extremely amenable groups

A topological group `G` is *extremely amenable* when every jointly continuous action of `G` on a
nonempty compact Hausdorff space has a fixed point. Amenability only asks for fixed points of affine
actions on compact convex sets, so extreme amenability is much stronger: a compact Hausdorff group
acts on itself by translation, hence is extremely amenable only when it is trivial. Nontrivial
examples occur among the automorphism groups of countable structures.

`TauCeti.ExtremelyAmenable.{u, v} G` tests the spaces in universe `v`. The orbit closure of a point
has at most as many points as there are ultrafilters on `G`, so the spaces in the universe `u` of
`G` suffice (`TauCeti.ExtremelyAmenable.of_self_universe`), and all universes containing `u` give
the same notion (`TauCeti.extremelyAmenable_max_iff`).

## Main definitions

* `TauCeti.ExtremelyAmenable`: extreme amenability of a topological group.

## Main results

* `TauCeti.ExtremelyAmenable.exists_mem_fixedPoints`: a closed nonempty invariant subset of a
  compact Hausdorff space with an action of an extremely amenable group contains a fixed point.
* `TauCeti.ExtremelyAmenable.of_denseRange`: the target of a continuous homomorphism with dense
  range out of an extremely amenable group is extremely amenable. In particular, quotients are.
* `ContinuousMulEquiv.extremelyAmenable_iff`: isomorphic topological groups are extremely amenable
  together.
* `TauCeti.ExtremelyAmenable.subsingleton`: a compact Hausdorff extremely amenable group is trivial.

## References

* A. S. Kechris, V. G. Pestov, S. Todorčević, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), §1.
-/

public section

open MulAction Topology

universe u v w

namespace TauCeti

/-- A topological group is **extremely amenable** when every jointly continuous action on a nonempty
compact Hausdorff space (in universe `v`) has a fixed point. -/
def ExtremelyAmenable (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (X : Type v) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X]
    [ContinuousSMul G X], (fixedPoints G X).Nonempty

section

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Unfolding lemma for `TauCeti.ExtremelyAmenable`. -/
theorem extremelyAmenable_def : ExtremelyAmenable.{u, v} G ↔
    ∀ (X : Type v) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X]
      [ContinuousSMul G X], (fixedPoints G X).Nonempty :=
  Iff.rfl

/-- The trivial group is extremely amenable. -/
theorem ExtremelyAmenable.of_subsingleton [Subsingleton G] : ExtremelyAmenable.{u, v} G :=
  fun _ _ _ _ ⟨x⟩ _ _ => ⟨x, fun g => by rw [Subsingleton.elim g 1, one_smul]⟩

namespace ExtremelyAmenable

/-- An action of an extremely amenable group on a nonempty compact Hausdorff space has a fixed
point. -/
theorem nonempty_fixedPoints (h : ExtremelyAmenable.{u, v} G) (X : Type v) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousSMul G X] :
    (fixedPoints G X).Nonempty :=
  h X

/-- **A closed nonempty invariant subset of a compact Hausdorff space with a continuous action of an
extremely amenable group contains a fixed point.** -/
theorem exists_mem_fixedPoints (h : ExtremelyAmenable.{u, v} G) {X : Type v} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X] {S : SubMulAction G X}
    (hS : IsClosed (S : Set X)) (hne : (S : Set X).Nonempty) : ∃ x ∈ S, x ∈ fixedPoints G X := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have : Nonempty S := hne.to_subtype
  have : ContinuousSMul G S := IsInducing.subtypeVal.continuousSMul continuous_id rfl
  obtain ⟨x, hx⟩ := h.nonempty_fixedPoints S
  exact ⟨x, x.property, fun g => congrArg Subtype.val (hx g)⟩

/-- The target of a continuous homomorphism with dense range out of an extremely amenable group is
extremely amenable. -/
theorem of_denseRange (h : ExtremelyAmenable.{u, v} G) {H : Type w} [Group H] [TopologicalSpace H]
    (φ : G →ₜ* H) (hφ : DenseRange φ) : ExtremelyAmenable.{w, v} H := by
  intro X _ _ _ _ _ _
  let _ : MulAction G X := MulAction.compHom X (φ : G →* H)
  have hsmul (g : G) (x : X) : g • x = φ g • x := rfl
  have : ContinuousSMul G X :=
    ⟨((φ.continuous_toFun.comp continuous_fst).smul continuous_snd :
      Continuous fun p : G × X => φ p.1 • p.2)⟩
  obtain ⟨x, hx⟩ := h.nonempty_fixedPoints X
  refine ⟨x, fun k => ?_⟩
  -- the stabilizer of `x` is closed and contains the dense range of `φ`
  exact congrFun (hφ.equalizer (continuous_id.smul continuous_const) continuous_const
    (funext fun g => (hsmul g x).symm.trans (hx g))) k

end ExtremelyAmenable

/-- Isomorphic topological groups are extremely amenable together. -/
theorem _root_.ContinuousMulEquiv.extremelyAmenable_iff {H : Type w} [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) : ExtremelyAmenable.{u, v} G ↔ ExtremelyAmenable.{w, v} H :=
  ⟨fun h => h.of_denseRange (.ofClass e) e.surjective.denseRange,
    fun h => h.of_denseRange (.ofClass e.symm) e.symm.surjective.denseRange⟩

/-- **A compact Hausdorff group is extremely amenable only when it is trivial**: it acts on itself
by left translation, without fixed points unless it is trivial. -/
theorem ExtremelyAmenable.subsingleton [CompactSpace G] [T2Space G] [ContinuousMul G]
    (h : ExtremelyAmenable.{u, u} G) : Subsingleton G := by
  obtain ⟨x, hx⟩ := h.nonempty_fixedPoints G
  exact subsingleton_of_forall_eq 1 fun g => mul_eq_right.1 (hx g)

/-! ### Independence of the universe -/

/-- **The spaces in the universe of the group suffice for extreme amenability**: the orbit closure
of a point has at most as many points as there are ultrafilters on `G`. -/
theorem ExtremelyAmenable.of_self_universe (h : ExtremelyAmenable.{u, u} G) :
    ExtremelyAmenable.{u, v} G := by
  intro X _ _ _ ⟨x₀⟩ _ _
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
  have : ContinuousSMul G S := IsInducing.subtypeVal.continuousSMul continuous_id rfl
  let e : S ≃ₜ Shrink.{u} S := Shrink.homeomorph S
  have : CompactSpace (Shrink.{u} S) := e.compactSpace
  have : T2Space (Shrink.{u} S) := e.t2Space
  have : Nonempty (Shrink.{u} S) := ⟨e ⟨x₀, self_mem_orbitClosure G x₀⟩⟩
  have hsmul (g : G) (y : Shrink.{u} S) : e.symm (g • y) = g • e.symm y :=
    equivShrink_symm_smul g y
  have : ContinuousSMul G (Shrink.{u} S) :=
    e.symm.isInducing.continuousSMul continuous_id (hsmul _ _)
  obtain ⟨y, hy⟩ := h.nonempty_fixedPoints (Shrink.{u} S)
  refine ⟨e.symm y, fun g => ?_⟩
  rw [← SubMulAction.val_smul, ← hsmul, hy g]

/-- Extreme amenability does not depend on the universe of the spaces, as long as it contains the
universe of the group. -/
theorem extremelyAmenable_max_iff :
    ExtremelyAmenable.{u, max u v} G ↔ ExtremelyAmenable.{u, u} G := by
  refine ⟨fun h X _ _ _ _ _ _ => ?_, fun h => h.of_self_universe⟩
  obtain ⟨x, hx⟩ := h.nonempty_fixedPoints (ULift.{v} X)
  exact ⟨x.down, fun g => congrArg ULift.down (hx g)⟩

end

end TauCeti
