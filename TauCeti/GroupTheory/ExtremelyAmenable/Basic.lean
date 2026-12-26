/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Amenable.Basic
import TauCeti.GroupTheory.Amenable.FixedPoint
import TauCeti.GroupTheory.Amenable.WeakStar

/-!
# Extremely amenable groups

A topological group is *extremely amenable* when each of its continuous actions on a nonempty
compact Hausdorff space has a fixed point. This is much stronger than amenability, which asks for
fixed points only in compact convex sets on which the group acts by affine maps: a nontrivial
compact Hausdorff group is amenable, but acts on itself by translation without fixed points.

The spaces acted on range over a universe `v`, a parameter of the definition: the notion is
`ExtremelyAmenable.{u, v} G` for `G : Type u`.

## Main definitions

* `TauCeti.ExtremelyAmenable G`: every continuous action of `G` on a nonempty compact Hausdorff
  space has a fixed point.

## Main results

* `TauCeti.ExtremelyAmenable.of_denseRange`: extreme amenability passes to the target of a
  continuous homomorphism with dense range, in particular to quotients.
* `ContinuousMulEquiv.extremelyAmenable_iff`: it is invariant under isomorphisms of topological
  groups.
* `TauCeti.ExtremelyAmenable.amenable`: extremely amenable groups are amenable.
* `TauCeti.ExtremelyAmenable.subsingleton`: a compact Hausdorff extremely amenable group is trivial.

## References

* A. S. Kechris, V. G. Pestov, S. Todorcevic, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), 106–189, §1.
-/

public section

universe u u' v

namespace TauCeti

/-- A topological group `G` is **extremely amenable** when every jointly continuous action of `G` on
a nonempty compact Hausdorff space, in the universe `v`, has a fixed point. -/
def ExtremelyAmenable (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (X : Type v) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X]
    [ContinuousSMul G X], ∃ x : X, ∀ g : G, g • x = x

variable {G : Type u} [Group G] [TopologicalSpace G]

variable (G) in
/-- The defining property of extremely amenable groups. -/
theorem extremelyAmenable_iff :
    ExtremelyAmenable.{u, v} G ↔
      ∀ (X : Type v) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X]
        [ContinuousSMul G X], ∃ x : X, ∀ g : G, g • x = x :=
  Iff.rfl

namespace ExtremelyAmenable

/-- A continuous action of an extremely amenable group on a nonempty compact Hausdorff space has a
fixed point. -/
theorem exists_forall_smul_eq (h : ExtremelyAmenable.{u, v} G) (X : Type v) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X] [ContinuousSMul G X] :
    ∃ x : X, ∀ g : G, g • x = x :=
  h X

/-- The trivial group is extremely amenable. -/
theorem of_subsingleton [Subsingleton G] : ExtremelyAmenable.{u, v} G := fun X _ _ _ _ _ _ =>
  ⟨Classical.arbitrary X, fun g => by rw [Subsingleton.elim g 1, one_smul]⟩

/-- The target of a continuous homomorphism with dense range from an extremely amenable group is
extremely amenable; in particular, so is the image under a surjective continuous homomorphism. -/
theorem of_denseRange {H : Type u'} [Group H] [TopologicalSpace H]
    (h : ExtremelyAmenable.{u, v} G) (φ : G →ₜ* H) (hφ : DenseRange φ) :
    ExtremelyAmenable.{u', v} H := fun X _ _ _ _ _ _ => by
  let _ : MulAction G X := MulAction.compHom X (φ : G →* H)
  have : ContinuousSMul G X := MulAction.continuousSMul_compHom φ.continuous
  obtain ⟨x, hx⟩ := h.exists_forall_smul_eq X
  have hx' : ∀ g : G, φ g • x = x := fun g => by
    simpa only [MulAction.compHom_smul_def, MonoidHom.coe_ofClass] using hx g
  exact ⟨x, fun k => hφ.induction_on (p := fun k => k • x = x) k
    (isClosed_eq (by fun_prop) continuous_const) hx'⟩

/-- A compact Hausdorff extremely amenable group is trivial: a nontrivial compact Hausdorff group,
for example a nontrivial finite discrete group, acts on itself by translation without fixed
points. -/
theorem subsingleton [ContinuousMul G] [CompactSpace G] [T2Space G]
    (h : ExtremelyAmenable.{u, u} G) : Subsingleton G := by
  obtain ⟨x, hx⟩ := h.exists_forall_smul_eq G
  exact subsingleton_of_forall_eq 1 fun g => by simpa using hx g

/-- An extremely amenable topological group is amenable: it fixes a mean. -/
theorem amenable [IsTopologicalGroup G] (h : ExtremelyAmenable.{u, u} G) : Amenable G := by
  obtain ⟨m, hm⟩ := h.exists_forall_smul_eq (Mean G)
  exact (amenable_iff G).2 ⟨m, Mean.isLeftInvariant_iff_forall_smul_eq.2 hm⟩

end ExtremelyAmenable

end TauCeti

/-- Extreme amenability is invariant under isomorphisms of topological groups. -/
theorem ContinuousMulEquiv.extremelyAmenable_iff {G : Type u} {H : Type u'} [Group G]
    [TopologicalSpace G] [Group H] [TopologicalSpace H] (e : G ≃ₜ* H) :
    TauCeti.ExtremelyAmenable.{u, v} G ↔ TauCeti.ExtremelyAmenable.{u', v} H :=
  ⟨fun h => h.of_denseRange e.toContinuousMonoidHom e.surjective.denseRange,
    fun h => h.of_denseRange e.symm.toContinuousMonoidHom e.symm.surjective.denseRange⟩
