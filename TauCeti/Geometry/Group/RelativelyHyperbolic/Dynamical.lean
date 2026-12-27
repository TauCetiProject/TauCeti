/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Conjugates.Family
public import TauCeti.Topology.Algebra.GroupAction.Convergence.GeometricallyFinite
import Mathlib.Algebra.Group.Shrink
import Mathlib.Topology.Instances.Shrink
import TauCeti.Topology.Bases

/-!
# The dynamical form of relative hyperbolicity

A group is hyperbolic relative to a set `ℋ` of subgroups in the dynamical sense if it has a
geometrically finite convergence action on a compact metrizable space with at least three points
whose set of peripheral subgroups is `ℋ`. This is the definition of Blayac and Viaggi, after Yaman,
without the condition that the members of `ℋ` are finitely generated. That condition is the separate
predicate `TauCeti.HasFinitelyGeneratedMembers ℋ`.

The definition by actions on fine hyperbolic graphs is in
`TauCeti.Geometry.Group.RelativelyHyperbolic.Basic`. The two definitions differ in elementary cases.
In the sense of graphs, a finite group is hyperbolic relative to the empty set and an infinite group
is hyperbolic relative to itself. Neither holds in the dynamical sense. That a geometrically finite
action with finitely generated peripheral subgroups makes the group hyperbolic relative to them in
the sense of graphs is a theorem of Yaman, which is not formalized here.

## Main definitions

* `Group.IsDynamicallyHyperbolicRelativeTo G ℋ`: some geometrically finite convergence action of `G`
  has `ℋ` as its set of peripheral subgroups.
* `Group.IsDynamicallyHyperbolicRelativeToFamily P`: the same for the set of conjugates of a
  pairwise non-conjugate family `P`.

## Main results

* `TauCeti.IsGeometricallyFiniteAction.isDynamicallyHyperbolicRelativeTo`: the space in the
  definition may be taken in any universe.
* `TauCeti.hasFinitelyGeneratedMembers_peripheralSubgroups_iff`: the peripheral subgroups of an
  action are finitely generated if and only if the action has finitely generated peripherals.
* `Group.IsDynamicallyHyperbolicRelativeTo.infinite`,
  `Group.IsDynamicallyHyperbolicRelativeTo.top_notMem`: the group is infinite and does not belong to
  the set `ℋ`.
* `Group.isDynamicallyHyperbolicRelativeToFamily_congr`: replacing the members of a family by
  conjugates does not change whether the group is hyperbolic relative to it.

## References

* P.-L. Blayac and G. Viaggi, *Divisible convex sets with properly embedded cones*,
  Publ. Math. IHÉS 141 (2025), Definition 6.7.
* B. H. Bowditch, *Relatively hyperbolic groups*, Internat. J. Algebra Comput. 22 (2012), 1250016,
  §6.
* A. Yaman, *A topological characterisation of relatively hyperbolic groups*, J. reine angew. Math.
  566 (2004), 41–89.
-/

public section

open Function MulAction Set TauCeti
open scoped Cardinal Pointwise

universe u v w

namespace Group

variable {G : Type u} {H : Type v} [Group G] [Group H] {ℋ : Set (Subgroup G)}

/-- A group `G` is hyperbolic relative to a set `ℋ` of subgroups in the *dynamical* sense if it has
a geometrically finite convergence action on a compact metrizable space with at least three points
whose peripheral subgroups are the members of `ℋ`. The space is taken in `Type`; by
`TauCeti.IsGeometricallyFiniteAction.isDynamicallyHyperbolicRelativeTo` this is no restriction. -/
def IsDynamicallyHyperbolicRelativeTo (G : Type u) [Group G] (ℋ : Set (Subgroup G)) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : MulAction G Y),
    IsGeometricallyFiniteAction G Y ∧ peripheralSubgroups G Y = ℋ

/-- The defining characterization of relative hyperbolicity in the dynamical sense. -/
theorem isDynamicallyHyperbolicRelativeTo_iff : IsDynamicallyHyperbolicRelativeTo G ℋ ↔
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : MulAction G Y),
      IsGeometricallyFiniteAction G Y ∧ peripheralSubgroups G Y = ℋ := Iff.rfl

/-- A geometrically finite convergence action on a space in any universe makes the group hyperbolic
relative to its set of peripheral subgroups in the dynamical sense. -/
theorem _root_.TauCeti.IsGeometricallyFiniteAction.isDynamicallyHyperbolicRelativeTo {Y : Type w}
    [TopologicalSpace Y] [MulAction G Y] (h : IsGeometricallyFiniteAction G Y) :
    IsDynamicallyHyperbolicRelativeTo G (peripheralSubgroups G Y) := by
  -- A compact metrizable space has at most continuum many points.
  have := h.compactSpace
  have := h.metrizableSpace
  have : Small.{0} Y := by
    have hY : Cardinal.lift.{0} #Y ≤ Cardinal.lift.{w} #(Set ℕ) := by
      simpa using mk_le_continuum_of_secondCountableTopology Y
    exact Cardinal.small_of_lift_mk_le_lift hY
  refine ⟨Shrink.{0} Y, inferInstance, inferInstance,
    h.map (.refl G) (Shrink.homeomorph Y) (equivShrink_smul · ·), ?_⟩
  ext P
  simpa using map_mem_peripheralSubgroups_iff (P := P) (.refl G) (Shrink.homeomorph Y)
    (equivShrink_smul · ·)

/-- An action has finitely generated peripherals if and only if its set of peripheral subgroups has
finitely generated members. -/
theorem _root_.TauCeti.hasFinitelyGeneratedMembers_peripheralSubgroups_iff {Y : Type*}
    [TopologicalSpace Y] [MulAction G Y] :
    HasFinitelyGeneratedMembers (peripheralSubgroups G Y) ↔ HasFinitelyGeneratedPeripherals G Y :=
  hasFinitelyGeneratedMembers_iff.trans hasFinitelyGeneratedPeripherals_def.symm

namespace IsDynamicallyHyperbolicRelativeTo

/-- A group that is hyperbolic relative to some set of subgroups in the dynamical sense is
infinite. -/
theorem infinite (h : IsDynamicallyHyperbolicRelativeTo G ℋ) : Infinite G := by
  obtain ⟨Y, _, _, hY, -⟩ := h
  exact hY.infinite

/-- The members of `ℋ` are infinite. -/
theorem infinite_of_mem (h : IsDynamicallyHyperbolicRelativeTo G ℋ) {P : Subgroup G}
    (hP : P ∈ ℋ) : Infinite P := by
  obtain ⟨Y, _, _, -, rfl⟩ := h
  exact infinite_of_mem_peripheralSubgroups hP

/-- In the dynamical sense, no group is hyperbolic relative to a set that contains the whole
group. -/
theorem top_notMem (h : IsDynamicallyHyperbolicRelativeTo G ℋ) : ⊤ ∉ ℋ := by
  obtain ⟨Y, _, _, hY, rfl⟩ := h
  exact hY.top_notMem_peripheralSubgroups

/-- If `G` is hyperbolic relative to `ℋ` in the dynamical sense, then `ℋ` is closed under
conjugation. -/
theorem conj_smul_mem_iff (h : IsDynamicallyHyperbolicRelativeTo G ℋ) (g : G) {P : Subgroup G} :
    MulAut.conj g • P ∈ ℋ ↔ P ∈ ℋ := by
  obtain ⟨Y, _, _, hY, rfl⟩ := h
  have := hY.continuousConstSMul
  exact conj_smul_mem_peripheralSubgroups_iff g

/-- Relative hyperbolicity in the dynamical sense is transported along group isomorphisms. -/
theorem map (h : IsDynamicallyHyperbolicRelativeTo G ℋ) (φ : G ≃* H) :
    IsDynamicallyHyperbolicRelativeTo H (Subgroup.map φ.toMonoidHom '' ℋ) := by
  obtain ⟨Y, _, _, hY, rfl⟩ := h
  let _ : MulAction H Y := .compHom Y φ.symm.toMonoidHom
  have he (g : G) (y : Y) : Homeomorph.refl Y (g • y) = φ g • Homeomorph.refl Y y := by
    simp [compHom_smul_def]
  refine ⟨Y, inferInstance, inferInstance, hY.map φ (.refl Y) he, ?_⟩
  ext Q
  obtain ⟨P, rfl⟩ := φ.mapSubgroup.surjective Q
  exact (map_mem_peripheralSubgroups_iff φ (.refl Y) he).trans
    (Subgroup.map_injective φ.injective).mem_set_image.symm

end IsDynamicallyHyperbolicRelativeTo

/-- Relative hyperbolicity in the dynamical sense is invariant under group isomorphisms. -/
theorem _root_.MulEquiv.isDynamicallyHyperbolicRelativeTo_image_map_iff (φ : G ≃* H) :
    IsDynamicallyHyperbolicRelativeTo H (Subgroup.map φ.toMonoidHom '' ℋ) ↔
      IsDynamicallyHyperbolicRelativeTo G ℋ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map φ⟩
  simpa [image_image, Subgroup.map_map] using h.map φ.symm

/-! ### Families of subgroups -/

variable {ι : Type*} {P Q : ι → Subgroup G}

/-- A group is hyperbolic relative to a family `P` of subgroups in the *dynamical* sense if the
members of the family are pairwise non-conjugate and the group is hyperbolic relative to the set of
all their conjugates in the dynamical sense. -/
@[mk_iff]
structure IsDynamicallyHyperbolicRelativeToFamily (P : ι → Subgroup G) : Prop where
  /-- The members of the family are pairwise non-conjugate. -/
  pairwiseNotConj : PairwiseNotConj P
  /-- The group is hyperbolic relative to the set of all conjugates of the members. -/
  isDynamicallyHyperbolicRelativeTo : IsDynamicallyHyperbolicRelativeTo G (familyConjugates P)

/-- Replacing the members of a family by conjugates does not change whether the group is hyperbolic
relative to it in the dynamical sense. -/
theorem isDynamicallyHyperbolicRelativeToFamily_congr
    (h : ∀ i, ∃ g : G, MulAut.conj g • P i = Q i) :
    IsDynamicallyHyperbolicRelativeToFamily P ↔ IsDynamicallyHyperbolicRelativeToFamily Q := by
  simp only [isDynamicallyHyperbolicRelativeToFamily_iff, pairwiseNotConj_congr h,
    familyConjugates_congr h]

/-- Hyperbolicity relative to a family in the dynamical sense does not depend on how the family is
indexed. -/
@[simp]
theorem _root_.Equiv.isDynamicallyHyperbolicRelativeToFamily_comp_iff {κ : Type*} (e : κ ≃ ι) :
    IsDynamicallyHyperbolicRelativeToFamily (P ∘ e) ↔
      IsDynamicallyHyperbolicRelativeToFamily P := by
  rw [isDynamicallyHyperbolicRelativeToFamily_iff, isDynamicallyHyperbolicRelativeToFamily_iff,
    e.surjective.familyConjugates_comp, e.pairwiseNotConj_comp_iff]

/-- In the dynamical sense, hyperbolicity relative to the empty family is hyperbolicity relative to
the empty set. -/
@[simp]
theorem isDynamicallyHyperbolicRelativeToFamily_iff_of_isEmpty [IsEmpty ι] :
    IsDynamicallyHyperbolicRelativeToFamily P ↔ IsDynamicallyHyperbolicRelativeTo G ∅ := by
  simp [isDynamicallyHyperbolicRelativeToFamily_iff]

/-- The members of a peripheral family are infinite. -/
theorem IsDynamicallyHyperbolicRelativeToFamily.infinite_apply
    (h : IsDynamicallyHyperbolicRelativeToFamily P) (i : ι) : Infinite (P i) :=
  h.isDynamicallyHyperbolicRelativeTo.infinite_of_mem (apply_mem_familyConjugates P i)

/-- Hyperbolicity relative to a family in the dynamical sense is invariant under group
isomorphisms. -/
theorem _root_.MulEquiv.isDynamicallyHyperbolicRelativeToFamily_map_iff (φ : G ≃* H) :
    IsDynamicallyHyperbolicRelativeToFamily (fun i ↦ (P i).map φ.toMonoidHom) ↔
      IsDynamicallyHyperbolicRelativeToFamily P := by
  rw [isDynamicallyHyperbolicRelativeToFamily_iff, isDynamicallyHyperbolicRelativeToFamily_iff,
    φ.pairwiseNotConj_map_iff, ← φ.toMonoidHom.image_map_familyConjugates φ.surjective,
    φ.isDynamicallyHyperbolicRelativeTo_image_map_iff]

/-- Hyperbolicity relative to a family in the dynamical sense is transported along group
isomorphisms. -/
theorem IsDynamicallyHyperbolicRelativeToFamily.map
    (h : IsDynamicallyHyperbolicRelativeToFamily P) (φ : G ≃* H) :
    IsDynamicallyHyperbolicRelativeToFamily fun i ↦ (P i).map φ.toMonoidHom :=
  φ.isDynamicallyHyperbolicRelativeToFamily_map_iff.2 h

end Group
