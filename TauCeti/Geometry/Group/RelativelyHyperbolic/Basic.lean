/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.Conjugates.Family
public import TauCeti.Combinatorics.SimpleGraph.Fine
public import TauCeti.Geometry.Group.Hyperbolic.Basic
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Infinite
import Mathlib.Algebra.Group.Shrink
import Mathlib.Algebra.Module.PUnit
import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Relatively hyperbolic groups

A group `G` is hyperbolic relative to a set `ℋ` of subgroups if it acts on a connected fine
hyperbolic graph with finitely many orbits of edges and finite edge stabilizers, and `ℋ` is the set
of infinite vertex stabilizers. The set `ℋ` is then closed under conjugation. A family of subgroups
is a peripheral family of `G` if its members are pairwise non-conjugate and `G` is hyperbolic
relative to the set of all their conjugates.

This is Bowditch's Definition 2 without its clause (4), which requires the members of `ℋ` to be
finitely generated. That clause is the separate predicate `Set.HasFinitelyGeneratedMembers ℋ`.

## Main definitions

* `TauCeti.IsRelativelyHyperbolicGraphAction G K`: the action of `G` on the vertices of the simple
  graph `K` satisfies the conditions above.
* `Group.IsHyperbolicRelativeTo G ℋ`: `G` is hyperbolic relative to the set `ℋ` of subgroups.
* `Group.IsHyperbolicRelativeToFamily P`: the group is hyperbolic relative to the family `P`.

## Main results

* `TauCeti.IsRelativelyHyperbolicGraphAction.isHyperbolicRelativeTo`: the graph in the definition
  may have its vertices in any universe.
* `Group.IsHyperbolicRelativeTo.conj_smul_mem_iff`: `ℋ` is closed under conjugation.
* `Group.IsHyperbolicRelativeTo.exists_finite_forall_exists_conj_smul_mem`: `ℋ` consists of
  finitely many conjugacy classes. So a peripheral family is finite
  (`Group.IsHyperbolicRelativeToFamily.finite`).
* `Group.isHyperbolicRelativeToFamily_congr`: replacing the members of a family by conjugates does
  not change whether the group is hyperbolic relative to it.
* `Group.IsHyperbolic.isHyperbolicRelativeTo_empty`: a hyperbolic group is hyperbolic relative to
  the empty set.
* `Group.isHyperbolicRelativeTo_singleton_top_iff`: a group is hyperbolic relative to itself if and
  only if it is infinite.

## References

* B. H. Bowditch, *Relatively hyperbolic groups*, Internat. J. Algebra Comput. 22 (2012), 1250016,
  §2, Definition 2.
-/

public section

open Function MulAction Set TauCeti
open scoped Pointwise

universe u v w

namespace TauCeti

variable {G H : Type*} {V W : Type*} [Group G] [Group H] [MulAction G V] [MulAction H W]

/-- The conditions on an action of a group `G` on a simple graph `K` in the graph form of relative
hyperbolicity: `G` acts by graph automorphisms on the connected, fine and hyperbolic graph
`K`, with finitely many orbits of edges and finite edge stabilizers.

Hyperbolicity is stated by slim triangles of shortest walks. By
`SimpleGraph.isGromovHyperbolic_iff_exists_isRipsHyperbolicWith` this is Gromov hyperbolicity of the
vertex set with the graph distance. The stabilizer of an edge contains the elements that exchange
its two ends. -/
structure IsRelativelyHyperbolicGraphAction (G : Type*) {V : Type*} [Group G] [MulAction G V]
    (K : SimpleGraph V) : Prop where
  /-- The group acts by graph automorphisms. -/
  adj_smul (g : G) ⦃v w : V⦄ : K.Adj v w → K.Adj (g • v) (g • w)
  /-- The graph is connected. -/
  connected : K.Connected
  /-- The graph is fine. -/
  isFine : K.IsFine
  /-- The graph is hyperbolic. -/
  exists_isRipsHyperbolicWith : ∃ δ : ℝ, K.IsRipsHyperbolicWith δ
  /-- There are finitely many orbits of edges. -/
  exists_finite_forall_exists_map_smul_mem :
    ∃ E : Set (Sym2 V), E.Finite ∧ ∀ e ∈ K.edgeSet, ∃ g : G, e.map (g • ·) ∈ E
  /-- Stabilizers of edges are finite. -/
  finite_setOf_map_smul_eq : ∀ e ∈ K.edgeSet, {g : G | e.map (g • ·) = e}.Finite

namespace IsRelativelyHyperbolicGraphAction

variable {K : SimpleGraph V} {L : SimpleGraph W}

/-- The group preserves and reflects adjacency. -/
theorem adj_smul_iff (h : IsRelativelyHyperbolicGraphAction G K) (g : G) {v w : V} :
    K.Adj (g • v) (g • w) ↔ K.Adj v w :=
  ⟨fun hvw ↦ by simpa using h.adj_smul g⁻¹ hvw, fun hvw ↦ h.adj_smul g hvw⟩

/-- Distances in the vertex set are Gromov hyperbolic: if `f` is a surjection of the vertex set onto
a pseudometric space that carries the graph distance to the distance, then the space is Gromov
hyperbolic. -/
theorem isGromovHyperbolic (h : IsRelativelyHyperbolicGraphAction G K) {X : Type*}
    [PseudoMetricSpace X] {f : V → X} (hf : ∀ v w, dist (f v) (f w) = K.dist v w)
    (hsurj : Surjective f) : Metric.IsGromovHyperbolic X :=
  (SimpleGraph.isGromovHyperbolic_iff_exists_isRipsHyperbolicWith hf hsurj).2
    h.exists_isRipsHyperbolicWith

/-- There are finitely many orbits of vertices. -/
theorem exists_finite_forall_exists_smul_mem (h : IsRelativelyHyperbolicGraphAction G K) :
    ∃ A : Set V, A.Finite ∧ ∀ v : V, ∃ g : G, g • v ∈ A := by
  obtain hV | hV := subsingleton_or_nontrivial V
  · exact ⟨univ, toFinite _, fun v ↦ ⟨1, mem_univ _⟩⟩
  -- Every vertex is an end of an edge, so the ends of representatives of the edges suffice.
  obtain ⟨E, hE, hEK⟩ := h.exists_finite_forall_exists_map_smul_mem
  refine ⟨⋃ e ∈ E, (e : Set V), hE.biUnion fun e _ ↦ ?_, fun v ↦ ?_⟩
  · induction e with | _ a b => simp
  · obtain ⟨w, hw⟩ := h.connected.preconnected.exists_adj_of_nontrivial v
    obtain ⟨g, hg⟩ := hEK s(v, w) hw
    exact ⟨g, mem_biUnion hg (by simp)⟩

/-- The conditions are carried over by graph isomorphisms that are equivariant along a surjective
homomorphism of the acting groups. For example, they pass to the action of a quotient of `G` through
which the action of `G` factors. -/
theorem map (h : IsRelativelyHyperbolicGraphAction G K) (φ : G →* H) (hφ : Surjective φ)
    (e : K ≃g L) (he : ∀ (g : G) (v : V), e (g • v) = φ g • e v) :
    IsRelativelyHyperbolicGraphAction H L := by
  have hmap (g : G) (s : Sym2 V) : (s.map e).map (φ g • ·) = (s.map (g • ·)).map e := by
    induction s with | _ a b => simp [he]
  have hedge : ∀ s ∈ L.edgeSet, ∃ t ∈ K.edgeSet, t.map e = s := fun s hs ↦ by
    obtain ⟨t, ht⟩ := e.mapEdgeSet.surjective ⟨s, hs⟩
    exact ⟨t, t.property, congrArg Subtype.val ht⟩
  refine ⟨hφ.forall.2 fun g ↦ e.surjective.forall.2 fun v ↦ e.surjective.forall.2
    fun w ↦ ?_, e.connected_iff.1 h.connected, e.isFine_iff.1 h.isFine,
    h.exists_isRipsHyperbolicWith.imp fun _ ↦ e.isRipsHyperbolicWith_iff.1, ?_, fun s hs ↦ ?_⟩
  · rw [← he, ← he, e.map_adj_iff, e.map_adj_iff]
    exact fun hvw ↦ h.adj_smul g hvw
  · obtain ⟨E, hE, hEK⟩ := h.exists_finite_forall_exists_map_smul_mem
    refine ⟨Sym2.map e '' E, hE.image _, fun s hs ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := hedge s hs
    obtain ⟨g, hg⟩ := hEK t ht
    exact ⟨φ g, hmap g t ▸ mem_image_of_mem _ hg⟩
  · obtain ⟨t, ht, rfl⟩ := hedge s hs
    refine ((h.finite_setOf_map_smul_eq t ht).image φ).subset ?_
    refine hφ.forall.2 fun g hg ↦ mem_image_of_mem _ ?_
    exact Sym2.map.injective e.injective ((hmap g t).symm.trans hg)

/-- The vertex set is small in every universe in which the group is small. -/
theorem small (h : IsRelativelyHyperbolicGraphAction G K) [Small.{w} G] : Small.{w} V := by
  obtain ⟨A, hA, hAV⟩ := h.exists_finite_forall_exists_smul_mem
  have := hA.to_subtype
  have := Countable.toSmall.{w} A
  -- There are at most as many vertices as pairs of a group element and a member of `A`.
  refine small_of_surjective (f := fun x : G × A ↦ x.1 • (x.2 : V)) fun v ↦ ?_
  obtain ⟨g, hg⟩ := hAV v
  exact ⟨(g⁻¹, ⟨_, hg⟩), inv_smul_smul g v⟩

end IsRelativelyHyperbolicGraphAction

end TauCeti

namespace Group

/-! ### Hyperbolicity relative to a set of subgroups -/

/-- A group `G` is *hyperbolic relative to* a set `ℋ` of subgroups if it acts on a connected, fine
and hyperbolic graph with finitely many orbits of edges and finite edge stabilizers, such that `ℋ`
is the set of infinite vertex stabilizers. The vertices of the graph are taken in the universe of
`G`. By `TauCeti.IsRelativelyHyperbolicGraphAction.isHyperbolicRelativeTo` this is no
restriction. -/
def IsHyperbolicRelativeTo (G : Type u) [Group G] (ℋ : Set (Subgroup G)) : Prop :=
  ∃ (V : Type u) (_ : MulAction G V) (K : SimpleGraph V),
    IsRelativelyHyperbolicGraphAction G K ∧ infiniteStabilizers G V = ℋ

variable {G : Type u} {H : Type v} [Group G] [Group H] {ℋ : Set (Subgroup G)}

/-- The defining characterization of relative hyperbolicity. -/
theorem isHyperbolicRelativeTo_iff : IsHyperbolicRelativeTo G ℋ ↔
    ∃ (V : Type u) (_ : MulAction G V) (K : SimpleGraph V),
      IsRelativelyHyperbolicGraphAction G K ∧ infiniteStabilizers G V = ℋ := Iff.rfl

/-- An action on a graph as in the definition, with vertices in any universe, makes the group
hyperbolic relative to the set of infinite vertex stabilizers. -/
theorem _root_.TauCeti.IsRelativelyHyperbolicGraphAction.isHyperbolicRelativeTo {V : Type w}
    [MulAction G V] {K : SimpleGraph V} (h : IsRelativelyHyperbolicGraphAction G K) :
    IsHyperbolicRelativeTo G (infiniteStabilizers G V) := by
  have := h.small
  refine ⟨Shrink.{u} V, inferInstance, K.map (equivShrink V).toEmbedding,
    h.map (.id G) surjective_id (.map (equivShrink V) K) (equivShrink_smul · ·), ?_⟩
  simpa using
    (MulEquiv.refl G).infiniteStabilizers_eq_image_map (equivShrink V) (equivShrink_smul · ·)

namespace IsHyperbolicRelativeTo

/-- The members of `ℋ` are infinite. -/
theorem infinite_of_mem (h : IsHyperbolicRelativeTo G ℋ) {P : Subgroup G} (hP : P ∈ ℋ) :
    Infinite P := by
  obtain ⟨V, _, K, -, rfl⟩ := h
  exact (mem_infiniteStabilizers_iff.1 hP).1

/-- If `G` is hyperbolic relative to `ℋ`, then `ℋ` is closed under conjugation. -/
theorem conj_smul_mem_iff (h : IsHyperbolicRelativeTo G ℋ) (g : G) {P : Subgroup G} :
    MulAut.conj g • P ∈ ℋ ↔ P ∈ ℋ := by
  obtain ⟨V, _, K, -, rfl⟩ := h
  exact conj_smul_mem_infiniteStabilizers_iff g

/-- If `G` is hyperbolic relative to `ℋ`, then `ℋ` consists of finitely many conjugacy classes. -/
theorem exists_finite_forall_exists_conj_smul_mem (h : IsHyperbolicRelativeTo G ℋ) :
    ∃ 𝒦 ⊆ ℋ, 𝒦.Finite ∧ ∀ P ∈ ℋ, ∃ g : G, MulAut.conj g • P ∈ 𝒦 := by
  obtain ⟨V, _, K, hK, rfl⟩ := h
  obtain ⟨A, hA, hAV⟩ := hK.exists_finite_forall_exists_smul_mem
  refine ⟨infiniteStabilizers G V ∩ stabilizer G '' A, inter_subset_left,
    (hA.image _).inter_of_right _, fun P hP ↦ ?_⟩
  obtain ⟨-, v, rfl⟩ := mem_infiniteStabilizers_iff.1 hP
  obtain ⟨g, hg⟩ := hAV v
  exact ⟨g, (conj_smul_mem_infiniteStabilizers_iff g).2 hP, g • v, hg,
    (conj_smul_stabilizer g v).symm⟩

/-- Relative hyperbolicity is transported along group isomorphisms. -/
theorem map (h : IsHyperbolicRelativeTo G ℋ) (φ : G ≃* H) :
    IsHyperbolicRelativeTo H (Subgroup.map (φ : G →* H) '' ℋ) := by
  obtain ⟨V, _, K, hK, rfl⟩ := h
  let _ : MulAction H V := .compHom V φ.symm.toMonoidHom
  have he (g : G) (v : V) : Equiv.refl V (g • v) = φ g • Equiv.refl V v := by
    simp [compHom_smul_def]
  rw [← φ.infiniteStabilizers_eq_image_map (.refl V) he]
  exact (hK.map (φ : G →* H) φ.surjective .refl he).isHyperbolicRelativeTo

end IsHyperbolicRelativeTo

/-- Relative hyperbolicity is invariant under group isomorphisms. -/
@[simp]
theorem _root_.MulEquiv.isHyperbolicRelativeTo_image_map_iff (φ : G ≃* H) :
    IsHyperbolicRelativeTo H (Subgroup.map (φ : G →* H) '' ℋ) ↔ IsHyperbolicRelativeTo G ℋ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map φ⟩
  simpa [image_image, Subgroup.map_map] using h.map φ.symm

/-! ### Hyperbolicity relative to a family of subgroups -/

variable {ι κ : Type*} {P Q : ι → Subgroup G}

/-- A group is *hyperbolic relative to a family* `P` of subgroups if the members of the family are
pairwise non-conjugate and the group is hyperbolic relative to the set of all their conjugates. So
the family lists one member of each conjugacy class of this set. -/
@[mk_iff]
structure IsHyperbolicRelativeToFamily (P : ι → Subgroup G) : Prop where
  /-- The members of the family are pairwise non-conjugate. -/
  pairwiseNotConj : PairwiseNotConj P
  /-- The group is hyperbolic relative to the set of all conjugates of the members. -/
  isHyperbolicRelativeTo : IsHyperbolicRelativeTo G (familyConjugates P)

/-- If `G` is hyperbolic relative to `ℋ`, then `ℋ` is the set of conjugates of a peripheral
family. -/
theorem IsHyperbolicRelativeTo.exists_familyConjugates_eq (h : IsHyperbolicRelativeTo G ℋ) :
    ∃ (ι : Type u) (P : ι → Subgroup G), IsHyperbolicRelativeToFamily P ∧
      familyConjugates P = ℋ := by
  obtain ⟨ι, P, hP, rfl⟩ := exists_pairwiseNotConj_and_familyConjugates_eq fun g _ hR ↦
    (h.conj_smul_mem_iff g).2 hR
  exact ⟨ι, P, ⟨hP, h⟩, rfl⟩

/-- Replacing the members of a family by conjugates does not change whether the group is hyperbolic
relative to it. -/
theorem isHyperbolicRelativeToFamily_congr (h : ∀ i, ∃ g : G, MulAut.conj g • P i = Q i) :
    IsHyperbolicRelativeToFamily P ↔ IsHyperbolicRelativeToFamily Q := by
  simp only [isHyperbolicRelativeToFamily_iff, pairwiseNotConj_congr h, familyConjugates_congr h]

/-- Hyperbolicity relative to a family does not depend on how the family is indexed. -/
@[simp]
theorem _root_.Equiv.isHyperbolicRelativeToFamily_comp_iff (e : κ ≃ ι) :
    IsHyperbolicRelativeToFamily (P ∘ e) ↔ IsHyperbolicRelativeToFamily P := by
  rw [isHyperbolicRelativeToFamily_iff, isHyperbolicRelativeToFamily_iff,
    e.surjective.familyConjugates_comp, e.pairwiseNotConj_comp_iff]

/-- Hyperbolicity relative to the empty family is hyperbolicity relative to the empty set. -/
@[simp]
theorem isHyperbolicRelativeToFamily_iff_of_isEmpty [IsEmpty ι] :
    IsHyperbolicRelativeToFamily P ↔ IsHyperbolicRelativeTo G ∅ :=
  ⟨fun h ↦ by simpa using h.isHyperbolicRelativeTo,
    fun h ↦ ⟨pairwiseNotConj_of_subsingleton P, by simpa⟩⟩

/-- Hyperbolicity relative to a family is invariant under group isomorphisms. -/
@[simp]
theorem _root_.MulEquiv.isHyperbolicRelativeToFamily_map_iff (φ : G ≃* H) :
    IsHyperbolicRelativeToFamily (fun i ↦ (P i).map (φ : G →* H)) ↔
      IsHyperbolicRelativeToFamily P := by
  rw [isHyperbolicRelativeToFamily_iff, isHyperbolicRelativeToFamily_iff,
    φ.pairwiseNotConj_map_iff, ← (φ : G →* H).image_map_familyConjugates φ.surjective,
    φ.isHyperbolicRelativeTo_image_map_iff]

namespace IsHyperbolicRelativeToFamily

/-- The members of a peripheral family are infinite. -/
theorem infinite_apply (h : IsHyperbolicRelativeToFamily P) (i : ι) : Infinite (P i) :=
  h.isHyperbolicRelativeTo.infinite_of_mem (apply_mem_familyConjugates P i)

/-- A peripheral family is finite. -/
theorem finite (h : IsHyperbolicRelativeToFamily P) : Finite ι := by
  obtain ⟨𝒦, -, h𝒦, hP⟩ := h.isHyperbolicRelativeTo.exists_finite_forall_exists_conj_smul_mem
  -- The members represent distinct conjugacy classes, each of which has a representative in `𝒦`.
  have : Finite (range fun i ↦
      (Quotient.mk'' (P i) : orbitRel.Quotient (ConjAct G) (Subgroup G))) := by
    refine ((h𝒦.image Quotient.mk'').subset (range_subset_iff.2 fun i ↦ ?_)).to_subtype
    obtain ⟨g, hg⟩ := hP _ (apply_mem_familyConjugates P i)
    rw [← Subgroup.toConjAct_smul_eq_mulAut_conj_smul] at hg
    exact ⟨_, hg, orbitRel.Quotient.quotient_smul_eq⟩
  exact .of_injective_finite_range (pairwiseNotConj_iff_injective_mk.1 h.pairwiseNotConj)

/-- Hyperbolicity relative to a family is transported along group isomorphisms. -/
theorem map (h : IsHyperbolicRelativeToFamily P) (φ : G ≃* H) :
    IsHyperbolicRelativeToFamily fun i ↦ (P i).map (φ : G →* H) :=
  φ.isHyperbolicRelativeToFamily_map_iff.2 h

end IsHyperbolicRelativeToFamily

/-! ### The two extreme cases -/

/-- **Hyperbolic groups are hyperbolic relative to the empty set.** -/
theorem IsHyperbolic.isHyperbolicRelativeTo_empty [h : IsHyperbolic G] :
    IsHyperbolicRelativeTo G ∅ := by
  classical
  -- The group acts on the Cayley graph of a finite generating set.
  obtain ⟨S, hS, hclosure, hδ⟩ := isHyperbolic_iff_exists_isRipsHyperbolicWith.1 h
  have hstab : infiniteStabilizers G G = ∅ := infiniteStabilizers_eq_empty_iff.2 fun g ↦ by
    rw [IsCancelSMul.stabilizer_eq_bot]
    infer_instance
  rw [← hstab]
  refine IsRelativelyHyperbolicGraphAction.isHyperbolicRelativeTo (K := .mulCayley S)
    ⟨fun g v w ↦ (SimpleGraph.mulCayley_adj_mul_iff_right ..).2,
      (connected_mulCayley_iff S).2 hclosure, ?_, hδ, ?_, fun e he ↦ ?_⟩
  · lift S to Finset G using hS
    let _ : (SimpleGraph.mulCayley (S : Set G)).LocallyFinite := fintypeNeighborSetMulCayley S
    exact SimpleGraph.isFine_of_locallyFinite _
  · -- Every edge is a translate of an edge joining `1` to a generator.
    refine ⟨(fun s ↦ s(1, s)) '' S, hS.image _, fun e he ↦ ?_⟩
    induction e with | _ a b =>
    obtain ⟨-, hab | hab⟩ := (SimpleGraph.mulCayley_adj ..).1 he
    · exact ⟨a⁻¹, _, hab, by simp⟩
    · exact ⟨b⁻¹, _, hab, by simp [Sym2.eq_swap]⟩
  · -- An element that fixes an edge stabilizes the finite set of its ends.
    have hfin : (e : Set G).Finite := by induction e with | _ a b => simp
    refine (stabilizer_finite ⟨_, e.out_fst_mem⟩ hfin).subset fun g hg ↦ ?_
    rw [SetLike.mem_coe, mem_stabilizer_iff, ← image_smul, ← Sym2.coe_map]
    exact congrArg _ hg

/-- **An infinite group is hyperbolic relative to itself**, and a finite one is not. -/
@[simp]
theorem isHyperbolicRelativeTo_singleton_top_iff :
    IsHyperbolicRelativeTo G {⊤} ↔ Infinite G := by
  have htop : Infinite (⊤ : Subgroup G) ↔ Infinite G := Subgroup.topEquiv.toEquiv.infinite_iff
  refine ⟨fun h ↦ htop.1 (h.infinite_of_mem rfl), fun hG ↦ ?_⟩
  -- The group acts on the graph with one vertex and no edges.
  have hstab : infiniteStabilizers G PUnit.{1} = {⊤} := by
    have (x : PUnit.{1}) : stabilizer G x = ⊤ := eq_top_iff.2 fun _ _ ↦ rfl
    ext P
    simp only [mem_infiniteStabilizers_iff, this, exists_const, mem_singleton_iff, eq_comm (b := P)]
    exact ⟨And.right, fun h ↦ ⟨h ▸ htop.2 hG, h⟩⟩
  rw [← hstab]
  have hbot : (⊥ : SimpleGraph PUnit.{1}).IsAcyclic := SimpleGraph.isAcyclic_bot
  exact IsRelativelyHyperbolicGraphAction.isHyperbolicRelativeTo (K := ⊥)
    ⟨fun _ _ _ h ↦ h.elim, .of_subsingleton, hbot.isFine, ⟨0, hbot.isRipsHyperbolicWith_zero⟩,
      ⟨∅, finite_empty, by simp⟩, by simp⟩

end Group
