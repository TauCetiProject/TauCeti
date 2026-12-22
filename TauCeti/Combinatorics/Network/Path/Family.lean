/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import TauCeti.Combinatorics.Network.Walk

/-!
# Families of directed paths

This file develops two operations on indexed families of directed walks. Memberwise
`ArrowWalk.extractPath` preserves arrow-disjointness, vertex-disjointness and internal
disjointness. Memberwise composition preserves arrow-disjointness when corresponding distinct
members of the two families are compatible. We also prove weak duality by counting the walks
that meet each vertex of a separator. The separator's weight bounds the size of any
vertex-capacitated packing. Requiring at most one walk through each nonterminal is equivalent
to pairwise internal disjointness.

Subfamilies need no special API: restriction along an injective map is the general theorem
`Pairwise.comp_of_injective`. Trimming families between terminal sets is developed in
`TauCeti.Combinatorics.Network.Path.Trimming`.

## Main results

* `TauCeti.ArrowWalk.pairwise_disjoint_arrows_extractPath` and
  `TauCeti.ArrowWalk.pairwise_internallyDisjoint_extractPath`: extraction preserves disjointness.
* `TauCeti.ArrowWalk.pairwise_disjoint_arrows_comp`: compatible arrow-disjoint families may be
  composed memberwise.
* `TauCeti.card_le_sum_of_not_reachableAvoiding`: counting visits bounds the size of a
  vertex-capacitated packing by the weight of any vertex separator.
* `TauCeti.pairwise_internallyDisjoint_iff_card_filter_le_one`: unit vertex capacity is
  equivalent to pairwise internal disjointness.
* `TauCeti.card_le_card_of_not_reachableAvoiding`: weak duality for families of walks pairwise
  sharing no vertex other than `s` and `t`.
-/

public section

open Function

namespace TauCeti

universe u v w

variable {V : Type u} {Q : V → V → Type v}
variable {s t x s' t' x' : V}

namespace ArrowWalk

/-- Extracting paths from two arrow-disjoint walks preserves arrow-disjointness. -/
theorem disjoint_arrows_extractPath {p : ArrowWalk Q s t} {q : ArrowWalk Q s' t'}
    (h : p.arrows.Disjoint q.arrows) : p.extractPath.arrows.Disjoint q.extractPath.arrows := by
  rw [List.disjoint_left] at h ⊢
  exact fun _ hp hq ↦ h (p.arrows_extractPath_subset hp) (q.arrows_extractPath_subset hq)

/-- Extracting paths from two vertex-disjoint walks preserves vertex-disjointness. -/
theorem disjoint_vertices_extractPath {p : ArrowWalk Q s t} {q : ArrowWalk Q s' t'}
    (h : p.vertices.Disjoint q.vertices) :
    p.extractPath.vertices.Disjoint q.extractPath.vertices := by
  rw [List.disjoint_left] at h ⊢
  exact fun _ hp hq ↦ h (p.vertices_extractPath_subset hp) (q.vertices_extractPath_subset hq)

/-- Extracting paths from two internally disjoint walks preserves internal disjointness. -/
theorem InternallyDisjoint.extractPath {p q : ArrowWalk Q s t} (h : p.InternallyDisjoint q) :
    p.extractPath.InternallyDisjoint q.extractPath := by
  rw [internallyDisjoint_def] at h ⊢
  exact fun a ha hb ↦ h a (p.vertices_extractPath_subset ha)
    (q.vertices_extractPath_subset hb)

/-- Extracting paths memberwise preserves pairwise arrow-disjointness. -/
theorem pairwise_disjoint_arrows_extractPath {ι : Type w} {a b : ι → V}
    {P : ∀ i, ArrowWalk Q (a i) (b i)}
    (h : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) :
    Pairwise fun i j ↦ (P i).extractPath.arrows.Disjoint (P j).extractPath.arrows :=
  fun _ _ hij ↦ disjoint_arrows_extractPath (h hij)

/-- Extracting paths memberwise preserves pairwise vertex-disjointness. -/
theorem pairwise_disjoint_vertices_extractPath {ι : Type w} {a b : ι → V}
    {P : ∀ i, ArrowWalk Q (a i) (b i)}
    (h : Pairwise fun i j ↦ (P i).vertices.Disjoint (P j).vertices) :
    Pairwise fun i j ↦ (P i).extractPath.vertices.Disjoint (P j).extractPath.vertices :=
  fun _ _ hij ↦ disjoint_vertices_extractPath (h hij)

/-- Extracting paths memberwise preserves pairwise internal disjointness. -/
theorem pairwise_internallyDisjoint_extractPath {ι : Type w} {P : ι → ArrowWalk Q s t}
    (h : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    Pairwise fun i j ↦ (P i).extractPath.InternallyDisjoint (P j).extractPath :=
  fun _ _ hij ↦ InternallyDisjoint.extractPath (h hij)

/-- Extracting an arrow-disjoint family between distinct endpoints leaves its members distinct. -/
theorem injective_extractPath_of_pairwise_disjoint_arrows (hst : s ≠ t) {ι : Type w}
    {P : ι → ArrowWalk Q s t}
    (h : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) :
    Injective fun i ↦ (P i).extractPath :=
  injective_of_pairwise_disjoint_arrows hst (pairwise_disjoint_arrows_extractPath h)

/-- Extracting an internally disjoint family between distinct nonadjacent endpoints leaves its
members distinct. -/
theorem injective_extractPath_of_pairwise_internallyDisjoint (hst : s ≠ t)
    (hadj : IsEmpty (Q s t)) {ι : Type w} {P : ι → ArrowWalk Q s t}
    (h : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    Injective fun i ↦ (P i).extractPath :=
  injective_of_pairwise_internallyDisjoint (pairwise_internallyDisjoint_extractPath h)
    fun i ↦ (P i).extractPath.exists_mem_vertices_ne_ne hst hadj

/-- Two composed directed walks are arrow-disjoint exactly when every constituent on the left is
arrow-disjoint from every constituent on the right. -/
theorem disjoint_arrows_comp_iff (p : ArrowWalk Q s t) (q : ArrowWalk Q t x)
    (r : ArrowWalk Q s' t') (r' : ArrowWalk Q t' x') :
    (p.comp q).arrows.Disjoint (r.comp r').arrows ↔
      (p.arrows.Disjoint r.arrows ∧ p.arrows.Disjoint r'.arrows) ∧
        q.arrows.Disjoint r.arrows ∧ q.arrows.Disjoint r'.arrows := by
  simp only [arrows_comp, List.disjoint_append_left, List.disjoint_append_right]
  tauto

/-- Memberwise composition preserves pairwise arrow-disjointness when each family is pairwise
arrow-disjoint and distinct corresponding members of the two families are cross-disjoint. -/
theorem pairwise_disjoint_arrows_comp {ι : Type w} {a m b : ι → V}
    {P : ∀ i, ArrowWalk Q (a i) (m i)} {R : ∀ i, ArrowWalk Q (m i) (b i)}
    (hP : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows)
    (hR : Pairwise fun i j ↦ (R i).arrows.Disjoint (R j).arrows)
    (hPR : Pairwise fun i j ↦ (P i).arrows.Disjoint (R j).arrows) :
    Pairwise fun i j ↦ ((P i).comp (R i)).arrows.Disjoint
      ((P j).comp (R j)).arrows := by
  intro i j hij
  rw [disjoint_arrows_comp_iff]
  exact ⟨⟨hP hij, hPR hij⟩, (hPR hij.symm).symm, hR hij⟩

end ArrowWalk

open Finset

/-! ### Weak duality -/

/-- **Weak duality for vertex-capacitated packings.** A family of `s`–`t` walks in which every
vertex `v` other than `s` and `t` lies on at most `c v` members has at most `∑ v ∈ X, c v`
members, for every set `X` of vertices avoiding `s` and `t` whose deletion leaves `t` unreachable
from `s`. -/
theorem card_le_sum_of_not_reachableAvoiding [DecidableEq V] {ι : Type*} [Fintype ι]
    {P : ι → ArrowWalk Q s t} {c : V → ℕ}
    (hP : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v) {X : Finset V} (hs : s ∉ X)
    (ht : t ∉ X) (hX : ¬ReachableAvoiding Q (X : Set V) s t) :
    Fintype.card ι ≤ ∑ v ∈ X, c v := by
  have h (i : ι) : ∃ v ∈ (P i).vertices, v ∈ X := by
    by_contra! h
    exact hX (reachableAvoiding_def.2 ⟨P i, fun v hv hvX ↦ h v hv hvX⟩)
  choose g hg hgX using h
  rw [← card_univ, card_eq_sum_card_fiberwise fun i _ ↦ hgX i]
  refine sum_le_sum fun v hv ↦ (card_le_card fun i hi ↦ ?_).trans
    (hP v (ne_of_mem_of_not_mem hv hs) (ne_of_mem_of_not_mem hv ht))
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact hi ▸ hg i

/-- The unit vertex capacity constraint is exactly pairwise internal disjointness. -/
theorem pairwise_internallyDisjoint_iff_card_filter_le_one [DecidableEq V] {ι : Type*}
    [Fintype ι] {P : ι → ArrowWalk Q s t} :
    (Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ↔
      ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ 1 := by
  simp only [Pairwise, ArrowWalk.internallyDisjoint_def, card_le_one, mem_filter, mem_univ,
    true_and]
  grind

/-- **Weak duality for internally vertex-disjoint walks.** A family of `s`–`t` walks whose members
pairwise share no vertex other than `s` and `t` has at most `#X` members, for every set `X` of
vertices avoiding `s` and `t` whose deletion leaves `t` unreachable from `s`. -/
theorem card_le_card_of_not_reachableAvoiding {ι : Type*} [Fintype ι] {P : ι → ArrowWalk Q s t}
    (hP : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    {X : Finset V} (hs : s ∉ X) (ht : t ∉ X) (hX : ¬ReachableAvoiding Q (X : Set V) s t) :
    Fintype.card ι ≤ #X := by
  classical
  simpa using card_le_sum_of_not_reachableAvoiding (c := 1)
    (pairwise_internallyDisjoint_iff_card_filter_le_one.1 hP) hs ht hX

end TauCeti
