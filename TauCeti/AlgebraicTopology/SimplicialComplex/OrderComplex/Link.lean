/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic

/-!
# Vertex links of order complexes

The strict lower and upper intervals give the actual tagged join decomposition.
Only faces are finite: the ambient partial order can be arbitrary.
Kozlov, Combinatorial Algebraic Topology, Theorem 13.12 proof, p.233.
Proof development aided by Muse Spark and Codex.
-/

public section

open Finset

namespace TauCeti.AbstractSimplicialComplex

section Preorder

variable {P : Type*} [Preorder P]

/-- Restricting a chain to a predicate retains an augmented chain face. -/
theorem subtype_orderComplex_or_empty (s : Finset P)
    (hs : s ∈ (orderComplex P).toPreAbstractSimplicialComplex)
    (r : P → Prop) [DecidablePred r] :
    s.subtype r = ∅ ∨ s.subtype r ∈
      (orderComplex {q : P // r q}).toPreAbstractSimplicialComplex := by
  classical
  by_cases hn : s.subtype r = ∅
  · exact Or.inl hn
  · apply Or.inr
    change s.subtype r ∈ orderComplex {q : P // r q}
    apply mem_orderComplex_iff'.mpr
    refine ⟨Finset.ne_empty_iff_nonempty.mp hn, ?_⟩
    intro a ha b hb
    exact le_or_le_of_mem_orderComplex hs
      (Finset.mem_subtype.mp ha) (Finset.mem_subtype.mp hb)

/-- Forget both the strict-interval witness and its lower or upper tag. -/
def intervalVertex (p : P) : {q : P // q < p} ⊕ {q : P // p < q} → P :=
  Sum.elim Subtype.val Subtype.val

/-- A lower interval vertex maps to its original value. -/
@[simp]
theorem intervalVertex_inl (p : P) (q : {q : P // q < p}) :
    intervalVertex p (Sum.inl q) = q.val := by simp [intervalVertex]

/-- An upper interval vertex maps to its original value. -/
@[simp]
theorem intervalVertex_inr (p : P) (q : {q : P // p < q}) :
    intervalVertex p (Sum.inr q) = q.val := by simp [intervalVertex]

/-- The strict lower and upper intervals have disjoint, injective images in the poset. -/
theorem intervalVertex_injective (p : P) : Function.Injective (intervalVertex p) := by
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact False.elim ((ne_of_lt (lt_trans a.property b.property)) h)
  · exact False.elim ((ne_of_lt (lt_trans b.property a.property)) h.symm)
  · exact congrArg Sum.inr (Subtype.ext h)

/-- No strict-interval vertex is the distinguished vertex. -/
theorem intervalVertex_ne (p : P) (q : {q : P // q < p} ⊕ {q : P // p < q}) :
    intervalVertex p q ≠ p := by
  cases q with
  | inl q => exact ne_of_lt q.property
  | inr q => exact ne_of_gt q.property

/-- A tagged interval vertex is comparable with the distinguished vertex. -/
theorem intervalVertex_comparable (p : P)
    (q : {q : P // q < p} ⊕ {q : P // p < q}) :
    intervalVertex p q ≤ p ∨ p ≤ intervalVertex p q := by
  cases q with
  | inl q => exact Or.inl q.property.le
  | inr q => exact Or.inr q.property.le

/-- Within a join face, the actual interval images are pairwise comparable. -/
theorem intervalVertex_pairwise (p : P)
    {s : Finset ({q : P // q < p} ⊕ {q : P // p < q})}
    (hs : s ∈ _root_.PreAbstractSimplicialComplex.join
      (orderComplex {q : P // q < p}).toPreAbstractSimplicialComplex
      (orderComplex {q : P // p < q}).toPreAbstractSimplicialComplex)
    {x y} (hx : x ∈ s) (hy : y ∈ s) :
    intervalVertex p x ≤ intervalVertex p y ∨ intervalVertex p y ≤ intervalVertex p x := by
  obtain ⟨_, hl, hu⟩ := _root_.PreAbstractSimplicialComplex.mem_join_iff.mp hs
  rcases x with x | x <;> rcases y with y | y
  · have hx' : x ∈ s.toLeft := by simpa using hx
    have hy' : y ∈ s.toLeft := by simpa using hy
    have hh := hl.resolve_left (fun h => by simp [h] at hx')
    exact le_or_le_of_mem_orderComplex hh hx' hy'
  · exact Or.inl (lt_trans x.property y.property).le
  · exact Or.inr (lt_trans y.property x.property).le
  · have hx' : x ∈ s.toRight := by simpa using hx
    have hy' : y ∈ s.toRight := by simpa using hy
    have hh := hu.resolve_left (fun h => by simp [h] at hx')
    exact le_or_le_of_mem_orderComplex hh hx' hy'

variable [DecidableEq P]

/-- Mapping a tagged interval join face gives an actual vertex-link face. -/
theorem intervalImage_mem_link (p : P)
    {s : Finset ({q : P // q < p} ⊕ {q : P // p < q})}
    (hs : s ∈ _root_.PreAbstractSimplicialComplex.join
      (orderComplex {q : P // q < p}).toPreAbstractSimplicialComplex
      (orderComplex {q : P // p < q}).toPreAbstractSimplicialComplex) :
    s.image (intervalVertex p) ∈ _root_.PreAbstractSimplicialComplex.link
      (orderComplex P).toPreAbstractSimplicialComplex {p} := by
  classical
  refine _root_.PreAbstractSimplicialComplex.mem_link_nonempty.mpr
    ⟨(_root_.PreAbstractSimplicialComplex.mem_join_iff.mp hs).1.image _, ?_, ?_⟩
  · apply Finset.disjoint_singleton_right.mpr
    rintro hp
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hp
    exact intervalVertex_ne p q hq
  · change s.image (intervalVertex p) ∪ {p} ∈ orderComplex P
    apply mem_orderComplex_iff'.mpr
    refine ⟨by simp, ?_⟩
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact intervalVertex_pairwise p hs ha hb
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      simpa only [Finset.mem_singleton.mp hy] using intervalVertex_comparable p a
    · obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy
      simpa only [Finset.mem_singleton.mp hx] using (intervalVertex_comparable p b).symm
    · exact Or.inl (le_of_eq ((Finset.mem_singleton.mp hx).trans
        (Finset.mem_singleton.mp hy).symm))

/-- Split a finite face into its actual strict lower and upper vertices. -/
noncomputable def intervalSplit (p : P) (s : Finset P) :
    Finset ({q : P // q < p} ⊕ {q : P // p < q}) := by
  classical
  exact (s.subtype (· < p)).disjSum (s.subtype (p < ·))

end Preorder

variable {P : Type*} [PartialOrder P] [DecidableEq P]

/-- Every vertex in a link face lies in one of the two strict intervals. -/
theorem lt_or_gt_of_mem_vertexLink (p : P) {s : Finset P}
    (hs : s ∈ _root_.PreAbstractSimplicialComplex.link
      (orderComplex P).toPreAbstractSimplicialComplex {p}) {q : P} (hq : q ∈ s) :
    q < p ∨ p < q := by
  classical
  obtain ⟨_, hd, hc⟩ := _root_.PreAbstractSimplicialComplex.mem_link_nonempty.mp hs
  have hne : q ≠ p := by
    intro h
    exact Finset.disjoint_left.mp hd hq (by simp [h])
  have hh := le_or_le_of_mem_orderComplex hc
    (Finset.mem_union_left _ hq) (by simp : p ∈ s ∪ {p})
  exact hh.imp (lt_of_le_of_ne · hne) (lt_of_le_of_ne · hne.symm)

/-- The tagged strict-interval split recovers exactly the original link face. -/
theorem image_intervalSplit (p : P) {s : Finset P}
    (hs : s ∈ _root_.PreAbstractSimplicialComplex.link
      (orderComplex P).toPreAbstractSimplicialComplex {p}) :
    (intervalSplit p s).image (intervalVertex p) = s := by
  classical
  ext q
  constructor
  · rintro hq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    rcases a with a | a <;> simpa [intervalSplit, intervalVertex] using ha
  · intro hq
    rcases lt_or_gt_of_mem_vertexLink p hs hq with h | h
    · exact Finset.mem_image.mpr ⟨Sum.inl ⟨q, h⟩, by simp [intervalSplit, hq], rfl⟩
    · exact Finset.mem_image.mpr ⟨Sum.inr ⟨q, h⟩, by simp [intervalSplit, hq], rfl⟩

/-- The actual split of any link face belongs to the augmented interval join. -/
theorem intervalSplit_mem_join (p : P) {s : Finset P}
    (hs : s ∈ _root_.PreAbstractSimplicialComplex.link
      (orderComplex P).toPreAbstractSimplicialComplex {p}) :
    intervalSplit p s ∈ _root_.PreAbstractSimplicialComplex.join
      (orderComplex {q : P // q < p}).toPreAbstractSimplicialComplex
      (orderComplex {q : P // p < q}).toPreAbstractSimplicialComplex := by
  classical
  have hface := _root_.PreAbstractSimplicialComplex.link_le hs
  have heq := image_intervalSplit p hs
  apply _root_.PreAbstractSimplicialComplex.mem_join_iff.mpr
  refine ⟨Finset.Nonempty.of_image (heq.symm ▸
    (_root_.PreAbstractSimplicialComplex.mem_link_nonempty.mp hs).1), ?_, ?_⟩
  · simpa only [intervalSplit, Finset.toLeft_disjSum] using
      subtype_orderComplex_or_empty s hface (· < p)
  · simpa only [intervalSplit, Finset.toRight_disjSum] using
      subtype_orderComplex_or_empty s hface (p < ·)

/-- A vertex link is literally the image of the join of its two strict interval complexes. -/
theorem map_join_intervals_eq_link (p : P) :
    (_root_.PreAbstractSimplicialComplex.join
      (orderComplex {q : P // q < p}).toPreAbstractSimplicialComplex
      (orderComplex {q : P // p < q}).toPreAbstractSimplicialComplex).map (intervalVertex p) =
      _root_.PreAbstractSimplicialComplex.link (orderComplex P).toPreAbstractSimplicialComplex
        {p} := by
  classical
  apply _root_.SetLike.ext
  intro s
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact intervalImage_mem_link p ht
  · intro hs
    exact _root_.PreAbstractSimplicialComplex.mem_map_iff.mpr
      ⟨intervalSplit p s, intervalSplit_mem_join p hs, image_intervalSplit p hs⟩

end TauCeti.AbstractSimplicialComplex
