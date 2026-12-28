/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Perfect.MinimalImperfect

import TauCeti.Combinatorics.SimpleGraph.Connectivity.ArrowWalk
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Subgraph
import TauCeti.Combinatorics.SimpleGraph.Walk.Maps

/-!
# Paths and blocks of a 2-join

A 2-join partitions the vertices into two sides with just two complete bipartite graphs
between them. Each side has two attachment sets, one for each of these bipartite graphs.
An induced path joining the attachments on one side, with no further attachment in its
interior, forms a hole with any such path on the other side. In a Berge graph this fixes
a common parity for all these paths as soon as both sides have one.

A block keeps one side and replaces the other by a shortest path between its attachments,
or by two representatives when there is no such path. The parity argument also works
inside a single Berge block, as needed when deducing perfection from perfection of the
blocks. If a block spans a minimal imperfect graph and the replaced side has at least
three vertices, the graph is an odd cycle.

A 2-join is proper if every component of each side meets both of its attachment sets
and any side that is an induced path between singleton attachment sets has odd length
at least three. We show that each side of a proper 2-join has at least three vertices.

## References

* G. Cornuéjols, *The strong perfect graph conjecture*, ICM 2002, vol. III, §3,
  Definition 3.1 and the proofs of Theorem 3.2 and Corollary 3.3.
* M. Chudnovsky, N. Robertson, P. Seymour and R. Thomas, *The strong perfect graph
  theorem*, Annals of Mathematics 164 (2006), p. 53, for proper 2-joins.
-/

public section

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {X Y S : Set V} {a b c d x y : V}

/-- The two disjoint nonempty sets of attachments on a side of a 2-join. -/
@[ext]
structure Set.TwoJoinSide (X : Set V) where
  /-- The first attachment set. -/
  A : Set V
  /-- The second attachment set. -/
  B : Set V
  /-- First attachments lie on this side. -/
  A_subset : A ⊆ X
  /-- Second attachments lie on this side. -/
  B_subset : B ⊆ X
  /-- The first attachment set is nonempty. -/
  A_nonempty : A.Nonempty
  /-- The second attachment set is nonempty. -/
  B_nonempty : B.Nonempty
  /-- No vertex is an attachment of both kinds. -/
  disjoint : Disjoint A B

/-- A 2-join with sides `X` and `Y`. The order of the attachment sets on the two sides
specifies which pairs are complete to one another. We omit the requirement in
Cornuéjols's Definition 3.1 that each side have at least three vertices. The spanning-block
corollary assumes `3 ≤ Y.encard` separately, and properness implies the bound on both sides. -/
@[ext]
structure SimpleGraph.TwoJoin (G : SimpleGraph V) (X Y : Set V) where
  /-- The attachments on the first side. -/
  left : X.TwoJoinSide
  /-- The attachments on the second side. -/
  right : Y.TwoJoinSide
  /-- The sides partition the vertices. -/
  isCompl : IsCompl X Y
  /-- Cross edges occur exactly between corresponding attachment sets. -/
  adj_iff : ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ Y →
    (G.Adj x y ↔ x ∈ left.A ∧ y ∈ right.A ∨ x ∈ left.B ∧ y ∈ right.B)

namespace Set.TwoJoinSide

variable {T : TwoJoinSide X} {p : G.Walk a b}

/-- An induced path within the side `X` from the first attachment set to the second,
meeting the attachment sets only at its ends. -/
structure IsAttachmentPath (T : TwoJoinSide X) (p : G.Walk a b) : Prop where
  /-- The first end is a first attachment. -/
  start_mem : a ∈ T.A
  /-- The last end is a second attachment. -/
  end_mem : b ∈ T.B
  /-- The path is induced. -/
  isInducedPath : p.IsInducedPath
  /-- Its internal vertices are on this side and are not attachments. -/
  interior_subset : p.interior ⊆ X \ (T.A ∪ T.B)

theorem IsAttachmentPath.ne (hp : T.IsAttachmentPath p) : a ≠ b :=
  T.disjoint.ne_of_mem hp.start_mem hp.end_mem

/-- All vertices of an attachment path belong to its side. -/
theorem IsAttachmentPath.mem (hp : T.IsAttachmentPath p) (hx : x ∈ p.support) : x ∈ X := by
  rcases Walk.mem_support_iff_eq_or_mem_interior.1 hx with rfl | rfl | hi
  · exact T.A_subset hp.start_mem
  · exact T.B_subset hp.end_mem
  · exact (hp.interior_subset hi).1

theorem IsAttachmentPath.eq_start (hp : T.IsAttachmentPath p) (hx : x ∈ p.support)
    (ha : x ∈ T.A) : x = a := by
  rcases Walk.mem_support_iff_eq_or_mem_interior.1 hx with rfl | rfl | hi
  · rfl
  · exact (Set.disjoint_left.1 T.disjoint ha hp.end_mem).elim
  · exact ((hp.interior_subset hi).2 (.inl ha)).elim

theorem IsAttachmentPath.eq_end (hp : T.IsAttachmentPath p) (hx : x ∈ p.support)
    (hb : x ∈ T.B) : x = b := by
  rcases Walk.mem_support_iff_eq_or_mem_interior.1 hx with rfl | rfl | hi
  · exact (Set.disjoint_left.1 T.disjoint hp.start_mem hb).elim
  · rfl
  · exact ((hp.interior_subset hi).2 (.inr hb)).elim

/-- Some component of the side meets both attachment sets. -/
def HasWalk (T : TwoJoinSide X) (G : SimpleGraph V) : Prop :=
  ∃ a b : X, a.val ∈ T.A ∧ b.val ∈ T.B ∧ (G.induce X).Reachable a b

theorem hasWalk_def :
    T.HasWalk G ↔ ∃ a b : X, a.val ∈ T.A ∧ b.val ∈ T.B ∧ (G.induce X).Reachable a b :=
  Iff.rfl

/-- Equivalently, an ambient walk between the attachments stays on this side. -/
theorem hasWalk_iff :
    T.HasWalk G ↔ ∃ (a b : V) (p : G.Walk a b), a ∈ T.A ∧ b ∈ T.B ∧
      ∀ x ∈ p.support, x ∈ X := by
  constructor
  · rintro ⟨a, b, ha, hb, hr⟩
    obtain ⟨p, h⟩ := reachable_induce_iff.1 hr
    exact ⟨_, _, p, ha, hb, h⟩
  · rintro ⟨a, b, p, ha, hb, h⟩
    exact ⟨⟨a, T.A_subset ha⟩, ⟨b, T.B_subset hb⟩, ha, hb, reachable_induce_iff.2 ⟨p, h⟩⟩

theorem IsAttachmentPath.hasWalk (hp : T.IsAttachmentPath p) : T.HasWalk G :=
  hasWalk_iff.2 ⟨_, _, p, hp.start_mem, hp.end_mem, fun _ ↦ hp.mem⟩

/-- A marker path has least length among all walks on this side between the attachments,
allowing both ends to vary. -/
structure IsMarkerPath (T : TwoJoinSide X) (p : G.Walk a b) : Prop
    extends T.IsAttachmentPath p where
  /-- Shortest among all walks between the attachment sets on this side. -/
  shortest : ∀ ⦃c d⦄, c ∈ T.A → d ∈ T.B → ∀ q : G.Walk c d,
    (∀ x ∈ q.support, x ∈ X) → p.length ≤ q.length

/-- A walk is a marker path if and only if it is a shortest walk from `T.A` to `T.B`
within `X`. Such a walk is induced and has no internal attachments. -/
theorem isMarkerPath_iff :
    T.IsMarkerPath p ↔ a ∈ T.A ∧ b ∈ T.B ∧ (∀ x ∈ p.support, x ∈ X) ∧
      ∀ ⦃c d⦄, c ∈ T.A → d ∈ T.B → ∀ q : G.Walk c d,
        (∀ x ∈ q.support, x ∈ X) → p.length ≤ q.length := by
  classical
  refine ⟨fun h ↦ ⟨h.start_mem, h.end_mem, fun _ ↦ h.toIsAttachmentPath.mem, h.shortest⟩, ?_⟩
  rintro ⟨ha, hb, hs, hmin⟩
  refine ⟨⟨ha, hb, ?_, ?_⟩, hmin⟩
  · let q := p.induce X hs
    have he : q.length = (G.induce X).dist ⟨a, hs _ p.start_mem_support⟩
        ⟨b, hs _ p.end_mem_support⟩ := by
      refine le_antisymm ?_ (dist_le q)
      obtain ⟨r, hr⟩ := q.reachable.exists_walk_length_eq_dist
      rw [← hr]
      have h := hmin ha hb (r.map (Embedding.induce X).toHom) r.forall_mem_support_map_induce
      exact (Walk.length_induce hs).le.trans (h.trans_eq (r.length_map _))
    exact (Walk.isInducedPath_induce_iff hs).1
      ⟨q.isPath_of_length_eq_dist he, q.isChordless_of_length_eq_dist he⟩
  · intro z hz
    obtain ⟨hm, hza, hzb⟩ := Walk.mem_interior.1 hz
    refine ⟨hs z hm, ?_⟩
    rintro (hA | hB)
    · exact (p.length_dropUntil_lt_length hm hza).not_ge
        (hmin hA hb _ fun w hw ↦ hs w (p.support_dropUntil_subset_support hm hw))
    · exact (p.length_takeUntil_lt_length hm hzb).not_ge
        (hmin ha hB _ fun w hw ↦ hs w (p.support_takeUntil_subset_support hm hw))

/-- Whenever the attachments can be joined on this side, a marker path exists. -/
theorem HasWalk.exists_isMarkerPath (h : T.HasWalk G) :
    ∃ (a b : V) (p : G.Walk a b), T.IsMarkerPath p := by
  classical
  obtain ⟨a, b, p, ha, hb, hs⟩ := hasWalk_iff.1 h
  have hex : ∃ n, ∃ (c d : V) (q : G.Walk c d), c ∈ T.A ∧ d ∈ T.B ∧
      (∀ x ∈ q.support, x ∈ X) ∧ q.length = n := ⟨_, _, _, p, ha, hb, hs, rfl⟩
  obtain ⟨c, d, q, hc, hd, hq, he⟩ := Nat.find_spec hex
  refine ⟨_, _, q, isMarkerPath_iff.2 ⟨hc, hd, hq, ?_⟩⟩
  intro u v hu hv r hr
  exact he.le.trans (Nat.find_min' hex ⟨_, _, r, hu, hv, hr, rfl⟩)

end Set.TwoJoinSide

namespace SimpleGraph.TwoJoin

variable (J : TwoJoin G X Y) {p : G.Walk a b} {q : G.Walk c d}

/-- View the same 2-join from the other side. -/
def symm : TwoJoin G Y X where
  left := J.right
  right := J.left
  isCompl := J.isCompl.symm
  adj_iff _ hy _ hx := by rw [adj_comm, J.adj_iff hx hy]; tauto

@[simp] theorem symm_left : J.symm.left = J.right := (rfl)
@[simp] theorem symm_right : J.symm.right = J.left := (rfl)
@[simp] theorem symm_symm : J.symm.symm = J := (rfl)

/-- The first attachment sets are complete to each other. -/
theorem isCompleteBetween_A : G.IsCompleteBetween J.left.A J.right.A :=
  fun _ ha _ hc ↦ (J.adj_iff (J.left.A_subset ha) (J.right.A_subset hc)).2 (.inl ⟨ha, hc⟩)

/-- The second attachment sets are complete to each other. -/
theorem isCompleteBetween_B : G.IsCompleteBetween J.left.B J.right.B :=
  fun _ hb _ hd ↦ (J.adj_iff (J.left.B_subset hb) (J.right.B_subset hd)).2 (.inr ⟨hb, hd⟩)

/-- The only edges between attachment paths on opposite sides join corresponding ends. -/
theorem adj_iff_of_mem_support (hp : J.left.IsAttachmentPath p) (hq : J.right.IsAttachmentPath q)
    (hx : x ∈ p.support) (hy : y ∈ q.support) :
    G.Adj x y ↔ x = a ∧ y = c ∨ x = b ∧ y = d := by
  constructor
  · intro h
    rcases (J.adj_iff (hp.mem hx) (hq.mem hy)).1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl ⟨hp.eq_start hx h₁, hq.eq_start hy h₂⟩
    · exact .inr ⟨hp.eq_end hx h₁, hq.eq_end hy h₂⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact J.isCompleteBetween_A hp.start_mem hq.start_mem
    · exact J.isCompleteBetween_B hp.end_mem hq.end_mem

/-- Two attachment paths on opposite sides form a hole with the two cross edges. -/
theorem isHole (hp : J.left.IsAttachmentPath p) (hq : J.right.IsAttachmentPath q) :
    ((p.concat (J.isCompleteBetween_B hp.end_mem hq.end_mem)).append
      (q.reverse.concat (J.isCompleteBetween_A hp.start_mem hq.start_mem).symm)).IsHole := by
  have hd {u v} (hu : u ∈ p.support) (hv : v ∈ q.support) : u ≠ v :=
    J.isCompl.disjoint.ne_of_mem (hp.mem hu) (hq.mem hv)
  have ha := p.start_mem_support
  have hd' := q.end_mem_support
  -- Extend both attachment paths to run between a and d.
  have h₁ := hp.isInducedPath.concat (J.isCompleteBetween_B hp.end_mem hq.end_mem)
    (fun h ↦ hd h hd' rfl) (by
      intro z hz hne h
      exact ((J.adj_iff_of_mem_support hp hq hz hd').1 h).elim
        (fun e ↦ hq.ne e.2.symm) (fun e ↦ hne e.1))
  have h₂ := hq.isInducedPath.reverse.concat
    (J.isCompleteBetween_A hp.start_mem hq.start_mem).symm
    (fun h ↦ hd ha (by simpa using h) rfl) (by
      intro z hz hne h
      have hz' : z ∈ q.support := by simpa using hz
      exact ((J.adj_iff_of_mem_support hp hq ha hz').1 h.symm).elim
        (fun e ↦ hne e.2) (fun e ↦ hp.ne e.1))
  have hna : ¬G.Adj a d := fun h ↦
    ((J.adj_iff_of_mem_support hp hq ha hd').1 h).elim
      (fun e ↦ hq.ne e.2.symm) (fun e ↦ hp.ne e.1)
  rw [← Walk.reverse_reverse (q.reverse.concat _)]
  apply h₁.isHole_append_reverse h₂.reverse (hd ha hd') hna
  · rw [Walk.internallyDisjoint_iff_disjoint_interior]
    apply Set.disjoint_left.2
    intro z hz hw
    simp only [Walk.interior_reverse, Walk.mem_interior, Walk.support_concat, Walk.support_reverse,
      List.mem_append, List.mem_singleton, List.mem_reverse] at hz hw
    exact hd (hz.1.resolve_right hz.2.2) (hw.1.resolve_right hw.2.2) rfl
  · intro z hz w hw
    simp only [Walk.interior_reverse, Walk.mem_interior, Walk.support_concat, Walk.support_reverse,
      List.mem_append, List.mem_singleton, List.mem_reverse] at hz hw
    rw [J.adj_iff_of_mem_support hp hq (hz.1.resolve_right hz.2.2) (hw.1.resolve_right hw.2.2)]
    exact fun h ↦ h.elim (fun e ↦ hz.2.1 e.1) (fun e ↦ hw.2.1 e.2)

/-- A block `S` for the left side consists of `X` together with the vertices of a marker
path on the right side. If no walk within `Y` joins its attachment sets, the block
consists of `X` together with one vertex from each of those sets. For blocks for the
right side use `J.symm.IsBlock`. -/
def IsBlock (S : Set V) : Prop :=
  (∃ (c d : V) (q : G.Walk c d), J.right.IsMarkerPath q ∧ S = X ∪ {z | z ∈ q.support}) ∨
    (¬J.right.HasWalk G ∧ ∃ c ∈ J.right.A, ∃ d ∈ J.right.B, S = X ∪ {c, d})

variable {J}

theorem isBlock_iff :
    J.IsBlock S ↔
      (∃ (c d : V) (q : G.Walk c d), J.right.IsMarkerPath q ∧
        S = X ∪ {z | z ∈ q.support}) ∨
        (¬J.right.HasWalk G ∧ ∃ c ∈ J.right.A, ∃ d ∈ J.right.B, S = X ∪ {c, d}) :=
  Iff.rfl

/-- A block contains the side it keeps. -/
theorem IsBlock.subset (h : J.IsBlock S) : X ⊆ S := by
  rcases h with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;> exact Set.subset_union_left

/-- When the opposite attachments can be joined, the block records a shortest such path. -/
theorem isBlock_iff_of_hasWalk (hw : J.right.HasWalk G) :
    J.IsBlock S ↔
    ∃ (c d : V) (q : G.Walk c d), J.right.IsMarkerPath q ∧ S = X ∪ {z | z ∈ q.support} :=
  isBlock_iff.trans (or_iff_left fun h ↦ h.1 hw)

/-- When no walk joins the opposite attachments, any pair of representatives suffices. -/
theorem isBlock_iff_of_not_hasWalk (hw : ¬J.right.HasWalk G) :
    J.IsBlock S ↔ ∃ c ∈ J.right.A, ∃ d ∈ J.right.B, S = X ∪ {c, d} := by
  rw [isBlock_iff, and_iff_right hw, or_iff_right]
  rintro ⟨_, _, _, hq, _⟩
  exact hw hq.toIsAttachmentPath.hasWalk

/-- Every 2-join has a block for the left side. -/
theorem exists_isBlock (J : TwoJoin G X Y) : ∃ S, J.IsBlock S := by
  by_cases h : J.right.HasWalk G
  · obtain ⟨c, d, q, hq⟩ := h.exists_isMarkerPath
    exact ⟨_, (isBlock_iff_of_hasWalk h).2 ⟨_, _, q, hq, rfl⟩⟩
  · obtain ⟨c, hc⟩ := J.right.A_nonempty
    obtain ⟨d, hd⟩ := J.right.B_nonempty
    exact ⟨_, (isBlock_iff_of_not_hasWalk h).2 ⟨c, hc, d, hd, rfl⟩⟩

variable (J)

/-- If `G.induce S` is Berge and `S` contains the vertices of attachment paths `p` and `q`
on opposite sides of a 2-join, then their lengths have the same parity.
In particular this holds inside a Berge block containing the opposite marker path. -/
theorem even_length_iff_of_induce (hp : J.left.IsAttachmentPath p) (hq : J.right.IsAttachmentPath q)
    (hS : (G.induce S).IsBerge) (h₁ : ∀ z ∈ p.support, z ∈ S)
    (h₂ : ∀ z ∈ q.support, z ∈ S) :
    Even p.length ↔ Even q.length := by
  have hh := J.isHole hp hq
  have hs : ∀ z ∈
      ((p.concat (J.isCompleteBetween_B hp.end_mem hq.end_mem)).append
        (q.reverse.concat (J.isCompleteBetween_A hp.start_mem hq.start_mem).symm)).support,
      z ∈ S := by
    simp only [Walk.mem_support_append_iff, Walk.support_concat, Walk.support_reverse,
      List.mem_append, List.mem_reverse, List.mem_singleton]
    rintro z ((hz | rfl) | (hz | rfl))
    exacts [h₁ z hz, h₂ _ q.end_mem_support, h₂ z hz, h₁ _ p.start_mem_support]
  have he := hS.even_length_of_isHole ((Walk.isHole_induce_iff hs).2 hh)
  simpa only [Walk.length_induce, Walk.length_append, Walk.length_concat, Walk.length_reverse,
    Nat.even_add, Nat.even_add_one, not_iff_not] using he

/-- If both blocks are Berge, attachment paths on opposite sides have the same parity.
Neither path needs to be the chosen marker of its side. -/
theorem even_length_iff_of_isBerge_blocks {T : Set V} (J : TwoJoin G X Y)
    (hS : J.IsBlock S) (hT : J.symm.IsBlock T)
    (hs : (G.induce S).IsBerge) (ht : (G.induce T).IsBerge)
    {p : G.Walk a b} {q : G.Walk c d}
    (hp : J.left.IsAttachmentPath p) (hq : J.right.IsAttachmentPath q) :
    Even p.length ↔ Even q.length := by
  obtain ⟨_, _, r, hr, rfl⟩ := (isBlock_iff_of_hasWalk hq.hasWalk).mp hS
  rw [isBlock_iff_of_hasWalk (J := J.symm) (by rw [symm_right]; exact hp.hasWalk),
    symm_right] at hT
  obtain ⟨_, _, s, hs', rfl⟩ := hT
  have h₁ := J.even_length_iff_of_induce hp hr.toIsAttachmentPath hs
    (fun _ hz ↦ .inl (hp.mem hz)) (fun _ hz ↦ .inr hz)
  have h₂ := J.even_length_iff_of_induce hs'.toIsAttachmentPath hr.toIsAttachmentPath hs
    (fun _ hz ↦ .inl (hs'.toIsAttachmentPath.mem hz)) (fun _ hz ↦ .inr hz)
  have h₃ := J.even_length_iff_of_induce hs'.toIsAttachmentPath hq ht
    (fun _ hz ↦ .inr hz) (fun _ hz ↦ .inl (hq.mem hz))
  exact h₁.trans (h₂.symm.trans h₃)

/-- In a Berge graph, take an induced path within each side of a 2-join joining its two
attachment sets, with no attachments in its interior. The two paths have lengths of
the same parity. -/
theorem even_length_iff (hG : G.IsBerge)
    (hp : J.left.IsAttachmentPath p) (hq : J.right.IsAttachmentPath q) :
    Even p.length ↔ Even q.length :=
  J.even_length_iff_of_induce hp hq (hG.induce Set.univ) (by simp) (by simp)

/-- In a Berge graph, all attachment paths on one side have the same length parity if
the other side admits a walk between its attachments. Together with `TwoJoin.even_length_iff`
this compares any two attachment paths when both sides admit such walks. -/
theorem even_length_left_iff_of_hasWalk (hG : G.IsBerge) (hw : J.right.HasWalk G)
    (hp : J.left.IsAttachmentPath p) (hq : J.left.IsAttachmentPath q) :
    Even p.length ↔ Even q.length := by
  obtain ⟨_, _, r, hr⟩ := hw.exists_isMarkerPath
  exact (J.even_length_iff hG hp hr.toIsAttachmentPath).trans
    (J.even_length_iff hG hq hr.toIsAttachmentPath).symm

end SimpleGraph.TwoJoin

namespace Set.TwoJoinSide

variable {T : TwoJoinSide X} {p : G.Walk a b}

/-- Each component meets both attachment sets. If this side is itself an induced path
between singleton attachment sets, the path must have odd length at least three. -/
structure IsProper (T : TwoJoinSide X) (G : SimpleGraph V) : Prop where
  /-- Each vertex can reach an attachment of each kind within the side. -/
  reachable : ∀ x : X, (∃ a : X, a.val ∈ T.A ∧ (G.induce X).Reachable x a) ∧
    ∃ b : X, b.val ∈ T.B ∧ (G.induce X).Reachable x b
  /-- Exclude short and even path sides. -/
  odd_and_three_le_length_of_eq_singleton : ∀ ⦃a b⦄, T.A = {a} → T.B = {b} →
    ∀ p : G.Walk a b, p.IsInducedPath → {x | x ∈ p.support} = X → Odd p.length ∧ 3 ≤ p.length

/-- On a proper side the attachments can always be joined. -/
theorem IsProper.hasWalk (h : T.IsProper G) : T.HasWalk G := by
  obtain ⟨a, ha⟩ := T.A_nonempty
  obtain ⟨b, hb, hr⟩ := (h.reachable ⟨a, T.A_subset ha⟩).2
  exact ⟨_, b, ha, hb, hr⟩

/-- A spanning attachment path forces both attachment sets to be singletons. -/
theorem IsAttachmentPath.eq_singletons (hp : T.IsAttachmentPath p) (hs : ∀ z ∈ X, z ∈ p.support) :
    T.A = {a} ∧ T.B = {b} :=
  ⟨Set.eq_singleton_iff_unique_mem.2
      ⟨hp.start_mem, fun z hz ↦ hp.eq_start (hs z (T.A_subset hz)) hz⟩,
    Set.eq_singleton_iff_unique_mem.2
      ⟨hp.end_mem, fun z hz ↦ hp.eq_end (hs z (T.B_subset hz)) hz⟩⟩

/-- An attachment path spanning a proper side has odd length at least three. -/
theorem IsProper.odd_and_three_le_length (h : T.IsProper G) (hp : T.IsAttachmentPath p)
    (hs : ∀ z ∈ X, z ∈ p.support) : Odd p.length ∧ 3 ≤ p.length := by
  obtain ⟨ha, hb⟩ := hp.eq_singletons hs
  exact h.odd_and_three_le_length_of_eq_singleton ha hb p hp.isInducedPath
    (Set.ext fun z ↦ ⟨fun hz ↦ hp.mem hz, hs z⟩)

/-- A proper side has at least three vertices. -/
theorem IsProper.three_le_encard (h : T.IsProper G) : 3 ≤ X.encard := by
  obtain ⟨a, b, p, hm⟩ := h.hasWalk.exists_isMarkerPath
  have hp := hm.toIsAttachmentPath
  have hpairs : ({a, b} : Set V) ⊆ {z | z ∈ p.support} :=
    Set.pair_subset p.start_mem_support p.end_mem_support
  have ht : ({a, b} : Set V) ⊂ X := by
    refine ⟨hpairs.trans (fun _ hz ↦ hp.mem hz), fun he ↦ ?_⟩
    have hl := (h.odd_and_three_le_length hp (fun _ hz ↦ he.trans hpairs hz)).2
    obtain ⟨z, hz, hza, hzb⟩ :=
      hp.isInducedPath.isPath.isTrail.exists_mem_support_ne_ne_of_two_le_length (by omega)
    exact (he (hp.mem hz)).elim hza hzb
  have hlt := ((Set.finite_singleton b).insert a).encard_lt_encard ht
  rw [Set.encard_pair hp.ne] at hlt
  exact (ENat.add_one_le_iff (by simp : (2 : ℕ∞) ≠ ⊤)).2 hlt

end Set.TwoJoinSide

namespace SimpleGraph

/-- A proper 2-join admits a choice of attachments making both sides proper. -/
def IsProperTwoJoin (G : SimpleGraph V) (X Y : Set V) : Prop :=
  ∃ J : TwoJoin G X Y, J.left.IsProper G ∧ J.right.IsProper G

theorem isProperTwoJoin_iff :
    G.IsProperTwoJoin X Y ↔ ∃ J : TwoJoin G X Y, J.left.IsProper G ∧ J.right.IsProper G :=
  Iff.rfl

theorem IsProperTwoJoin.symm (h : G.IsProperTwoJoin X Y) : G.IsProperTwoJoin Y X := by
  obtain ⟨J, hl, hr⟩ := h
  exact ⟨J.symm, hr, hl⟩

/-- Each side of a proper 2-join has at least three vertices. -/
theorem IsProperTwoJoin.three_le_encard (h : G.IsProperTwoJoin X Y) : 3 ≤ X.encard := by
  obtain ⟨_, hl, _⟩ := h
  exact hl.three_le_encard

namespace TwoJoin

variable {J : TwoJoin G X Y} {q : G.Walk c d}

/-- Internal vertices of an attachment path have no neighbours across the 2-join. -/
theorem not_adj_of_mem_interior (J : TwoJoin G X Y) (hx : x ∈ X) (hq : J.right.IsAttachmentPath q)
    (hy : y ∈ q.interior) : ¬G.Adj x y := by
  obtain ⟨hyY, hn⟩ := hq.interior_subset hy
  rw [J.adj_iff hx hyY]
  exact fun h ↦ hn (h.imp And.right And.right)

/-- An internal vertex of an attachment path spanning its side has exactly two neighbours
in the whole graph. -/
theorem ncard_neighborSet_eq_two (J : TwoJoin G X Y) (hq : J.right.IsAttachmentPath q)
    (hs : ∀ z ∈ Y, z ∈ q.support) (hy : y ∈ q.interior) : (G.neighborSet y).ncard = 2 := by
  obtain ⟨hm, hyc, hyd⟩ := Walk.mem_interior.1 hy
  have he : G.neighborSet y = q.toSubgraph.neighborSet y := by
    refine Set.Subset.antisymm ?_ (q.toSubgraph.neighborSet_subset y)
    intro z hz
    have hzY : z ∈ Y := by
      rw [← J.isCompl.compl_eq]
      exact fun hzX ↦ J.not_adj_of_mem_interior hzX hq hy ((G.mem_neighborSet y z).1 hz).symm
    have hi := (Walk.isInducedPath_iff_isInduced.1 hq.isInducedPath).2
    exact hi (q.mem_verts_toSubgraph.2 hm) (q.mem_verts_toSubgraph.2 (hs z hzY)) hz
  rw [he]
  exact hq.isInducedPath.isPath.ncard_neighborSet_toSubgraph_eq_two_of_mem_support hm hyc hyd

/-- When the block is the whole graph and the opposite side has at least three vertices,
that side is a marker path with an internal vertex. -/
theorem IsBlock.exists_isMarkerPath_of_univ (h : J.IsBlock Set.univ) (hY : 3 ≤ Y.encard) :
    ∃ (c d : V) (q : G.Walk c d), J.right.IsMarkerPath q ∧
      (∀ z ∈ Y, z ∈ q.support) ∧ q.interior.Nonempty := by
  have hsub {U : Set V} (hu : Set.univ = X ∪ U) : Y ⊆ U := by
    rw [← J.isCompl.compl_eq]
    exact Set.compl_subset_iff_union.2 hu.symm
  have third {c d : V} (hc : c ∈ J.right.A) (hd : d ∈ J.right.B) :
      ∃ z ∈ Y, z ≠ c ∧ z ≠ d := by
    obtain ⟨z, hzc, hzd⟩ := ENat.exists_ne_ne_of_three_le (α := Y) hY
      ⟨c, J.right.A_subset hc⟩ ⟨d, J.right.B_subset hd⟩
    exact ⟨z, z.property, Subtype.coe_ne_coe.2 hzc, Subtype.coe_ne_coe.2 hzd⟩
  rcases isBlock_iff.1 h with ⟨c, d, q, hq, hs⟩ | ⟨_, c, hc, d, hd, hs⟩
  · obtain ⟨z, hz, hzc, hzd⟩ := third hq.start_mem hq.end_mem
    exact ⟨_, _, q, hq, fun _ hw ↦ hsub hs hw, z, Walk.mem_interior.2 ⟨hsub hs hz, hzc, hzd⟩⟩
  · obtain ⟨z, hz, hzc, hzd⟩ := third hc hd
    exact ((hsub hs hz).elim hzc hzd).elim

/-- The spanning-block case of the Cornuéjols–Cunningham corollary. If a block spans a minimal
imperfect graph and the replaced side has at least three vertices, the graph is an odd cycle
on at least five vertices. -/
theorem IsBlock.exists_iso_cycleGraph (h : J.IsBlock Set.univ) (hY : 3 ≤ Y.encard)
    (hG : G.IsMinimalImperfect) : ∃ n, 5 ≤ n ∧ Odd n ∧ Nonempty (G ≃g cycleGraph n) := by
  classical
  have := hG.finite
  obtain ⟨_, _, q, hq, hs, y, hy⟩ := h.exists_isMarkerPath_of_univ hY
  let := Fintype.ofFinite (G.neighborSet y)
  have hd := J.ncard_neighborSet_eq_two hq.toIsAttachmentPath hs hy
  exact hG.exists_iso_cycleGraph_of_degree_eq_two (v := y) (by simpa using hd)

end TwoJoin

end SimpleGraph
