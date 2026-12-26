/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Stallings.Computability
public import TauCeti.Combinatorics.Graph.Stallings.Product
import TauCeti.Combinatorics.Graph.Stallings.Core
import TauCeti.Combinatorics.Graph.Stallings.Unbased
import TauCeti.Combinatorics.Graph.Serre.Dist
import Mathlib.Data.List.Perm.Subperm

/-!
# Primitive-recursive generators of intersections from Stallings graphs

Given two numbered finite folded graphs, form the table of their labelled product and
read off generators of the intersection of their accepted subgroups. The product can be
disconnected. Only darts reachable from the chosen base contribute generators.

For each reachable vertex we choose a connecting word by bounded search. A shortest path
uses each dart at most once, and foldedness makes its darts distinguishable in the table.
Thus the table length bounds the search even with repeated entries and sparse vertex numbers.
For each positive dart we concatenate the connecting word to its source, the dart label
and the inverse connecting word from its target. These loops generate by cancellation of
the intermediate connecting words. The resulting list can contain redundant generators.

`IsFolded.closure_generatorWords_pullback` identifies the generated subgroup and
`DartTable.primrec₂_generatorWords_pullback` proves uniform primitive recursiveness.

## References

* I. Kapovich and A. Myasnikov, *Stallings foldings and subgroups of free groups*,
  J. Algebra 248 (2002), 608–668, Sections 6 and 9 (loop generators and product graphs).
-/

public section

namespace TauCeti.StallingsGraph

variable {α : Type*}

namespace DartTable

variable [DecidableEq α]

/-- Pair darts of equal signed label, numbering pairs of vertices by `Nat.pair`. -/
def pullback (s t : DartTable α) : DartTable α :=
  (s ×ˢ t).filterMap fun (e, f) =>
    if e.2.1 = f.2.1 then some (Nat.pair e.1 f.1, e.2.1, Nat.pair e.2.2 f.2.2) else none

/-- A product dart consists of two darts with the same signed label. -/
theorem mem_pullback_iff {s t : DartTable α} {i j : ℕ} {x : α × Bool} :
    (i, x, j) ∈ s.pullback t ↔ ∃ a b c d,
      (a, x, c) ∈ s ∧ (b, x, d) ∈ t ∧ Nat.pair a b = i ∧ Nat.pair c d = j := by
  simp only [pullback, List.mem_filterMap, Prod.exists, List.mem_product]
  constructor
  · rintro ⟨a, l, k, c, b, m, n, d, ⟨he, hf⟩, h⟩
    split at h <;> simp at h
    exact ⟨a, b, c, d, by grind⟩
  · rintro ⟨a, b, c, d, he, hf, rfl, rfl⟩
    exact ⟨a, x.1, x.2, c, b, x.1, x.2, d, ⟨he, hf⟩, by simp⟩

/-- Membership at paired endpoints reduces to membership in the two factor tables. -/
@[simp] theorem mem_pullback_pair {s t : DartTable α} {a b c d : ℕ} {x : α × Bool} :
    (Nat.pair a b, x, Nat.pair c d) ∈ s.pullback t ↔ (a, x, c) ∈ s ∧ (b, x, d) ∈ t := by
  simp [mem_pullback_iff, Nat.pair_eq_pair]

/-- The labelled product table is primitive recursive in both input tables. -/
theorem primrec₂_pullback [Primcodable α] :
    Primrec₂ (pullback : DartTable α → DartTable α → DartTable α) := by
  have pairDarts : Primrec₂ fun (e f : ℕ × (α × Bool) × ℕ) =>
      if e.2.1 = f.2.1 then some (Nat.pair e.1 f.1, e.2.1, Nat.pair e.2.2 f.2.2) else none :=
    (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp .fst))
      (Primrec.fst.comp (Primrec.snd.comp .snd))) (Primrec.option_some.comp
        ((Primrec₂.natPair.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd)).pair
          ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair
            (Primrec₂.natPair.comp (Primrec.snd.comp (Primrec.snd.comp .fst))
              (Primrec.snd.comp (Primrec.snd.comp .snd)))))) (.const none)).to₂
  exact (Primrec.listFilterMap Primrec.list_product
    (pairDarts.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂).to₂

/-- Find a word from `i` to `j` of length at most `t.length`. -/
def wordTo? (t : DartTable α) (i j : ℕ) : Option (List (α × Bool)) :=
  if i = j then some [] else
    (FreeGroup.wordsOverOfLengthLE (t.map fun e => e.2.1.1) t.length).find?
      fun w => decide (t.follow i w = some j)

/-- For distinct endpoints take the first successful word in the bounded enumeration. -/
theorem wordTo?_eq (t : DartTable α) (i j : ℕ) :
    t.wordTo? i j = if i = j then some [] else
      (FreeGroup.wordsOverOfLengthLE (t.map fun e => e.2.1.1) t.length).find?
        fun w => decide (t.follow i w = some j) := (rfl)

@[simp] theorem wordTo?_self (t : DartTable α) (i : ℕ) : t.wordTo? i i = some [] := by
  simp [wordTo?_eq]

/-- The selected word is bounded by the size of the table and reaches the requested vertex. -/
theorem length_le_and_follow_of_wordTo?_eq_some {t : DartTable α} {i j : ℕ}
    {w : List (α × Bool)} (h : t.wordTo? i j = some w) :
    w.length ≤ t.length ∧ t.follow i w = some j := by
  rw [wordTo?_eq] at h
  split at h
  · cases h
    simp_all
  · have hreach := List.find?_some h
    exact ⟨(FreeGroup.mem_wordsOverOfLengthLE.mp (List.mem_of_find?_eq_some h)).1,
      of_decide_eq_true hreach⟩

/-- Bounded search for a connecting word is primitive recursive. -/
theorem primrec_wordTo? [Primcodable α] :
    Primrec fun p : DartTable α × ℕ × ℕ => p.1.wordTo? p.2.1 p.2.2 := by
  have letters : Primrec fun t : DartTable α => t.map fun e => e.2.1.1 :=
    Primrec.list_map .id (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp .snd))).to₂
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd))
    (.const (some [])) (Primrec.list_find?
      (FreeGroup.primrec₂_wordsOverOfLengthLE.comp (letters.comp .fst)
        (Primrec.list_length.comp .fst))
      (Primrec.eq.comp (primrec_follow.comp ((Primrec.fst.comp .fst).pair
        ((Primrec.fst.comp (Primrec.snd.comp .fst)).pair .snd)))
        (Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp .fst)))).decide.to₂)

/-- Reduced loop words for positive darts whose two endpoints can be reached from `i`. -/
def generatorWords (t : DartTable α) (i : ℕ) : List (List (α × Bool)) :=
  t.filterMap fun e =>
    if e.2.1.2 then
      (t.wordTo? i e.1).bind fun u =>
        (t.wordTo? i e.2.2).map fun v => FreeGroup.reduce (u ++ e.2.1 :: FreeGroup.invRev v)
    else none

/-- Each generator records one dart between the endpoints of two connecting words. -/
theorem mem_generatorWords_iff {t : DartTable α} {i : ℕ} {w : List (α × Bool)} :
    w ∈ t.generatorWords i ↔ ∃ a x b u v, (a, x, b) ∈ t ∧ x.2 = true ∧
      t.wordTo? i a = some u ∧ t.wordTo? i b = some v ∧
      FreeGroup.reduce (u ++ x :: FreeGroup.invRev v) = w := by
  simp [generatorWords, List.mem_filterMap, Prod.exists, ite_eq_iff, Option.bind_eq_some_iff,
    Option.map_eq_some_iff, exists_and_left]

/-- Every output word is freely reduced. -/
theorem isReduced_of_mem_generatorWords {s : DartTable α} {i : ℕ} {w : List (α × Bool)}
    (hw : w ∈ s.generatorWords i) : FreeGroup.IsReduced w := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := mem_generatorWords_iff.mp hw
  exact FreeGroup.IsReduced.of_reduce_eq FreeGroup.reduce.idem

/-- The list contains at most one word per table entry. -/
theorem length_generatorWords_le (t : DartTable α) (i : ℕ) :
    (t.generatorWords i).length ≤ t.length := by
  exact List.length_filterMap_le _ _

/-- Computing the generator list is primitive recursive jointly in the table and base. -/
theorem primrec₂_generatorWords [Primcodable α] :
    Primrec₂ (generatorWords : DartTable α → ℕ → List (List (α × Bool))) := by
  have loop : Primrec fun p : (α × Bool) × List (α × Bool) × List (α × Bool) =>
      FreeGroup.reduce (p.2.1 ++ p.1 :: FreeGroup.invRev p.2.2) :=
    FreeGroup.primrec_reduce.comp (Primrec.list_append.comp (Primrec.fst.comp .snd)
      (Primrec.list_cons.comp .fst (FreeGroup.primrec_invRev.comp (Primrec.snd.comp .snd))))
  have paths : Primrec₂ fun (p : DartTable α × ℕ) j => p.1.wordTo? p.2 j :=
    (primrec_wordTo?.comp ((Primrec.fst.comp .fst).pair ((Primrec.snd.comp .fst).pair .snd))).to₂
  have connect : Primrec fun p : (α × Bool) × Option (List (α × Bool)) ×
      Option (List (α × Bool)) => p.2.1.bind fun u => p.2.2.map fun v =>
        FreeGroup.reduce (u ++ p.1 :: FreeGroup.invRev v) :=
    Primrec.option_bind (Primrec.fst.comp .snd) (Primrec.option_map
      (Primrec.snd.comp (Primrec.snd.comp .fst))
      (loop.comp ((Primrec.fst.comp (Primrec.fst.comp .fst)).pair
        ((Primrec.snd.comp .fst).pair .snd))).to₂).to₂
  exact (Primrec.listFilterMap .fst (Primrec.ite (Primrec.eq.comp
    (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp .snd))) (.const true))
    (connect.comp ((Primrec.fst.comp (Primrec.snd.comp .snd)).pair
      ((paths.comp .fst (Primrec.fst.comp .snd)).pair
        (paths.comp .fst (Primrec.snd.comp (Primrec.snd.comp .snd)))))) (.const none)).to₂).to₂

end DartTable

variable {S : StallingsGraph α} {T : StallingsGraph α} {n : S.graph.V → ℕ} {m : T.graph.V → ℕ}
  {s t : DartTable α}

/-- The pullback table records exactly the darts of the labelled product. -/
theorem IsDartTable.prod [DecidableEq α] (hs : S.IsDartTable n s) (ht : T.IsDartTable m t) :
    (S.prod T).IsDartTable (fun v => Nat.pair (n v.1) (m v.2)) (s.pullback t) := by
  rw [isDartTable_iff] at hs ht ⊢
  intro i x j
  rw [DartTable.mem_pullback_iff]
  constructor
  · rintro ⟨a, b, c, d, he, hf, rfl, rfl⟩
    obtain ⟨e, rfl, rfl, rfl⟩ := (hs _ _ _).mp he
    obtain ⟨f, rfl, hl, rfl⟩ := (ht _ _ _).mp hf
    exact ⟨⟨(e, f), hl.symm⟩, rfl, rfl, rfl⟩
  · rintro ⟨⟨⟨e, f⟩, hl⟩, rfl, rfl, rfl⟩
    exact ⟨_, _, _, _, (hs _ _ _).mpr ⟨e, rfl, rfl, rfl⟩,
      (ht _ _ _).mpr ⟨f, rfl, hl.symm, rfl⟩, rfl, rfl⟩

open SerreGraph in
private theorem IsFolded.exists_word_mem_of_reachable (hS : S.IsFolded)
    (hn : Function.Injective n) (hs : S.IsDartTable n s) {a b : S.graph.V}
    (h : Nonempty (S.graph.Path a b)) :
    ∃ p : S.graph.Path a b,
      S.word p ∈ FreeGroup.wordsOverOfLengthLE (s.map fun e => e.2.1.1) s.length := by
  obtain ⟨p, hp⟩ := exists_length_eq_dist h
  let entry := fun e => (n (S.graph.src e), S.label e, n (S.graph.tgt e))
  have mem (e) : entry e ∈ s := ((S.isDartTable_iff n s).mp hs _ _ _).mpr ⟨e, rfl, rfl, rfl⟩
  have inj : Function.Injective entry := by
    intro e f hef
    exact (S.isFolded_def.mp hS) e f (hn (congrArg Prod.fst hef))
      (congrArg (fun d => d.2.1) hef)
  refine ⟨p, FreeGroup.mem_wordsOverOfLengthLE.mpr ?_⟩
  rw [S.word_eq_map_darts]
  constructor
  · have nd := (Path.nodup_darts_of_length_eq_dist hp).map inj
    have sub : (Path.darts S.graph p).map entry ⊆ s := by
      intro d hd
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hd
      exact mem e
    simpa only [List.length_map] using (nd.subperm sub).length_le
  · intro y hy
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map.mpr ⟨entry e, mem e, rfl⟩

variable [DecidableEq α]

/-- Bounded search in a folded graph succeeds exactly for vertices in the same component. -/
theorem IsFolded.isSome_wordTo?_iff (hS : S.IsFolded) (hn : Function.Injective n)
    (hs : S.IsDartTable n s) (a b : S.graph.V) :
    (s.wordTo? (n a) (n b)).isSome ↔ Nonempty (S.graph.Path a b) := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨p, -⟩ := (hS.follow_eq_some_iff hn hs a b w).mp
      (DartTable.length_le_and_follow_of_wordTo?_eq_some hw).2
    exact ⟨p⟩
  · intro h
    obtain ⟨p, hp⟩ := hS.exists_word_mem_of_reachable hn hs h
    rw [DartTable.wordTo?_eq]
    split
    · rfl
    · rw [List.find?_isSome]
      exact ⟨_, hp, decide_eq_true (hS.follow_word hn hs p)⟩

/-- Each output generator reads a loop at the given vertex. -/
theorem IsFolded.mk_mem_subgroup_of_mem_generatorWords (hS : S.IsFolded)
    (hn : Function.Injective n) (hs : S.IsDartTable n s) {a : S.graph.V}
    {w : List (α × Bool)} (hw : w ∈ s.generatorWords (n a)) :
    FreeGroup.mk w ∈ S.subgroup a := by
  obtain ⟨i, x, j, u, v, hd, -, hu, hv, rfl⟩ := DartTable.mem_generatorWords_iff.mp hw
  obtain ⟨e, rfl, rfl, rfl⟩ := ((S.isDartTable_iff n s).mp hs i x j).mp hd
  obtain ⟨p, rfl⟩ := (hS.follow_eq_some_iff hn hs _ _ _).mp
    (DartTable.length_le_and_follow_of_wordTo?_eq_some hu).2
  obtain ⟨q, rfl⟩ := (hS.follow_eq_some_iff hn hs _ _ _).mp
    (DartTable.length_le_and_follow_of_wordTo?_eq_some hv).2
  rw [FreeGroup.reduce.self]
  simpa only [S.read_eq_mk_word, S.word_comp, S.word_cons, S.word_reverse,
    SerreGraph.dart_val, List.append_assoc, List.singleton_append] using
      S.read_mem_subgroup ((p.cons (S.graph.dart e)).comp q.reverse)

private theorem IsFolded.subgroup_le_closure_generatorWords (hS : S.IsFolded)
    (hn : Function.Injective n) (hs : S.IsDartTable n s) :
    S.subgroup S.base ≤ Subgroup.closure {FreeGroup.mk w | w ∈ s.generatorWords (n S.base)} := by
  -- It suffices to check positive darts of the based core, whose vertices are reachable.
  let f := S.coreInclusion.graphHom
  have reach (b : S.core.graph.V) : Nonempty (S.graph.Path S.base (f.mapV b)) := by
    rw [← S.coreInclusion.map_base]
    obtain ⟨p⟩ := ((SerreGraph.isCore_iff _ _).mp S.core_isCore).1 b
    exact ⟨f.toPrefunctor.mapPath p⟩
  choose word hword using fun b =>
    Option.isSome_iff_exists.mp ((hS.isSome_wordTo?_iff hn hs _ _).mpr (reach b))
  rw [← S.core_subgroup, ← S.core_base]
  refine S.core.subgroup_le_of_forall_dart (fun b => FreeGroup.mk (word b))
    S.core.isOrientation_setOf_label_snd.mem_or_rev_mem ?_ ?_
  · intro e he
    apply Subgroup.subset_closure
    refine ⟨_, DartTable.mem_generatorWords_iff.mpr ⟨_, S.core.label e, _, _, _, ?_, he,
      hword (S.core.graph.src e), hword (S.core.graph.tgt e), rfl⟩, ?_⟩
    · exact ((S.isDartTable_iff n s).mp hs _ _ _).mpr ⟨f.mapE e,
        congrArg n (f.map_src e), S.coreInclusion.map_label e, congrArg n (f.map_tgt _ e)⟩
    · simp only [FreeGroup.reduce.self, FreeGroup.inv_mk, FreeGroup.mul_mk, List.append_assoc,
        List.singleton_append]
  · have hbase := hword S.core.base
    simp only [f, S.coreInclusion.map_base, DartTable.wordTo?_self, Option.some.injEq] at hbase
    rw [← hbase, ← FreeGroup.one_eq_mk]
    exact Subgroup.one_mem _

/-- The words computed from a folded graph's table generate its accepted subgroup at any
chosen vertex, even if the table includes other connected components. -/
theorem IsFolded.closure_generatorWords (hS : S.IsFolded) (hn : Function.Injective n)
    (hs : S.IsDartTable n s) (a : S.graph.V) :
    Subgroup.closure {FreeGroup.mk w | w ∈ s.generatorWords (n a)} = S.subgroup a := by
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨w, hw, rfl⟩
    exact hS.mk_mem_subgroup_of_mem_generatorWords hn hs hw
  · -- `withBase` preserves the graph and labels definitionally, so `hn` still applies and
    -- `isDartTable_iff` gives the same condition on darts for both base vertices.
    have ht := ((S.withBase a).isDartTable_iff n s).mpr ((S.isDartTable_iff n s).mp hs)
    rw [← S.subgroup_withBase a a]
    exact ((S.isFolded_withBase a).mpr hS).subgroup_le_closure_generatorWords hn ht

/-- Finite generators of the intersection of two subgroups given by folded graph tables.
The vertex numbers may be sparse and the two graphs may use unrelated numberings. -/
theorem IsFolded.closure_generatorWords_pullback (hS : S.IsFolded) (hT : T.IsFolded)
    (hn : Function.Injective n) (hm : Function.Injective m)
    (hs : S.IsDartTable n s) (ht : T.IsDartTable m t) (a : S.graph.V) (b : T.graph.V) :
    Subgroup.closure {FreeGroup.mk w |
      w ∈ (s.pullback t).generatorWords (Nat.pair (n a) (m b))} =
        S.subgroup a ⊓ T.subgroup b := by
  have inj : Function.Injective fun v : (S.prod T).graph.V => Nat.pair (n v.1) (m v.2) :=
    Nat.pairEquiv.injective.comp (hn.prodMap hm)
  exact ((hS.prod hT).closure_generatorWords inj (hs.prod ht) (a, b)).trans
    (prod_subgroup hS hT a b)

/-- The intersection generators are primitive recursive jointly in both tables and both
starting vertices. Only the letters present in the tables enter the search. -/
theorem DartTable.primrec₂_generatorWords_pullback [Primcodable α] :
    Primrec₂ fun p q : DartTable α × ℕ =>
      (p.1.pullback q.1).generatorWords (Nat.pair p.2 q.2) :=
  (DartTable.primrec₂_generatorWords.comp
    (DartTable.primrec₂_pullback.comp (Primrec.fst.comp .fst) (Primrec.fst.comp .snd))
    (Primrec₂.natPair.comp (Primrec.snd.comp .fst) (Primrec.snd.comp .snd))).to₂

end TauCeti.StallingsGraph
