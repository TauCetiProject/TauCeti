/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Tournament.Basic

/-!
# Tournaments on a linearly ordered vertex type

On a linearly ordered vertex type, a tournament is determined by the set of strictly increasing
pairs `(a, b)` whose arc goes forward, from `a` to `b`: every other pair `a < b` has its arc from
`b` to `a`, and there are no loops. This identifies the tournaments on the vertex type with the
sets of strictly increasing pairs, so a finite type with `n` elements carries
`2 ^ (n.choose 2)` labelled tournaments (J. W. Moon, *Topics on Tournaments*, 1968, §1). The
identification also turns statements about all tournaments on `Fin n` into statements about the
subsets of a finite set of pairs, which is how small cases are checked by computation.

The set of all pairs gives the transitive tournament, the digraph of `<`. On a finite linear order
its only spanning path is the increasing list of all vertices. On two or more vertices it is not
strongly connected, so on a finite vertex type it has no spanning cycle.

## Main definitions

* `Digraph.ofForwardPairs`: the tournament on a linearly ordered type whose forward arcs are the
  given strictly increasing pairs.
* `Digraph.tournamentEquivForwardPairs`: the tournaments on a linearly ordered type correspond to
  the sets of strictly increasing pairs.

## Main results

* `Digraph.isTournament_ofForwardPairs`: `Digraph.ofForwardPairs s` is a tournament.
* `Digraph.IsTournament.exists_finset_eq_ofForwardPairs`: on a finite linear order, every
  tournament is `Digraph.ofForwardPairs` of a finset of increasing pairs.
* `Digraph.ofForwardPairs_univ`: the set of all increasing pairs gives the transitive
  tournament, the digraph of `<`.
* `Digraph.card_isTournament`: a finite type with `n` elements carries `2 ^ (n.choose 2)`
  tournaments.
* `Digraph.isSpanningPath_lt_iff`, `Digraph.card_isSpanningPath_lt`: the spanning paths of the
  digraph of `<` are the strictly increasing lists of all vertices, and on a finite linear order
  there is exactly one.
* `Digraph.not_forall_reflTransGen_lt`, `Digraph.not_isSpanningCycle_lt`: on a nontrivial
  preorder the digraph of `<` is not strongly connected, and on a finite one it has no spanning
  cycle.
-/

public section

namespace Digraph

variable {α : Type*}

section LinearOrder

variable [LinearOrder α]

/-- The tournament on a linearly ordered type with forward arcs `s`: for `a < b` the arc between
`a` and `b` goes from `a` to `b` when `(a, b) ∈ s`, and from `b` to `a` otherwise. -/
def ofForwardPairs (s : Set {p : α × α // p.1 < p.2}) : Digraph α where
  Adj a b := (∃ h : a < b, ⟨(a, b), h⟩ ∈ s) ∨ ∃ h : b < a, ⟨(b, a), h⟩ ∉ s

variable {s : Set {p : α × α // p.1 < p.2}} {a b : α}

/-- Adjacency in `Digraph.ofForwardPairs s`: an increasing pair is an arc when it lies in `s`,
and a decreasing pair when its reverse does not. -/
theorem ofForwardPairs_adj :
    (ofForwardPairs s).Adj a b ↔ (∃ h : a < b, ⟨(a, b), h⟩ ∈ s) ∨ ∃ h : b < a, ⟨(b, a), h⟩ ∉ s :=
  Iff.rfl

/-- An increasing pair `a < b` is an arc of `Digraph.ofForwardPairs s` exactly when it lies
in `s`. -/
@[simp]
theorem ofForwardPairs_adj_of_lt (h : a < b) : (ofForwardPairs s).Adj a b ↔ ⟨(a, b), h⟩ ∈ s := by
  simp [ofForwardPairs_adj, h, h.not_gt]

/-- A decreasing pair `b < a` is an arc of `Digraph.ofForwardPairs s` from `a` to `b` exactly
when the increasing pair `(b, a)` does not lie in `s`. -/
@[simp]
theorem ofForwardPairs_adj_of_gt (h : b < a) : (ofForwardPairs s).Adj a b ↔ ⟨(b, a), h⟩ ∉ s := by
  simp [ofForwardPairs_adj, h, h.not_gt]

/-- `Digraph.ofForwardPairs s` has no loops. -/
@[simp]
theorem not_ofForwardPairs_adj_self : ¬(ofForwardPairs s).Adj a a := by
  simp [ofForwardPairs_adj]

/-- Adjacency in `Digraph.ofForwardPairs s` is decidable when membership in `s` is, for
instance when `s` is the coercion of a finset. -/
instance [DecidablePred (· ∈ s)] : DecidableRel (ofForwardPairs s).Adj :=
  fun _ _ => decidable_of_iff _ ofForwardPairs_adj.symm

/-- `Digraph.ofForwardPairs s` is a tournament. -/
theorem isTournament_ofForwardPairs (s : Set {p : α × α // p.1 < p.2}) :
    (ofForwardPairs s).IsTournament := by
  refine isTournament_iff_forall.2 ⟨fun u v huv hvu => ?_, fun u v huv => ?_⟩
  · rcases lt_or_gt_of_ne (show u ≠ v by rintro rfl; simp at huv) with h | h
    · exact (ofForwardPairs_adj_of_gt h).1 hvu ((ofForwardPairs_adj_of_lt h).1 huv)
    · exact (ofForwardPairs_adj_of_gt h).1 huv ((ofForwardPairs_adj_of_lt h).1 hvu)
  · rcases lt_or_gt_of_ne huv with h | h
    · simpa [h] using em (⟨(u, v), h⟩ ∈ s)
    · simpa [h] using (em (⟨(v, u), h⟩ ∈ s)).symm

/-- The tournaments on a linearly ordered type correspond to the sets of strictly increasing
pairs, a tournament `T` corresponding to the pairs `(a, b)` with an arc of `T` from `a` to `b`. -/
def tournamentEquivForwardPairs :
    {T : Digraph α // T.IsTournament} ≃ Set {p : α × α // p.1 < p.2} where
  toFun T := {p | T.val.Adj p.val.1 p.val.2}
  invFun s := ⟨ofForwardPairs s, isTournament_ofForwardPairs s⟩
  left_inv := by
    rintro ⟨T, hT⟩
    ext a b
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h]
    · simp [hT.not_adj_self]
    · simp [h, ← hT.adj_iff_not_adj h.ne']
  right_inv s := by
    ext p
    simp [p.property]

@[simp]
theorem tournamentEquivForwardPairs_apply (T : {T : Digraph α // T.IsTournament}) :
    tournamentEquivForwardPairs T = {p | T.val.Adj p.val.1 p.val.2} :=
  (rfl)

@[simp]
theorem coe_tournamentEquivForwardPairs_symm_apply (s : Set {p : α × α // p.1 < p.2}) :
    (tournamentEquivForwardPairs.symm s : Digraph α) = ofForwardPairs s :=
  (rfl)

/-- A tournament on a linearly ordered type is `Digraph.ofForwardPairs` of its set of forward
arcs. -/
@[simp]
theorem ofForwardPairs_setOf_adj {T : Digraph α} (hT : T.IsTournament) :
    ofForwardPairs {p : {p : α × α // p.1 < p.2} | T.Adj p.val.1 p.val.2} = T :=
  congrArg Subtype.val (tournamentEquivForwardPairs.symm_apply_apply ⟨T, hT⟩)

/-- A tournament on a finite linearly ordered type is `Digraph.ofForwardPairs` of a finset of
increasing pairs. -/
theorem IsTournament.exists_finset_eq_ofForwardPairs [Finite α] {T : Digraph α}
    (hT : T.IsTournament) :
    ∃ s : Finset {p : α × α // p.1 < p.2}, T = ofForwardPairs (s : Set _) :=
  ⟨(Set.toFinite _).toFinset, by rw [Set.Finite.coe_toFinset, ofForwardPairs_setOf_adj hT]⟩

/-- A finite type with `n` elements carries `2 ^ (n.choose 2)` tournaments. -/
theorem card_isTournament (V : Type*) [Finite V] :
    Nat.card {T : Digraph V // T.IsTournament} = 2 ^ (Nat.card V).choose 2 := by
  classical
  let := Fintype.ofFinite V
  -- Any linear order on `V` identifies the tournaments with the sets of increasing pairs.
  let := LinearOrder.lift' _ (Fintype.equivFin V).injective
  rw [Nat.card_congr tournamentEquivForwardPairs, Nat.card_eq_fintype_card, Fintype.card_set,
    Fintype.card_subtype, Fintype.card_product_filter_lt, Nat.card_eq_fintype_card]

/-- The set of all increasing pairs gives the transitive tournament, the digraph of `<`. -/
@[simp]
theorem ofForwardPairs_univ :
    ofForwardPairs (Set.univ : Set {p : α × α // p.1 < p.2}) = { Adj := (· < ·) } := by
  ext a b
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h]
  · simp
  · simp [h, h.not_gt]

end LinearOrder

/-! ### The transitive tournament -/

section Preorder

variable [Preorder α]

/-- The spanning paths of the digraph of `<` are the strictly increasing lists that contain
every vertex. -/
theorem isSpanningPath_lt_iff {l : List α} :
    ({ Adj := (· < ·) } : Digraph α).IsSpanningPath l ↔ l.SortedLT ∧ ∀ v, v ∈ l := by
  refine ⟨fun hl => ⟨List.sortedLT_iff_isChain.2 hl.isChain, hl.mem⟩, fun ⟨hs, hmem⟩ =>
    ⟨hs.nodup, hmem, List.sortedLT_iff_isChain.1 hs⟩⟩

/-- On a nontrivial preorder, the digraph of `<` is not strongly connected: a vertex is
reachable from a different vertex only when it lies strictly above it. -/
theorem not_forall_reflTransGen_lt [Nontrivial α] :
    ¬∀ u v, Relation.ReflTransGen ({ Adj := (· < ·) } : Digraph α).Adj u v := by
  have hlt {u v : α} (huv : u ≠ v)
      (h : Relation.ReflTransGen ({ Adj := (· < ·) } : Digraph α).Adj u v) : u < v := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.1 h with rfl | h
    · exact absurd rfl huv
    · rwa [Relation.transGen_eq_self] at h
  intro h
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  exact lt_asymm (hlt huv (h u v)) (hlt huv.symm (h v u))

/-- On a finite preorder, the digraph of `<` has no spanning cycle. In particular the
transitive tournament on a finite linear order has none. -/
theorem not_isSpanningCycle_lt [Finite α] (σ : Equiv.Perm α) :
    ¬({ Adj := (· < ·) } : Digraph α).IsSpanningCycle σ := fun hσ =>
  have := hσ.nontrivial
  not_forall_reflTransGen_lt hσ.forall_reflTransGen_adj

end Preorder

/-- On a finite linear order, the digraph of `<`, the transitive tournament, has exactly one
spanning path: the increasing list of all vertices. -/
theorem card_isSpanningPath_lt [LinearOrder α] [Finite α] :
    Nat.card {l : List α // ({ Adj := (· < ·) } : Digraph α).IsSpanningPath l} = 1 := by
  obtain ⟨l, hl⟩ := (isTournament_of_asymm_of_trichotomous
    (T := ({ Adj := (· < ·) } : Digraph α))).exists_isSpanningPath
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨l, hl⟩, fun ⟨m, hm⟩ => Subtype.ext ?_⟩
  rw [isSpanningPath_lt_iff] at hl hm
  exact hm.1.eq_of_mem_iff hl.1 fun v => by simp [hl.2 v, hm.2 v]

end Digraph
