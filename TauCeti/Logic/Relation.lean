/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Preorder.Chain

/-!
# Closures of relations: totality, local agreement and monotone functions

Read `r : α → α → Prop` as the edge relation of a directed graph. Saying that
`Relation.ReflTransGen r` relates every pair of points is the "any two points are joined by a
chain" form of connectedness; saying that every nonempty proper subset of `α` has an edge leaving
it is the "no disconnecting cut" form. `Relation.forall_reflTransGen_iff` is the translation
between the two, for an arbitrary relation on an arbitrary type; it is the all-points form of
`Relation.forall_reflTransGen_left_iff`, which says the same about the chains starting at one
point.

The class of a point under the equivalence relation `Relation.EqvGen r` only depends on the edges
of `r` at the points of that class: two relations with the same edges, in either direction, at
every point of the class generate the same class (`Relation.eqvGen_iff_of_forall_symmGen_iff`).

A function that strictly decreases along every edge of `r` between distinct points strictly
decreases along every chain of edges between distinct points
(`Relation.ReflTransGen.lt_of_forall_ne`).

Adjoining one edge from `a` to `b` to `r` creates new chains of edges only through that edge
(`Relation.transGen_or_eq_and_eq_iff`), and a chain of edges taken from the union of a chain of
relations lies in one of them (`Relation.TransGen.exists_mem_of_isChain`). Together these let Zorn's
lemma produce maximal subrelations without cycles, in which every omitted edge closes a cycle.

Successively applying partial maps `g i : α → Option α` along a word reaches exactly the points
joined by a chain of single defined steps (`List.exists_foldlM_eq_some_iff_reflTransGen`).

## Main results

* `Relation.forall_reflTransGen_left_iff`: every point is reachable from `i` exactly when every
  proper subset containing `i` has an outgoing edge.
* `Relation.forall_reflTransGen_iff`: totality of `Relation.ReflTransGen r` is exactly the absence
  of a nonempty proper subset with no outgoing edge.
* `Relation.eqvGen_iff_of_forall_symmGen_iff`: relations agreeing at every point of an
  equivalence class of one of them generate the same class.
* `Relation.ReflTransGen.lt_of_forall_ne`: a function strictly decreasing along the edges of `r`
  between distinct points strictly decreases along chains of edges between distinct points.
* `Relation.transGen_or_eq_and_eq_iff`: the chains of edges after adjoining one edge to `r`.
* `Relation.TransGen.exists_mem_of_isChain`: a chain of edges along a chain of relations lies in a
  single member.
* `List.exists_foldlM_eq_some_iff_reflTransGen`: a defined word of partial maps is a chain of
  single defined steps.
-/

public section

namespace Relation

/-- **Reachability from a point is the absence of a cut around it.** Every point is reached from
`i` by an `r`-chain exactly when every proper subset `s` containing `i` carries an edge from a
point of `s` to a point outside `s`. -/
theorem forall_reflTransGen_left_iff {α : Type*} (r : α → α → Prop) (i : α) :
    (∀ j, ReflTransGen r i j) ↔
      ∀ s : Set α, i ∈ s → s ≠ Set.univ → ∃ a ∈ s, ∃ b ∉ s, r a b := by
  refine ⟨fun h s hi hs ↦ ?_, fun h j ↦ ?_⟩
  · obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem s).1 hs
    by_contra hcut
    -- With no edge leaving `s`, every point reachable from `i ∈ s` stays in `s`.
    have hmem : ∀ c, ReflTransGen r i c → c ∈ s := fun c hc ↦ by
      induction hc with
      | refl => exact hi
      | tail _ hcd ih => by_contra hd; exact hcut ⟨_, ih, _, hd, hcd⟩
    exact hb (hmem b (h b))
  · by_contra hij
    obtain ⟨a, ha, b, hb, hab⟩ := h {k | ReflTransGen r i k} .refl
      ((Set.ne_univ_iff_exists_notMem _).2 ⟨j, hij⟩)
    exact hb (ha.tail hab)

/-- **Totality of a reflexive transitive closure is the absence of a disconnecting cut.** Every
pair of points is joined by an `r`-chain exactly when every nonempty proper subset `s` carries an
edge from a point of `s` to a point outside `s`. This is `Relation.forall_reflTransGen_left_iff`
at every starting point. -/
theorem forall_reflTransGen_iff {α : Type*} (r : α → α → Prop) :
    (∀ i j, ReflTransGen r i j) ↔
      ∀ s : Set α, s.Nonempty → s ≠ Set.univ → ∃ i ∈ s, ∃ j ∉ s, r i j :=
  ⟨fun h s ⟨i, hi⟩ ↦ (forall_reflTransGen_left_iff r i).1 (h i) s hi,
    fun h i ↦ (forall_reflTransGen_left_iff r i).2 fun s hi ↦ h s ⟨i, hi⟩⟩

/-- **Equivalence classes only depend on the edges at their points.** If `r` and `r'` have the same
edges, in either direction, at every point of the `Relation.EqvGen r`-class of `x`, then the two
relations generate the same class of `x`. -/
theorem eqvGen_iff_of_forall_symmGen_iff {α : Type*} {r r' : α → α → Prop} {x : α}
    (h : ∀ y, EqvGen r x y → ∀ z, SymmGen r y z ↔ SymmGen r' y z) {y : α} :
    EqvGen r x y ↔ EqvGen r' x y := by
  simp only [← reflTransGen_symmGen] at h ⊢
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · induction hy with
    | refl => exact .refl
    | tail hab hbc ih => exact ih.tail ((h _ hab _).1 hbc)
  · induction hy with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail ((h _ ih _).2 hbc)

/-- **Strict decrease along chains.** A function that strictly decreases along every edge of `r`
between distinct points strictly decreases along every `r`-chain between distinct points. -/
theorem ReflTransGen.lt_of_forall_ne {α β : Type*} [Preorder β] {r : α → α → Prop}
    {g : α → β} (hr : ∀ b c, r b c → b ≠ c → g c < g b) {p q : α}
    (hpq : ReflTransGen r p q) (hqp : q ≠ p) :
    g q < g p := by
  suffices q = p ∨ g q < g p from this.resolve_left hqp
  clear hqp
  induction hpq with
  | refl => exact Or.inl rfl
  | @tail b c _ hbc ih =>
    rcases eq_or_ne b c with rfl | hbc'
    · exact ih
    rcases ih with rfl | ih
    · exact Or.inr (hr _ _ hbc hbc')
    · exact Or.inr ((hr _ _ hbc hbc').trans ih)

/-- **Chains through one new edge.** After adjoining an edge from `a` to `b` to a relation `r`, two
points are joined by a chain of edges exactly when an `r`-chain joins them, or `r`-chains run from
the first point to `a` and from `b` to the second, so that a chain through the new edge joins
them. -/
theorem transGen_or_eq_and_eq_iff {α : Type*} {r : α → α → Prop} {a b x y : α} :
    TransGen (fun u v ↦ r u v ∨ u = a ∧ v = b) x y ↔
      TransGen r x y ∨ ReflTransGen r x a ∧ ReflTransGen r b y := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction h with
    | single h =>
      rcases h with h | ⟨rfl, rfl⟩
      exacts [.inl (.single h), .inr ⟨.refl, .refl⟩]
    | tail _ h ih =>
      rcases h with h | ⟨rfl, rfl⟩ <;> rcases ih with ih | ⟨hxa, hby⟩
      exacts [.inl (ih.tail h), .inr ⟨hxa, hby.tail h⟩, .inr ⟨ih.to_reflTransGen, .refl⟩,
        .inr ⟨hxa, .refl⟩]
  · have hle : r ≤ fun u v ↦ r u v ∨ u = a ∧ v = b := fun _ _ ↦ .inl
    rintro (h | ⟨hxa, hby⟩)
    · exact TransGen.mono hle _ _ h
    · exact TransGen.trans_right (ReflTransGen.mono hle _ _ hxa)
        ((TransGen.single (.inr ⟨rfl, rfl⟩)).trans_left (ReflTransGen.mono hle _ _ hby))

/-- **Chains along a chain of relations.** If `c` is a chain of relations, ordered by inclusion, a
chain of edges each of which lies in some member of `c` lies entirely in a single member. -/
theorem TransGen.exists_mem_of_isChain {α : Type*} {c : Set (α → α → Prop)}
    (hc : IsChain (· ≤ ·) c) {x y : α} (h : TransGen (fun u v ↦ ∃ r ∈ c, r u v) x y) :
    ∃ r ∈ c, TransGen r x y := by
  induction h with
  | single h =>
    obtain ⟨r, hr, h⟩ := h
    exact ⟨r, hr, .single h⟩
  | tail _ h ih =>
    obtain ⟨r, hr, ih⟩ := ih
    obtain ⟨s, hs, h⟩ := h
    rcases hc.total hr hs with hrs | hsr
    · exact ⟨s, hs, (TransGen.mono hrs _ _ ih).tail h⟩
    · exact ⟨r, hr, ih.tail (hsr _ _ h)⟩

end Relation

/-- **Words of partial maps are chains of single steps.** Folding a word of partial maps
`g i : α → Option α` from `a` reaches `b` for some word exactly when `b` is joined to `a` by a
chain of single defined steps. -/
theorem List.exists_foldlM_eq_some_iff_reflTransGen {ι α : Type*} {g : ι → α → Option α}
    {a b : α} :
    (∃ w : List ι, w.foldlM (fun p i ↦ g i p) a = some b) ↔
      Relation.ReflTransGen (fun p q ↦ ∃ i, g i p = some q) a b := by
  constructor
  · rintro ⟨w, hw⟩
    induction w generalizing a with
    | nil => exact Option.some.inj hw ▸ .refl
    | cons i w ih =>
      obtain ⟨c, hc, hb⟩ := Option.bind_eq_some_iff.mp hw
      exact .head ⟨i, hc⟩ (ih hb)
  · intro h
    induction h with
    | refl => exact ⟨[], rfl⟩
    | tail _ hstep ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨i, hi⟩ := hstep
      exact ⟨w ++ [i], by simp [List.foldlM_append, hw, hi]⟩
