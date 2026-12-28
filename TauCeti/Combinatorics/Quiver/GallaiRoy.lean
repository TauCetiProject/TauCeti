/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import TauCeti.Combinatorics.Quiver.UnderlyingGraph
public import TauCeti.Combinatorics.Quiver.Vertices
import Mathlib.Order.Zorn
import TauCeti.Logic.Relation

/-!
# The theorem of Gallai, Roy and Vitaver

If no path without repeated vertices in a quiver has `k` arrows, then the simple graph underlying
the quiver can be coloured with `k` colours. No finiteness is assumed. Loops play no role: the
underlying graph forgets them, and a loop never lies on a path without repeated vertices.

## Main statements

* `TauCeti.Quiver.colorable_underlyingGraph_of_forall_length_lt`: if every path without repeated
  vertices has fewer than `k` arrows, the underlying graph is `k`-colourable.
* `TauCeti.Quiver.isGreatest_nodupPathLengths_of_not_colorable`: if the underlying graph is
  not `k`-colourable, an upper bound of `k` arrows on paths without repeated vertices is attained.
* `TauCeti.Quiver.exists_path_chromaticNumber_underlyingGraph_le`: a nonempty quiver whose
  underlying graph is colourable with finitely many colours has a path without repeated vertices
  with at least as many vertices as the chromatic number of its underlying graph.

## Implementation notes

The colouring follows the proof of Bondy and Murty, which removes a minimal set of arrows whose
removal leaves no cycle. Here Zorn's lemma provides the complement: a maximal subrelation `S`
without cycles of the relation that holds of `a` and `b` when some arrow runs from `a` to `b`.
Each vertex `a` is coloured by the number of edges of a longest `S`-chain starting at `a`; it is
less than `k`, since an `S`-chain repeats no vertex and so traces a path without repeated
vertices. The colour strictly decreases along an edge of `S`, and every arrow outside `S` closes
an `S`-cycle, so its target reaches its source by an `S`-chain. Either way the two ends of an
arrow get different colours.

## References

* T. Gallai, *On directed paths and circuits*, 1968; B. Roy, *Nombre chromatique et plus longs
  chemins d'un graphe*, 1967; L. M. Vitaver, *Determination of minimal coloring of vertices of a
  graph by means of Boolean powers of the incidence matrix*, 1962.
* J. A. Bondy and U. S. R. Murty, *Graph Theory with Applications*, Theorem 10.1 and its proof.
-/

public section

namespace TauCeti.Quiver

open _root_.Quiver Relation

universe u v

variable {V : Type u} [_root_.Quiver.{v} V] {k : ℕ}

/-- A subrelation `S` of the arrow relation without cycles carries a function into `Fin k` that
strictly decreases along its edges, once every path without repeated vertices has fewer than `k`
arrows: the number of edges of a longest `S`-chain from a vertex. -/
private theorem exists_lt_of_forall_not_transGen_self
    (h : ∀ (a b : V) (p : Path a b), p.vertices.Nodup → p.length < k) {S : V → V → Prop}
    (hS : ∀ a b, S a b → Nonempty (a ⟶ b)) (hcyc : ∀ a, ¬TransGen S a a) :
    ∃ g : V → Fin k, ∀ a b, S a b → g b < g a := by
  -- An `S`-chain repeats no vertex, so it traces a path without repeated vertices.
  have hbound (a : V) (l : List V) (hl : (a :: l).IsChain S) : l.length < k := by
    have hnodup : (a :: l).Pairwise (· ≠ ·) :=
      (hl.imp fun _ _ ↦ TransGen.single).pairwise.imp fun {x _} hxy hxy' ↦ by
        subst hxy'
        exact hcyc x hxy
    obtain ⟨b, p, hp⟩ := Path.exists_vertices_eq_of_isChain (hl.imp fun _ _ ↦ hS _ _)
    have hlen := p.vertices_length
    rw [hp, List.length_cons] at hlen
    have := h a b p (hp ▸ hnodup)
    omega
  let lengths (a : V) : Set ℕ := {n | ∃ l : List V, (a :: l).IsChain S ∧ l.length = n}
  have hbdd (a : V) : BddAbove (lengths a) :=
    ⟨k, by rintro _ ⟨l, hl, rfl⟩; exact (hbound a l hl).le⟩
  have hmem (a : V) : sSup (lengths a) ∈ lengths a :=
    Nat.sSup_mem ⟨0, [], List.isChain_singleton a, rfl⟩ (hbdd a)
  refine ⟨fun a ↦ ⟨sSup (lengths a), ?_⟩, fun a b hab ↦ ?_⟩
  · obtain ⟨l, hl, hl'⟩ := hmem a
    exact hl' ▸ hbound a l hl
  · obtain ⟨l, hl, hl'⟩ := hmem b
    rw [Fin.mk_lt_mk, ← hl']
    exact le_csSup (hbdd a) ⟨b :: l, hl.cons_cons hab, rfl⟩

/-- **The theorem of Gallai, Roy and Vitaver.** If every path without repeated vertices in a quiver
has fewer than `k` arrows, then the simple graph underlying the quiver is `k`-colourable. -/
theorem colorable_underlyingGraph_of_forall_length_lt
    (h : ∀ (a b : V) (p : Path a b), p.vertices.Nodup → p.length < k) :
    (underlyingGraph V).Colorable k := by
  -- A maximal subrelation `S` of the arrow relation without cycles.
  obtain ⟨S, hS⟩ := zorn_le₀
    {S : V → V → Prop | (∀ a b, S a b → Nonempty (a ⟶ b)) ∧ ∀ a, ¬TransGen S a a}
    fun c hc hchain ↦ ⟨fun a b ↦ ∃ r ∈ c, r a b,
      ⟨fun a b ⟨r, hr, hab⟩ ↦ (hc hr).1 a b hab, fun a ha ↦
        let ⟨r, hr, ha⟩ := ha.exists_mem_of_isChain hchain
        (hc hr).2 a ha⟩,
      fun r hr a b hab ↦ ⟨r, hr, hab⟩⟩
  obtain ⟨g, hg⟩ := exists_lt_of_forall_not_transGen_self h hS.prop.1 hS.prop.2
  -- By maximality, the target of an arrow outside `S` reaches its source by an `S`-chain.
  have hback (a b : V) (e : Nonempty (a ⟶ b)) (hab : ¬S a b) : ReflTransGen S b a := by
    by_contra hba
    refine hab (hS.2 (y := fun x y ↦ S x y ∨ x = a ∧ y = b) ⟨fun x y hxy ↦ ?_, fun x hx ↦ ?_⟩
      (fun _ _ ↦ Or.inl) a b (Or.inr ⟨rfl, rfl⟩))
    · rcases hxy with hxy | ⟨rfl, rfl⟩
      exacts [hS.prop.1 x y hxy, e]
    · rcases transGen_or_eq_and_eq_iff.mp hx with hx | ⟨hxa, hbx⟩
      exacts [hS.prop.2 x hx, hba (hbx.trans hxa)]
  have hne (a b : V) (e : Nonempty (a ⟶ b)) (hab : a ≠ b) : g a ≠ g b := by
    by_cases hS' : S a b
    · exact (hg a b hS').ne'
    · exact ((hback a b e hS').lt_of_forall_ne (fun x y hxy _ ↦ hg x y hxy) hab).ne
  refine ⟨.mk g fun {a b} hab ↦ ?_⟩
  obtain ⟨hab, e | e⟩ := underlyingGraph_adj.mp hab
  exacts [hne a b e hab, (hne b a e hab.symm).symm]

/-- If the underlying graph is not `k`-colourable and every path without repeated vertices has
at most `k` arrows, then the maximum length of such a path is `k`. -/
theorem isGreatest_nodupPathLengths_of_not_colorable (hk : ¬(underlyingGraph V).Colorable k)
    (bound : ∀ (a b : V) (p : Path a b), p.vertices.Nodup → p.length ≤ k) :
    IsGreatest (nodupPathLengths V) k := by
  constructor
  · by_contra h
    apply hk
    refine colorable_underlyingGraph_of_forall_length_lt fun a b p hp ↦
      (bound a b p hp).lt_of_ne ?_
    exact fun he ↦ h (mem_nodupPathLengths_iff.mpr ⟨a, b, p, hp, he⟩)
  · intro n hn
    obtain ⟨a, b, p, hp, rfl⟩ := mem_nodupPathLengths_iff.mp hn
    exact bound a b p hp

/-- **Long paths in a quiver.** A nonempty quiver whose underlying graph is colourable with finitely
many colours has a path without repeated vertices whose number of vertices is at least the
chromatic number of its underlying graph. No finiteness of the vertex type is assumed; a finite
quiver satisfies the hypothesis by `SimpleGraph.colorable_chromaticNumber_of_fintype`. -/
theorem exists_path_chromaticNumber_underlyingGraph_le [Nonempty V] {n : ℕ}
    (hG : (underlyingGraph V).Colorable n) :
    ∃ (a b : V) (p : Path a b), p.vertices.Nodup ∧
      (underlyingGraph V).chromaticNumber ≤ p.vertices.length := by
  -- The chromatic number is `m + 1` for a natural number `m`, and the graph is not `m`-colourable.
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (hG.chromaticNumber_le.trans_lt (ENat.natCast_lt_top n)).ne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := k) (by
    rintro rfl
    simpa [← hk] using hG.chromaticNumber_pos)
  have hm : ¬(underlyingGraph V).Colorable m :=
    (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mp
      (hk.symm.trans (Nat.cast_succ m))).2
  -- So, by the theorem of Gallai, Roy and Vitaver, some path has at least `m` arrows.
  contrapose! hm
  exact colorable_underlyingGraph_of_forall_length_lt fun a b p hp ↦ by
    simpa [← hk, p.vertices_length] using hm a b p hp

end TauCeti.Quiver
