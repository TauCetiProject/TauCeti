/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty.Finite
public import TauCeti.ModelTheory.BackAndForth.Graph
public import TauCeti.ModelTheory.BackAndForth.Karp
public import TauCeti.ModelTheory.Complexity

/-!
# First-order agreement of graphs with bounded extension

A graph has the extension property up to `d` (`SimpleGraph.HasExtensionPropertyUpTo`) when every
request of at most `d` vertices, some to be adjacent to a new vertex and the others not, has a
witness. Between two such graphs, a tuple of `m` vertices and a tuple of the same equalities and
adjacencies can be played against each other for `q` further rounds of the Ehrenfeucht game as
long as `m + q ≤ d + 1`: a vertex repeating an entry of the tuple is answered by the matching
entry, and any other vertex by a witness of the request recording its adjacencies to the at most
`m + q - 1 ≤ d` vertices played so far. So the two tuples are back-and-forth equivalent at level
`q` (`SimpleGraph.bfEquiv_of_hasExtensionPropertyUpTo`), and agree on every first-order formula
of quantifier rank at most `q`.

In particular two graphs with the extension property up to `d` satisfy the same first-order
sentences of quantifier rank at most `d + 1`
(`SimpleGraph.realize_sentence_iff_of_hasExtensionPropertyUpTo`). This rank is sharp: a single
vertex and an edge both have the extension property up to `0`, but only the edge satisfies
`∃ x y, Adj(x, y)`, of rank `2`. It is the deterministic half of the zero–one law for random
graphs: a random graph has the extension property up to `d` with probability tending to one, so
the truth of each sentence of rank at most `d + 1` in it tends to its truth in the Rado graph.

## Main results

* `SimpleGraph.HasExtensionPropertyUpTo.exists_sameAtomicType_snoc`: a one-point extension of a
  tuple of at most `d` vertices is matched in a graph with the extension property up to `d`;
  `SimpleGraph.HasExtensionProperty.exists_sameAtomicType_snoc` is its form for the full extension
  property.
* `SimpleGraph.bfEquiv_of_hasExtensionPropertyUpTo`: tuples of length `m` with the same atomic type
  are back-and-forth equivalent at level `q` when `m + q ≤ d + 1`.
* `SimpleGraph.realize_iff_of_hasExtensionPropertyUpTo` and
  `SimpleGraph.realize_formula_iff_of_hasExtensionPropertyUpTo`: such tuples, in the bound
  positions or as values of the free variables, satisfy the same formulas of rank `r` with
  `m + r ≤ d + 1`.
* `SimpleGraph.realize_sentence_iff_of_hasExtensionPropertyUpTo`: two graphs with the extension
  property up to `d` satisfy the same sentences of rank at most `d + 1`.

## References

* Joel Spencer, *The Strange Logic of Random Graphs*, Springer, 2001, Theorem 2.2.3 and
  Theorems 2.3.1–2.3.2.
* Ronald Fagin, *Probabilities on finite models*, J. Symbolic Logic 41 (1976), 50–58.
-/

public section

universe u u' o

open FirstOrder FirstOrder.Language Fin TauCeti

variable {V : Type u} {W : Type u'}

namespace SimpleGraph

variable {G : SimpleGraph V} {H : SimpleGraph W} {d : ℕ}

variable (G) in
/-- If `H` has the extension property up to `d`, tuples of at most `d` vertices of `G` and `H`
with the same atomic type have matching one-point extensions on the `G` side. -/
theorem HasExtensionPropertyUpTo.exists_sameAtomicType_snoc (hH : H.HasExtensionPropertyUpTo d)
    {n : ℕ} (hn : n ≤ d) {a : Fin n → V} {b : Fin n → W}
    (h : letI := G.structure; letI := H.structure; SameAtomicType (L := Language.graph) a b)
    (x : V) :
    ∃ y : W, letI := G.structure; letI := H.structure
      SameAtomicType (L := Language.graph) (snoc a x) (snoc b y) := by
  let := G.structure
  let := H.structure
  by_cases hx : ∃ i, a i = x
  · -- An old vertex is answered by the matching old vertex.
    obtain ⟨i, rfl⟩ := hx
    refine ⟨b i, ?_⟩
    simpa only [comp_snoc, Function.comp_id] using h.comp (snoc id i)
  push Not at hx
  -- A new vertex is answered by a witness of its adjacency pattern to the tuple.
  obtain ⟨heq, hadj⟩ := (sameAtomicType_iff G H a b).mp h
  obtain ⟨y, hyne, hyadj⟩ := hH.exists_adj_iff b (fun i => G.Adj x (a i))
    (fun i j hij => by rw [(heq i j).mpr hij]) (by simpa using hn)
  refine ⟨y, (sameAtomicType_iff G H _ _).mpr ⟨fun i j => ?_, fun i j => ?_⟩⟩
  · induction i using lastCases <;> induction j using lastCases <;>
      simp [heq, hx, (hx _).symm, hyne, (hyne _).symm]
  · induction i using lastCases <;> induction j using lastCases <;>
      simp [hadj, hyadj, G.adj_comm _ x, H.adj_comm _ y]

variable (G) in
/-- If `H` has the extension property, tuples of vertices of `G` and `H` with the same atomic type
have matching one-point extensions on the `G` side. -/
theorem HasExtensionProperty.exists_sameAtomicType_snoc (hH : H.HasExtensionProperty) {n : ℕ}
    {a : Fin n → V} {b : Fin n → W}
    (h : letI := G.structure; letI := H.structure; SameAtomicType (L := Language.graph) a b)
    (x : V) :
    ∃ y : W, letI := G.structure; letI := H.structure
      SameAtomicType (L := Language.graph) (snoc a x) (snoc b y) :=
  (hH.hasExtensionPropertyUpTo n).exists_sameAtomicType_snoc G le_rfl h x

/-- **The extension strategy.** Between graphs with the extension property up to `d`, tuples of
length `m` with the same atomic type are back-and-forth equivalent at level `q` whenever
`m + q ≤ d + 1`. -/
theorem bfEquiv_of_hasExtensionPropertyUpTo (hG : G.HasExtensionPropertyUpTo d)
    (hH : H.HasExtensionPropertyUpTo d) {m q : ℕ} (hmq : m + q ≤ d + 1) {a : Fin m → V}
    {b : Fin m → W}
    (h : letI := G.structure; letI := H.structure; SameAtomicType (L := Language.graph) a b) :
    letI := G.structure; letI := H.structure
    BFEquiv (L := Language.graph) (q : Ordinal.{o}) m a b := by
  let := G.structure
  let := H.structure
  induction q generalizing m with
  | zero => exact BFEquiv.zero.mpr h
  | succ q ih =>
    -- Each round answers the new vertex by `exists_sameAtomicType_snoc` and recurses on the
    -- extended tuples, which have one entry more and one round less.
    have hm : m ≤ d := by omega
    rw [Nat.cast_add_one, BFEquiv.add_one]
    refine ⟨ih (by omega) h, fun x => ?_, fun y => ?_⟩
    · obtain ⟨y, hy⟩ := hH.exists_sameAtomicType_snoc G hm h x
      exact ⟨y, ih (by omega) hy⟩
    · obtain ⟨x, hx⟩ := hG.exists_sameAtomicType_snoc H hm h.symm y
      exact ⟨x, ih (by omega) hx.symm⟩

/-- Between graphs with the extension property up to `d`, tuples of length `m` with the same
atomic type, placed in the bound positions, satisfy the same formulas of quantifier rank `r` with
`m + r ≤ d + 1`. -/
theorem realize_iff_of_hasExtensionPropertyUpTo (hG : G.HasExtensionPropertyUpTo d)
    (hH : H.HasExtensionPropertyUpTo d) {m : ℕ} (φ : Language.graph.BoundedFormula Empty m)
    (hφ : m + φ.foRank ≤ d + 1) {a : Fin m → V} {b : Fin m → W}
    (h : letI := G.structure; letI := H.structure; SameAtomicType (L := Language.graph) a b)
    (v : Empty → V) (w : Empty → W) :
    letI := G.structure; letI := H.structure
    φ.Realize v a ↔ φ.Realize w b := by
  let := G.structure
  let := H.structure
  rw [← BoundedFormula.realize_toInf (ι := PUnit.{1}),
    ← BoundedFormula.realize_toInf (ι := PUnit.{1})]
  exact (bfEquiv_of_hasExtensionPropertyUpTo.{u, u', 0} hG hH hφ h).realize_iff_of_qrank_le _
    (by simp) v w

/-- Between graphs with the extension property up to `d`, tuples of length `m` with the same
atomic type satisfy the same formulas in `m` free variables of quantifier rank `r` with
`m + r ≤ d + 1`. -/
theorem realize_formula_iff_of_hasExtensionPropertyUpTo (hG : G.HasExtensionPropertyUpTo d)
    (hH : H.HasExtensionPropertyUpTo d) {m : ℕ} (φ : Language.graph.Formula (Fin m))
    (hφ : m + φ.foRank ≤ d + 1) {a : Fin m → V} {b : Fin m → W}
    (h : letI := G.structure; letI := H.structure; SameAtomicType (L := Language.graph) a b) :
    letI := G.structure; letI := H.structure
    φ.Realize a ↔ φ.Realize b := by
  let := G.structure
  let := H.structure
  -- Move the free variables to the bound positions, which preserves the rank.
  rw [← Formula.realize_relabel_sumInr (v := Empty.elim),
    ← Formula.realize_relabel_sumInr (v := Empty.elim)]
  exact realize_iff_of_hasExtensionPropertyUpTo hG hH _
    (by rwa [BoundedFormula.foRank_relabel]) h _ _

/-- **Rank agreement.** Two graphs with the extension property up to `d` satisfy the same
first-order sentences of quantifier rank at most `d + 1`. -/
theorem realize_sentence_iff_of_hasExtensionPropertyUpTo (hG : G.HasExtensionPropertyUpTo d)
    (hH : H.HasExtensionPropertyUpTo d) (φ : Language.graph.Sentence) (hφ : φ.foRank ≤ d + 1) :
    @Sentence.Realize Language.graph V G.structure φ ↔
      @Sentence.Realize Language.graph W H.structure φ := by
  let := G.structure
  let := H.structure
  have h : SameAtomicType (L := Language.graph) (default : Fin 0 → V) (default : Fin 0 → W) :=
    (sameAtomicType_iff G H _ _).mpr ⟨finZeroElim, finZeroElim⟩
  simp only [Sentence.Realize, Formula.Realize]
  exact realize_iff_of_hasExtensionPropertyUpTo hG hH φ (by omega) h _ _

end SimpleGraph
