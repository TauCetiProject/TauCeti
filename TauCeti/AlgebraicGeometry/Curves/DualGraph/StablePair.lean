/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.DualGraph.Basic

/-!
# The stable-pair order

The moduli stack `Mbar_{g,n}` of stable `n`-pointed curves of genus `g` is indexed by a pair
`(g, n)` of natural numbers, and the normalization of a boundary stratum of `Mbar_{g,n}` is a
product of stacks `Mbar_{g_v,n_v}`, one for each vertex `v` of a stable graph, where `g_v` is the
genus of the vertex and `n_v` the number of its special points: the branches of nodes and the
markings lying on the component. Inductive arguments on the cohomology of these stacks, such as
the boundary exact sequences and the stable-graph transform, run over the order

  `(g', n') ≺ (g, n)` if and only if `g' ≤ g`, `2g' + n' ≤ 2g + n` and `(g', n') ≠ (g, n)`,

which this file defines as `TauCeti.StablePairPrecedes` on all pairs of natural numbers.

## Main results

* `TauCeti.StablePairPrecedes.three_mul_add_lt`: the quantity `3g + n` strictly decreases along
  the order.
* `TauCeti.wellFounded_stablePairPrecedes`: the order is well founded, and it is a strict order
  (the `IsStrictOrder` instance), so it supports well-founded induction.
* `TauCeti.stablePairPrecedes_sub_one`: forgetting a marking gives a smaller pair,
  `(g, n - 1) ≺ (g, n)` for `n > 0`.
* `TauCeti.DualGraph.IsStable.stablePairPrecedes`: every vertex pair `(g_v, n_v)` of a stable dual
  graph with at least one edge precedes the total pair `(g, n)` of the graph. A graph with no edge
  has a single vertex, whose pair is the total pair, so the hypothesis on edges cannot be dropped.

## References

* J. Bergström, C. Faber and S. Payne, *Polynomial point counts and odd cohomology vanishing on
  moduli spaces of stable curves*, Ann. of Math. 199 (2024), Notation 4.1.
* S. Canning, H. Larson and S. Payne, *Extensions of tautological rings and motivic structures in
  the cohomology of `Mbar_{g,n}`*, Forum Math. Pi 12 (2024), §2.1.
-/

public section

namespace TauCeti

/-- The **stable-pair order** on pairs `(g, n)` of natural numbers, read as a genus and a number of
markings: `(g', n')` precedes `(g, n)` when `g' ≤ g`, `2g' + n' ≤ 2g + n` and the two pairs are
different. Every vertex of a stable graph with at least one edge precedes the total pair
(`TauCeti.DualGraph.IsStable.stablePairPrecedes`), and the order is well founded
(`TauCeti.wellFounded_stablePairPrecedes`). -/
def StablePairPrecedes (p q : ℕ × ℕ) : Prop :=
  p.1 ≤ q.1 ∧ 2 * p.1 + p.2 ≤ 2 * q.1 + q.2 ∧ p ≠ q

lemma stablePairPrecedes_iff {p q : ℕ × ℕ} :
    StablePairPrecedes p q ↔ p.1 ≤ q.1 ∧ 2 * p.1 + p.2 ≤ 2 * q.1 + q.2 ∧ p ≠ q :=
  Iff.rfl

/-- A pair precedes another exactly when neither of `g` and `2g + n` increases and one of them
strictly decreases. -/
lemma stablePairPrecedes_iff_lt_or_lt {p q : ℕ × ℕ} :
    StablePairPrecedes p q ↔ p.1 ≤ q.1 ∧ 2 * p.1 + p.2 ≤ 2 * q.1 + q.2 ∧
      (p.1 < q.1 ∨ 2 * p.1 + p.2 < 2 * q.1 + q.2) := by
  obtain ⟨g', n'⟩ := p
  obtain ⟨g, n⟩ := q
  simp only [stablePairPrecedes_iff, ne_eq, Prod.mk.injEq]
  omega

/-- The quantity `3g + n` strictly decreases along the stable-pair order. -/
lemma StablePairPrecedes.three_mul_add_lt {p q : ℕ × ℕ} (h : StablePairPrecedes p q) :
    3 * p.1 + p.2 < 3 * q.1 + q.2 := by
  rw [stablePairPrecedes_iff_lt_or_lt] at h
  omega

/-- No pair precedes itself. -/
@[simp] lemma not_stablePairPrecedes_self (p : ℕ × ℕ) : ¬StablePairPrecedes p p :=
  fun h ↦ h.2.2 rfl

/-- The stable-pair order is transitive. -/
lemma StablePairPrecedes.trans {p q r : ℕ × ℕ} (hpq : StablePairPrecedes p q)
    (hqr : StablePairPrecedes q r) : StablePairPrecedes p r := by
  rw [stablePairPrecedes_iff_lt_or_lt] at hpq hqr ⊢
  omega

instance : IsStrictOrder (ℕ × ℕ) StablePairPrecedes where
  irrefl := not_stablePairPrecedes_self
  trans _ _ _ := StablePairPrecedes.trans

/-- The stable-pair order is well founded: `3g + n` strictly decreases along it. -/
instance wellFounded_stablePairPrecedes : WellFounded StablePairPrecedes :=
  Subrelation.wf StablePairPrecedes.three_mul_add_lt
    (InvImage.wf (fun p : ℕ × ℕ ↦ 3 * p.1 + p.2) wellFounded_lt)

/-- Forgetting a marking gives a smaller pair: `(g, n - 1)` precedes `(g, n)` when `n > 0`. -/
lemma stablePairPrecedes_sub_one (g : ℕ) {n : ℕ} (hn : 0 < n) :
    StablePairPrecedes (g, n - 1) (g, n) := by
  rw [stablePairPrecedes_iff_lt_or_lt]
  omega

namespace DualGraph

variable {ι : Type*} {G : DualGraph ι}

/-- **Vertex pairs precede the total pair.** In a stable graph of arithmetic genus `g` with `n`
markings and at least one edge, every vertex of genus `g_v` with `n_v` special points (branches of
nodes and markings) satisfies `(g_v, n_v) ≺ (g, n)`. Without edges the only vertex has pair
`(g, n)`, so the conclusion fails. -/
theorem IsStable.stablePairPrecedes [Fintype ι] (hG : G.IsStable) [Nonempty G.Edge]
    (v : G.Vertex) :
    StablePairPrecedes (G.genus v, G.valence v + G.numMarkings v)
      (G.arithmeticGenus, Fintype.card ι) := by
  have hle := hG.two_mul_genus_add_valence_add_numMarkings_add_card_vertex_le v
  have hgenus := G.genus_add_firstBetti_le_arithmeticGenus v
  have hbetti := G.firstBetti_add_card_vertex
  have hedge : 0 < Fintype.card G.Edge := Fintype.card_pos
  have hcard : 0 < Fintype.card G.Vertex := Fintype.card_pos
  rw [stablePairPrecedes_iff_lt_or_lt]
  omega

end DualGraph

end TauCeti
