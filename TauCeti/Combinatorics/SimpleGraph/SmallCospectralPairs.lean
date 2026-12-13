/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Small cospectral pairs: the six-vertex example

Biggs, *Algebraic Graph Theory*, §2f, p. 12, gives `SimpleGraph.cospectralSixFst` and
`SimpleGraph.cospectralSixSnd` as a pair of connected, cospectral, non-isomorphic graphs on six
vertices. Using `Mathlib.Combinatorics.SimpleGraph.Finite`, we compute their degree multisets and
use `SimpleGraph.Iso.map_degree_univ` to prove non-isomorphism. The equality of their
characteristic polynomials is not proved here.
-/

public section

namespace SimpleGraph

/-- The first graph of Biggs's six-vertex cospectral pair: vertex `0` is joined to every other
vertex, with two additional edges `1–2` and `3–4`. -/
def cospectralSixFst : SimpleGraph (Fin 6) :=
  fromRel fun u v ↦ u = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 3 ∧ v = 4)

/-- Adjacency in `cospectralSixFst` is induced by the star and the edges `1–2` and `3–4`. -/
@[simp]
theorem cospectralSixFst_adj_iff {u v : Fin 6} :
    cospectralSixFst.Adj u v ↔
      (u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3))) := by
  simp only [cospectralSixFst, SimpleGraph.fromRel_adj, ne_eq]
  aesop

/-- Adjacency in `cospectralSixFst` is decidable. -/
instance : DecidableRel cospectralSixFst.Adj := fun _ _ ↦
  decidable_of_iff' _ cospectralSixFst_adj_iff

/-- The second graph of Biggs's six-vertex cospectral pair: the complete graph on `0, 1, 2, 3`
without the edge `2–3`, with pendant edges `2–4` and `3–5`. -/
def cospectralSixSnd : SimpleGraph (Fin 6) :=
  fromRel fun u v ↦
    (u < v ∧ v < 4 ∧ ¬ (u = 2 ∧ v = 3)) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 5)

/-- Adjacency in `cospectralSixSnd` is induced by the modified `K₄` and its two pendants. -/
@[simp]
theorem cospectralSixSnd_adj_iff {u v : Fin 6} :
    cospectralSixSnd.Adj u v ↔
      (u ≠ v ∧ ((u < v ∧ v < 4 ∧ ¬ (u = 2 ∧ v = 3)) ∨
        (v < u ∧ u < 4 ∧ ¬ (v = 2 ∧ u = 3)) ∨
        (u = 2 ∧ v = 4) ∨ (v = 2 ∧ u = 4) ∨ (u = 3 ∧ v = 5) ∨ (v = 3 ∧ u = 5))) := by
  simp only [cospectralSixSnd, SimpleGraph.fromRel_adj, ne_eq]
  aesop
/-- Adjacency in `cospectralSixSnd` is decidable. -/
instance : DecidableRel cospectralSixSnd.Adj := fun _ _ ↦
  decidable_of_iff' _ cospectralSixSnd_adj_iff

/-- The multiset of degrees of `cospectralSixFst` is `{5, 2, 2, 2, 2, 1}`. -/
theorem cospectralSixFst_degree_sequence :
    (Finset.univ.val : Multiset (Fin 6)).map (fun v ↦ cospectralSixFst.degree v) =
      ({5, 2, 2, 2, 2, 1} : Multiset ℕ) := by
  decide

/-- The multiset of degrees of `cospectralSixSnd` is `{3, 3, 3, 3, 1, 1}`. -/
theorem cospectralSixSnd_degree_sequence :
    (Finset.univ.val : Multiset (Fin 6)).map (fun v ↦ cospectralSixSnd.degree v) =
      ({3, 3, 3, 3, 1, 1} : Multiset ℕ) := by
  decide

/-- The two six-vertex graphs are not isomorphic because their degree multisets differ. -/
theorem not_nonempty_iso_cospectralSixFst_cospectralSixSnd :
    ¬ Nonempty (cospectralSixFst ≃g cospectralSixSnd) := by
  rintro ⟨e⟩
  have h := e.map_degree_univ
  rw [cospectralSixSnd_degree_sequence, cospectralSixFst_degree_sequence] at h
  exact (by decide : ({3, 3, 3, 3, 1, 1} : Multiset ℕ) ≠ {5, 2, 2, 2, 2, 1}) h

end SimpleGraph
