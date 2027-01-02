/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Small cospectral pairs: the six-vertex example

Biggs, *Algebraic Graph Theory*, §2f, p. 12, gives `SimpleGraph.cospectralSixFst` and
`SimpleGraph.cospectralSixSnd` as a pair of connected, cospectral, non-isomorphic graphs on six
vertices. Both have characteristic polynomial `t⁶ - 7t⁴ - 4t³ + 7t² + 4t - 1`, and hence the same
adjacency spectrum. They are not isomorphic because their degree multisets differ.

## Main results

* `SimpleGraph.charpoly_adjMatrix_cospectralSixFst`,
  `SimpleGraph.charpoly_adjMatrix_cospectralSixSnd`: the common characteristic polynomial.
* `SimpleGraph.adjSpectrum_cospectralSixFst_eq`: the two adjacency spectra are equal.
* `SimpleGraph.cospectralSix`: the two graphs are connected, have the common characteristic
  polynomial, and are not isomorphic.

## References

* N. Biggs, *Algebraic Graph Theory*, §2f, p. 12.
-/

public section

open Polynomial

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

/-- `cospectralSixFst` is connected, since vertex `0` is joined to every other vertex. -/
theorem connected_cospectralSixFst : cospectralSixFst.Connected := by
  decide +kernel

/-- `cospectralSixSnd` is connected. -/
theorem connected_cospectralSixSnd : cospectralSixSnd.Connected := by
  decide +kernel

/-- An integral `6 × 6` matrix has characteristic polynomial `t⁶ - 7t⁴ - 4t³ + 7t² + 4t - 1` as
soon as the two sides agree at the seven integers `-3, …, 3`. -/
private theorem charpoly_eq_of_det_eq {A : Matrix (Fin 6) (Fin 6) ℤ}
    (h : ∀ t ∈ Finset.Icc (-3 : ℤ) 3,
      (Matrix.scalar (Fin 6) t - A).det = t ^ 6 - 7 * t ^ 4 - 4 * t ^ 3 + 7 * t ^ 2 + 4 * t - 1) :
    A.charpoly = X ^ 6 - 7 * X ^ 4 - 4 * X ^ 3 + 7 * X ^ 2 + 4 * X - 1 := by
  refine eq_of_degrees_lt_of_eval_finset_eq (Finset.Icc (-3) 3) ?_ ?_ fun t ht ↦ ?_
  · rw [A.charpoly_degree_eq_dim]
    decide
  · refine lt_of_le_of_lt (b := 6) ?_ (by decide)
    compute_degree
  · rw [Matrix.eval_charpoly, h t ht]
    simp

/-- The values of the two characteristic polynomials at the integers `-3, …, 3`. -/
private theorem det_scalar_sub_adjMatrix_cospectralSix :
    ∀ t ∈ Finset.Icc (-3 : ℤ) 3,
      (Matrix.scalar (Fin 6) t - cospectralSixFst.adjMatrix ℤ).det =
          t ^ 6 - 7 * t ^ 4 - 4 * t ^ 3 + 7 * t ^ 2 + 4 * t - 1 ∧
        (Matrix.scalar (Fin 6) t - cospectralSixSnd.adjMatrix ℤ).det =
          t ^ 6 - 7 * t ^ 4 - 4 * t ^ 3 + 7 * t ^ 2 + 4 * t - 1 := by
  -- Expanding along rows first makes the evaluation much faster than the sum over permutations.
  simp only [Matrix.det_succ_row_zero (n := 5), Matrix.det_succ_row_zero (n := 4),
    Matrix.det_succ_row_zero (n := 3), Matrix.det_fin_three]
  decide +kernel

/-- The characteristic polynomial of `cospectralSixFst` is `t⁶ - 7t⁴ - 4t³ + 7t² + 4t - 1`. -/
theorem charpoly_adjMatrix_cospectralSixFst :
    (cospectralSixFst.adjMatrix ℤ).charpoly =
      X ^ 6 - 7 * X ^ 4 - 4 * X ^ 3 + 7 * X ^ 2 + 4 * X - 1 :=
  charpoly_eq_of_det_eq fun t ht ↦ (det_scalar_sub_adjMatrix_cospectralSix t ht).1

/-- The characteristic polynomial of `cospectralSixSnd` is `t⁶ - 7t⁴ - 4t³ + 7t² + 4t - 1`. -/
theorem charpoly_adjMatrix_cospectralSixSnd :
    (cospectralSixSnd.adjMatrix ℤ).charpoly =
      X ^ 6 - 7 * X ^ 4 - 4 * X ^ 3 + 7 * X ^ 2 + 4 * X - 1 :=
  charpoly_eq_of_det_eq fun t ht ↦ (det_scalar_sub_adjMatrix_cospectralSix t ht).2

/-- **The two six-vertex graphs are cospectral**: they have the same adjacency spectrum. -/
theorem adjSpectrum_cospectralSixFst_eq :
    cospectralSixFst.adjSpectrum = cospectralSixSnd.adjSpectrum := by
  rw [adjSpectrum_eq_roots, adjSpectrum_eq_roots, charpoly_adjMatrix_cospectralSixFst,
    charpoly_adjMatrix_cospectralSixSnd]

/-- **A connected cospectral pair on six vertices.** Both graphs are connected, both have
characteristic polynomial `t⁶ - 7t⁴ - 4t³ + 7t² + 4t - 1`, and they are not isomorphic. -/
theorem cospectralSix :
    cospectralSixFst.Connected ∧ cospectralSixSnd.Connected ∧
      (cospectralSixFst.adjMatrix ℤ).charpoly =
        X ^ 6 - 7 * X ^ 4 - 4 * X ^ 3 + 7 * X ^ 2 + 4 * X - 1 ∧
      (cospectralSixSnd.adjMatrix ℤ).charpoly = (cospectralSixFst.adjMatrix ℤ).charpoly ∧
      IsEmpty (cospectralSixFst ≃g cospectralSixSnd) :=
  ⟨connected_cospectralSixFst, connected_cospectralSixSnd, charpoly_adjMatrix_cospectralSixFst,
    charpoly_adjMatrix_cospectralSixSnd.trans charpoly_adjMatrix_cospectralSixFst.symm,
    not_nonempty_iff.mp not_nonempty_iso_cospectralSixFst_cospectralSixSnd⟩

end SimpleGraph
