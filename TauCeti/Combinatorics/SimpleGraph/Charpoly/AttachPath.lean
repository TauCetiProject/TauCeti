/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Combinatorics.SimpleGraph.AttachPath
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Charpoly
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Copy
import TauCeti.Combinatorics.SimpleGraph.Charpoly.SpanningSubgraph
import TauCeti.Combinatorics.SimpleGraph.Charpoly.Sum
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Charpoly
import TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility

/-!
# Pendant paths: characteristic polynomials and grafting

Write `χ_G` for the characteristic polynomial of the adjacency matrix of a finite simple graph
`G`, `G - w` for the graph induced on the vertices other than `w`, and `Sₙ` for the rescaled
Chebyshev polynomials of the second kind (`S₀ = 1`, `S₁ = X`, `Sₙ₊₂ = X Sₙ₊₁ - Sₙ`, and
`S₋₁ = 0`), which are the characteristic polynomials of the paths. Attaching a pendant path of `k`
vertices at `w` (`SimpleGraph.attachPath`) gives, over any commutative ring,
`χ = Sₖ χ_G - Sₖ₋₁ χ_{G - w}`, and attaching two pendant paths of `k` and `l` vertices at `w`
gives the graph `G(k, l)` with
`χ_{G(k, l)} = Sₖ Sₗ χ_G - (Sₖ₋₁ Sₗ + Sₖ Sₗ₋₁) χ_{G - w}`.
Moving one vertex from the second path to the first changes it by
`χ_{G(k + 1, l)} - χ_{G(k, l + 1)} = S_{k-l-1} (X χ_{G - w} - χ_G)`.

If `G` is connected with at least two vertices, `X χ_{G - w} - χ_G` is the difference of the
characteristic polynomials of the proper spanning subgraph of `G` that isolates `w` and of `G`, so
it is positive from the index `θ₁(G)` on; and `S_{k-l-1}` is positive beyond the index of a path
that `G(k, l + 1)` contains. Hence, for `l < k`, `χ_{G(k + 1, l)}` is positive from the index of
`G(k, l + 1)` on, and **grafting** lowers the index: `θ₁(G(k + 1, l)) < θ₁(G(k, l + 1))`. In
words, of two pendant paths at the same vertex, moving a vertex from the shorter to the longer
strictly decreases the largest adjacency eigenvalue. This is the step by which a tree that is not
a path is transformed, with decreasing index, into the path on the same number of vertices.

## Main results

* `SimpleGraph.charpoly_adjMatrix_attachPath`: `χ = Sₖ χ_G - Sₖ₋₁ χ_{G - w}` for one pendant
  path.
* `SimpleGraph.charpoly_adjMatrix_induce_compl_attachPath`: deleting `w` from `G` with a pendant
  path at `w` leaves `G - w` and a path, so `χ = Sₖ χ_{G - w}`.
* `SimpleGraph.charpoly_adjMatrix_attachPath_attachPath`: the characteristic polynomial of
  `G(k, l)`.
* `SimpleGraph.charpoly_adjMatrix_attachPath_attachPath_sub`:
  `χ_{G(k + 1, l)} - χ_{G(k, l + 1)} = S_{k-l-1} (X χ_{G - w} - χ_G)`.
* `SimpleGraph.Connected.largestEigenvalue_attachPath_attachPath_lt`: for connected `G` with at
  least two vertices and `l < k`, `θ₁(G(k + 1, l)) < θ₁(G(k, l + 1))`.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  LMS Student Texts 75, Cambridge University Press (2010), Theorem 8.1.20, pp. 238–239.
* D. Stevanović, *Spectral Radius of Graphs*, Academic Press (2015), Lemma 1.29(i), p. 20.
* Q. Li and K. Feng, On the largest eigenvalue of a graph, *Acta Math. Appl. Sinica* 2 (1979),
  167–175.
-/

public section

open Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable (w : V)

/-- With an empty pendant path, `G.attachPath w 0` has the characteristic polynomial of `G`. -/
private theorem charpoly_adjMatrix_attachPath_zero (R : Type*) [CommRing R] :
    ((G.attachPath w 0).adjMatrix R).charpoly = (G.adjMatrix R).charpoly := by
  let e : G ≃g G.attachPath w 0 :=
    { (Equiv.sumEmpty V (Fin 0)).symm with map_rel_iff' := by simp }
  exact (e.charpoly_adjMatrix_eq R).symm

/-- **One pendant path.** Over any commutative ring, attaching a pendant path of `k` vertices at
`w` gives the characteristic polynomial `Sₖ χ_G - Sₖ₋₁ χ_{G - w}`, where `G - w` is the graph
induced on `{w}ᶜ` and `Sₙ` is the rescaled Chebyshev polynomial of the second kind. -/
theorem charpoly_adjMatrix_attachPath (R : Type*) [CommRing R] (k : ℕ) :
    ((G.attachPath w k).adjMatrix R).charpoly =
      Chebyshev.S R k * (G.adjMatrix R).charpoly -
        Chebyshev.S R (k - 1 : ℤ) * ((G.induce ({w}ᶜ : Set V)).adjMatrix R).charpoly := by
  induction k using Nat.twoStepInduction with
  | zero => simp [charpoly_adjMatrix_attachPath_zero]
  | one =>
    -- The far end `inr 0` is a leaf hanging from `w`.
    have hadj : (G.attachPath w 1).Adj (.inl w) (.inr (Fin.last 0)) := by simp
    let f : G.induce ({w}ᶜ : Set V) ↪g G.attachPath w 1 :=
      (Embedding.attachPathInl G w 1).comp (Embedding.induce _)
    rw [charpoly_adjMatrix_of_leaf _ R hadj degree_attachPath_inr_last,
      (Embedding.attachPathCastLE G w 1 zero_le_one).charpoly_adjMatrix_induce_of_range_eq R,
      f.charpoly_adjMatrix_induce_of_range_eq R, charpoly_adjMatrix_attachPath_zero]
    · simp
    · ext (a | i)
      · simp [f]
      · simp [f, Fin.fin_one_eq_zero i]
    · ext (a | i)
      · simp
      · simp [Fin.fin_one_eq_zero i]
  | more k ih₀ ih₁ =>
    -- The far end `inr (k + 1)` is a leaf hanging from `inr k`.
    have hadj : (G.attachPath w (k + 2)).Adj (.inr ⟨k, by omega⟩) (.inr (Fin.last (k + 1))) := by
      simp [pathGraph_adj]
    rw [charpoly_adjMatrix_of_leaf _ R hadj degree_attachPath_inr_last,
      (Embedding.attachPathCastLE G w (k + 2) (j := k + 1)
        (by omega)).charpoly_adjMatrix_induce_of_range_eq R,
      (Embedding.attachPathCastLE G w (k + 2) (j := k)
        (by omega)).charpoly_adjMatrix_induce_of_range_eq R,
      ih₀, ih₁]
    · have h₁ := Chebyshev.S_add_two R k
      have h₂ := Chebyshev.S_add_two R (k - 1)
      push_cast
      rw [show (k : ℤ) + 1 - 1 = k by ring, show (k : ℤ) + 2 - 1 = k - 1 + 2 by ring, h₁, h₂,
        show (k : ℤ) - 1 + 1 = k by ring]
      ring
    all_goals
      ext (a | i)
      · simp
      · have := i.isLt
        simp only [Set.mem_range, Embedding.coe_attachPathCastLE, Sum.exists, Sum.map_inl,
          reduceCtorEq, exists_false, Sum.map_inr, Sum.inr.injEq, false_or, Set.mem_compl_iff,
          Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.val_castLE, Fin.val_last]
        constructor
        · rintro ⟨j, hj⟩
          have := j.isLt
          omega
        · intro h
          exact ⟨⟨i, by omega⟩, rfl⟩

/-- Deleting the attachment vertex `w` from `G` with a pendant path of `k` vertices at `w` leaves
the disjoint union of `G - w` and the path on `k` vertices, so over any commutative ring its
characteristic polynomial is `Sₖ χ_{G - w}`. -/
theorem charpoly_adjMatrix_induce_compl_attachPath (R : Type*) [CommRing R] (k : ℕ) :
    (((G.attachPath w k).induce ({.inl w}ᶜ : Set (V ⊕ Fin k))).adjMatrix R).charpoly =
      Chebyshev.S R k * ((G.induce ({w}ᶜ : Set V)).adjMatrix R).charpoly := by
  let f : G.induce ({w}ᶜ : Set V) ⊕g pathGraph k ↪g G.attachPath w k :=
    { toFun := Sum.map (↑) id
      inj' := Sum.map_injective.2 ⟨Subtype.val_injective, Function.injective_id⟩
      map_rel_iff' := by
        rintro (⟨a, ha : a ≠ w⟩ | i) (⟨b, hb : b ≠ w⟩ | j) <;> simp_all }
  rw [f.charpoly_adjMatrix_induce_of_range_eq R, charpoly_adjMatrix_sum,
    charpoly_adjMatrix_pathGraph, mul_comm]
  ext (a | i) <;> simp [f]

/-- **Two pendant paths.** Over any commutative ring, the graph `G(k, l)` obtained by attaching
pendant paths of `k` and `l` vertices at `w` has the characteristic polynomial
`Sₖ Sₗ χ_G - (Sₖ₋₁ Sₗ + Sₖ Sₗ₋₁) χ_{G - w}`. -/
theorem charpoly_adjMatrix_attachPath_attachPath (R : Type*) [CommRing R] (k l : ℕ) :
    (((G.attachPath w k).attachPath (.inl w) l).adjMatrix R).charpoly =
      Chebyshev.S R k * Chebyshev.S R l * (G.adjMatrix R).charpoly -
        (Chebyshev.S R (k - 1 : ℤ) * Chebyshev.S R l +
            Chebyshev.S R k * Chebyshev.S R (l - 1 : ℤ)) *
          ((G.induce ({w}ᶜ : Set V)).adjMatrix R).charpoly := by
  rw [charpoly_adjMatrix_attachPath, charpoly_adjMatrix_attachPath,
    charpoly_adjMatrix_induce_compl_attachPath]
  ring

/-- **Moving a vertex between two pendant paths.** Over any commutative ring, moving one vertex
from the second pendant path of `G(k, l + 1)` to the first changes the characteristic polynomial
by `χ_{G(k + 1, l)} - χ_{G(k, l + 1)} = S_{k-l-1} (X χ_{G - w} - χ_G)`. -/
theorem charpoly_adjMatrix_attachPath_attachPath_sub (R : Type*) [CommRing R] (k l : ℕ) :
    (((G.attachPath w (k + 1)).attachPath (.inl w) l).adjMatrix R).charpoly -
        (((G.attachPath w k).attachPath (.inl w) (l + 1)).adjMatrix R).charpoly =
      Chebyshev.S R ((k : ℤ) - l - 1) *
        (X * ((G.induce ({w}ᶜ : Set V)).adjMatrix R).charpoly - (G.adjMatrix R).charpoly) := by
  rw [charpoly_adjMatrix_attachPath_attachPath, charpoly_adjMatrix_attachPath_attachPath]
  push_cast
  rw [add_sub_cancel_right, add_sub_cancel_right]
  set a : ℤ := (k : ℤ)
  set b : ℤ := (l : ℤ)
  -- Two consequences of `Sₘ Sₙ₊₁ - Sₘ₊₁ Sₙ = S_{m-n-1}` give the coefficients of `χ_G` and
  -- `χ_{G - w}`.
  have hc := Chebyshev.S_mul_S_add_one_sub_S_add_one_mul_S R a b
  have hd₁ := Chebyshev.S_mul_S_add_one_sub_S_add_one_mul_S R (a - 1) b
  have hd₂ := Chebyshev.S_mul_S_add_one_sub_S_add_one_mul_S R a (b - 1)
  have hS := Chebyshev.S_add_one R (a - b - 1)
  rw [sub_add_cancel, show a - 1 - b - 1 = a - b - 1 - 1 by ring] at hd₁
  rw [sub_add_cancel, show a - (b - 1) - 1 = a - b - 1 + 1 by ring] at hd₂
  linear_combination -(G.adjMatrix R).charpoly * hc +
    ((G.induce ({w}ᶜ : Set V)).adjMatrix R).charpoly * (hd₁ + hd₂ + hS)

/-- The rescaled Chebyshev polynomial `Sⱼ`, the characteristic polynomial of the path on `j`
vertices, is positive from the index of the path on `j + 1` vertices on. -/
private theorem eval_S_pos {j : ℕ} {x : ℝ} (hx : (pathGraph (j + 1)).largestEigenvalue ≤ x) :
    0 < (Chebyshev.S ℝ j).eval x := by
  rcases j with _ | j
  · simp
  have hlt := ((Embedding.pathGraph (j + 1) (j + 2) (by omega)).toCopy.largestEigenvalue_le).2
    (connected_pathGraph_add_one (j + 1)) (Or.inl (by simp))
  rw [← charpoly_adjMatrix_pathGraph]
  exact eval_charpoly_adjMatrix_pos _ (hlt.trans_le hx)

/-- **Grafting pendant paths.** Let `G` be connected with at least two vertices, and let
`G(k, l)` be obtained by attaching pendant paths of `k` and `l` vertices at the same vertex `w`.
If `l < k`, moving a vertex from the second path of `G(k, l + 1)` to the first strictly lowers
the index: `θ₁(G(k + 1, l)) < θ₁(G(k, l + 1))` (Li–Feng; Cvetković–Rowlinson–Simić,
Theorem 8.1.20). -/
theorem Connected.largestEigenvalue_attachPath_attachPath_lt [Nontrivial V] (hG : G.Connected)
    {k l : ℕ} (hlk : l < k) :
    ((G.attachPath w (k + 1)).attachPath (.inl w) l).largestEigenvalue <
      ((G.attachPath w k).attachPath (.inl w) (l + 1)).largestEigenvalue := by
  set θ := ((G.attachPath w k).attachPath (.inl w) (l + 1)).largestEigenvalue
  -- `G` and the path `P_k` are subgraphs of `G(k, l + 1)`.
  have hGθ : G.largestEigenvalue ≤ θ :=
    ((Embedding.attachPathInl _ _ _).comp
      (Embedding.attachPathInl G w k)).toCopy.largestEigenvalue_le.1
  have hPθ : (pathGraph (k - l - 1 + 1)).largestEigenvalue ≤ θ :=
    ((Embedding.attachPathInl _ _ _).comp ((Embedding.attachPathInr G w k).comp
      (Embedding.pathGraph (k - l - 1 + 1) k (by omega)))).toCopy.largestEigenvalue_le.1
  -- Beyond `θ`, the characteristic polynomial of `G(k + 1, l)` is positive, since
  -- `χ_{G(k + 1, l)} = χ_{G(k, l + 1)} + S_{k-l-1} (X χ_{G - w} - χ_G)` with each part controlled.
  have hpos : ∀ x, θ ≤ x →
      0 < (((G.attachPath w (k + 1)).attachPath (.inl w) l).adjMatrix ℝ).charpoly.eval x := by
    intro x hx
    have hsub := congrArg (eval x) (charpoly_adjMatrix_attachPath_attachPath_sub (G := G) w ℝ k l)
    rw [show (k : ℤ) - l - 1 = ((k - l - 1 : ℕ) : ℤ) by omega] at hsub
    simp only [eval_sub, eval_mul, eval_X] at hsub
    have h₁ := eval_S_pos (hPθ.trans hx)
    have h₂ := hG.eval_charpoly_adjMatrix_lt_mul_eval_charpoly_adjMatrix_induce w (hGθ.trans hx)
    have h₃ := eval_charpoly_adjMatrix_nonneg ((G.attachPath w k).attachPath (.inl w) (l + 1)) hx
    nlinarith
  by_contra! h
  have := hpos _ h
  rw [eval_charpoly_adjMatrix_largestEigenvalue] at this
  exact lt_irrefl _ this

end SimpleGraph
