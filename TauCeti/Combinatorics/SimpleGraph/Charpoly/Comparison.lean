/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Copy
import TauCeti.LinearAlgebra.Matrix.Charpoly.Derivative

/-!
# Characteristic polynomials of spanning subgraphs

If `H` is a spanning subgraph of `G`, the characteristic polynomial of the adjacency matrix of
`G` is at most that of `H` on the ray starting at the largest adjacency eigenvalue of `G`.
The inequality is strict if `G` is connected and `H` is proper.

## References

* D. Cvetković, P. Rowlinson and S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), Lemma 8.1.19, pp. 237–238.
-/

public section

open Matrix Polynomial

namespace SimpleGraph

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj] [Nonempty V]

omit [Nonempty V] in
variable (G) in
private theorem eval_charpoly_adjMatrix_eq_det (x : ℝ) :
    (G.adjMatrix ℝ).charpoly.eval x = (x • 1 - G.adjMatrix ℝ).det := by
  simp only [Matrix.eval_charpoly, Matrix.scalar_apply, ← smul_one_eq_diagonal]

variable (G) in
private theorem eval_charpoly_adjMatrix_largestEigenvalue :
    (G.adjMatrix ℝ).charpoly.eval G.largestEigenvalue = 0 := by
  rw [eval_charpoly_adjMatrix_eq_det]
  exact ((G.largestEigenvalue_eq_iff_posSemidef_and_det_eq_zero _).mp rfl).2

private theorem eval_charpoly_adjMatrix_le_at_largestEigenvalue (hHG : H ≤ G) :
    (G.adjMatrix ℝ).charpoly.eval G.largestEigenvalue ≤
      (H.adjMatrix ℝ).charpoly.eval G.largestEigenvalue := by
  rw [eval_charpoly_adjMatrix_largestEigenvalue, eval_charpoly_adjMatrix_eq_det]
  exact ((H.largestEigenvalue_le_iff_posSemidef _).mp (H.largestEigenvalue_mono hHG)).det_nonneg

private theorem monotoneOn_eval_charpoly_adjMatrix_sub (hHG : H ≤ G) :
    MonotoneOn (fun x ↦ (H.adjMatrix ℝ).charpoly.eval x - (G.adjMatrix ℝ).charpoly.eval x)
      (Set.Ici G.largestEigenvalue) := by
  have aux (n : ℕ) : ∀ {W : Type u} [Fintype W] [DecidableEq W] [Nonempty W]
      (G H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj],
      Fintype.card W = n → H ≤ G →
      MonotoneOn (fun x ↦ (H.adjMatrix ℝ).charpoly.eval x - (G.adjMatrix ℝ).charpoly.eval x)
        (Set.Ici G.largestEigenvalue) := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ _ G H dG dH hn hHG
      rcases subsingleton_or_nontrivial W with hW | hW
      · let : Subsingleton (SimpleGraph W) := SimpleGraph.subsingleton_iff.mpr hW
        have hEq : H = G := Subsingleton.elim _ _
        subst H
        obtain rfl : dH = dG := Subsingleton.elim _ _
        simp only [sub_self]
        exact monotoneOn_const
      · let := hW
        let p := (H.adjMatrix ℝ).charpoly - (G.adjMatrix ℝ).charpoly
        suffices MonotoneOn p.eval (Set.Ici G.largestEigenvalue) by
          simpa only [p, eval_sub] using this
        refine monotoneOn_of_deriv_nonneg (convex_Ici _) p.differentiable.continuous.continuousOn
          p.differentiableOn ?_
        intro x hx
        have hx' : G.largestEigenvalue ≤ x := interior_subset hx
        rw [p.deriv]
        simp only [p, derivative_sub, Matrix.derivative_charpoly, eval_sub, eval_finsetSum,
          sub_nonneg]
        refine Finset.sum_le_sum fun v _ ↦ ?_
        -- Deleting a vertex reduces the order and cannot increase the largest eigenvalue.
        let s : Set W := {w | w ≠ v}
        -- Use the same decidable predicate as the subtype in the principal minor.
        let : DecidablePred (· ∈ s) := (inferInstance : DecidablePred (fun w : W ↦ w ≠ v))
        obtain ⟨w, hw⟩ := exists_ne v
        let : Nonempty s := ⟨⟨w, hw⟩⟩
        have hs : Fintype.card s < n := hn ▸ Fintype.card_subtype_lt (p := fun w ↦ w ≠ v)
          (x := v) (not_not_intro rfl)
        have hInd : H.induce s ≤ G.induce s := fun _ _ h ↦ hHG h
        have hxInd : (G.induce s).largestEigenvalue ≤ x :=
          (SimpleGraph.Embedding.induce (G := G) s).largestEigenvalue_le.trans hx'
        have hmono := ih _ hs (G.induce s) (H.induce s) rfl hInd
          (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxInd) hxInd
        have hstart := sub_nonneg.mpr (eval_charpoly_adjMatrix_le_at_largestEigenvalue hInd)
        have hminor := sub_nonneg.mp (hstart.trans hmono)
        rw [← submatrix_adjMatrix_induce (G := G) s, ← submatrix_adjMatrix_induce (G := H) s]
          at hminor
        exact hminor
  exact aux _ G H rfl hHG

variable (G) in
/-- To the right of (and at) the largest adjacency eigenvalue of `G`, the characteristic
polynomial of `G` is at most that of any spanning subgraph `H`. -/
theorem eval_charpoly_adjMatrix_le (hHG : H ≤ G) {x : ℝ} (hx : G.largestEigenvalue ≤ x) :
    (G.adjMatrix ℝ).charpoly.eval x ≤ (H.adjMatrix ℝ).charpoly.eval x := by
  have h := monotoneOn_eval_charpoly_adjMatrix_sub hHG
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  have hstart := sub_nonneg.mpr (eval_charpoly_adjMatrix_le_at_largestEigenvalue hHG)
  exact sub_nonneg.mp (hstart.trans h)

/-- For a connected graph `G` and a proper spanning subgraph `H`, the characteristic polynomial
of `G` is strictly less than that of `H` at and above the largest adjacency eigenvalue of `G`. -/
theorem Connected.eval_charpoly_adjMatrix_lt (hG : G.Connected) (hHG : H < G)
    {x : ℝ} (hx : G.largestEigenvalue ≤ x) :
    (G.adjMatrix ℝ).charpoly.eval x < (H.adjMatrix ℝ).charpoly.eval x := by
  have hlt := ((Copy.ofLE H G hHG.le).largestEigenvalue_le).2 hG
    (Or.inr (Finset.card_lt_card (edgeFinset_strict_mono hHG)))
  have hstart : (G.adjMatrix ℝ).charpoly.eval G.largestEigenvalue <
      (H.adjMatrix ℝ).charpoly.eval G.largestEigenvalue := by
    rw [eval_charpoly_adjMatrix_largestEigenvalue, eval_charpoly_adjMatrix_eq_det]
    exact ((H.largestEigenvalue_lt_iff_posDef _).mp hlt).det_pos
  have h := monotoneOn_eval_charpoly_adjMatrix_sub hHG.le
    (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  exact sub_pos.mp ((sub_pos.mpr hstart).trans_le h)

end SimpleGraph
