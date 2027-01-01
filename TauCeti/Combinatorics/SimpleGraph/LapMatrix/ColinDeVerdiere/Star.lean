/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.ColinDeVerdiere.Bounds
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.BipartiteSpectrum
import TauCeti.Combinatorics.SimpleGraph.Spectrum.CompleteMultipartite

/-!
# The Colin de Verdière invariant of the star

The star `K_{1,3}` has `μ = 2`: a graph on `n ≥ 3` vertices which is not complete has
`μ ≤ n - 2`, and minus the adjacency matrix of the star has corank two.
-/

public section

open Finset Matrix Module

namespace SimpleGraph

/-- A matrix of the star `K_{1,3}` which is `0` between the leaves and at the centre, and `-1`
between the centre and the leaves, satisfies the strong Arnold hypothesis. -/
private theorem hasStrongArnold_star : (completeBipartiteGraph (Fin 1) (Fin 3)).HasStrongArnold
    (fromBlocks 0 (of fun _ _ ↦ -1) (of fun _ _ ↦ -1) 0) := by
  refine hasStrongArnold_iff.2 fun X hX hd he h0 ↦ ?_
  have hz (i : Fin 3) : X (.inl 0) (.inr i) = 0 := he _ _ (by simp)
  have hsum (i : Fin 3) :
      X (.inr 0) (.inr i) + X (.inr 1) (.inr i) + X (.inr 2) (.inr i) = 0 := by
    have := congrFun (congrFun h0 (.inl 0)) (.inr i)
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    linarith
  have hsymm (i j : Fin 3) : X (.inr i) (.inr j) = X (.inr j) (.inr i) := hX.apply _ _
  have h00 (i : Fin 3) : X (.inr i) (.inr i) = 0 := hd _
  have h1 := hsum 0
  have h2 := hsum 1
  have h3 := hsum 2
  rw [h00, hsymm 1 0, hsymm 2 0] at h1
  rw [h00, hsymm 2 1] at h2
  rw [h00] at h3
  have h01 : X (.inr 0) (.inr 1) = 0 := by linarith
  have h02 : X (.inr 0) (.inr 2) = 0 := by linarith
  have h12 : X (.inr 1) (.inr 2) = 0 := by linarith
  ext (x | x) (y | y)
  · rw [Subsingleton.elim x y]
    exact hd _
  · rw [Subsingleton.elim x 0]
    exact hz y
  · rw [Subsingleton.elim y 0, ← hX.apply]
    exact hz x
  · fin_cases x <;> fin_cases y <;> simp [h00, h01, h02, h12, hsymm 1 0, hsymm 2 0, hsymm 2 1]

/-- **The star**: `μ(K_{1,3}) = 2`. -/
@[simp] theorem colinDeVerdiere_completeBipartiteGraph_one_three :
    (completeBipartiteGraph (Fin 1) (Fin 3)).colinDeVerdiere = 2 := by
  classical
  set G := completeBipartiteGraph (Fin 1) (Fin 3) with hG
  have hGtop : G ≠ ⊤ := ne_top_iff_exists_not_adj.2 ⟨.inr 0, .inr 1, by simp, by simp [hG]⟩
  refine le_antisymm (colinDeVerdiere_le_card_sub_two (by simp) hGtop) ?_
  have hM := G.isGeneralizedLaplacian_neg_adjMatrix
  have hstar : -G.adjMatrix ℝ = fromBlocks 0 (of fun _ _ ↦ -1) (of fun _ _ ↦ -1) 0 := by
    ext (i | i) (j | j) <;> simp [hG, adjMatrix_apply]
  have hs : G.adjSpectrum = Real.sqrt 3 ::ₘ (-Real.sqrt 3) ::ₘ (0 : ℝ) ::ₘ 0 ::ₘ 0 := by
    unfold G
    rw [adjSpectrum_completeBipartiteGraph]
    norm_num [Multiset.replicate_succ]
  have hp : 0 < Real.sqrt 3 := by positivity
  have hneg : #{i | hM.isHermitian.eigenvalues i < 0} = 1 := by
    have hb : G.IsBipartite := IsBipartite.completeBipartiteGraph _ _
    have hr := hM.isHermitian.roots_charpoly_eq_eigenvalues
    rw [hb.charpoly_neg_adjMatrix, ← G.adjSpectrum_eq_roots_charpoly, hs] at hr
    simpa [Multiset.countP_map, ← filter_val, hp, hp.not_gt, -Multiset.cons_zero] using
      congrArg (Multiset.countP (· < 0)) hr.symm
  have hc := G.count_adjSpectrum_eq_card_sub_rank 0
  rw [hs, zero_smul, zero_sub] at hc
  refine le_trans ?_ (card_sub_rank_le_colinDeVerdiere <|
    (mem_colinDeVerdiereMatrices_iff hM.isHermitian).2
      ⟨hM, hneg, by rw [hstar]; exact hasStrongArnold_star⟩)
  rw [← hc]
  simp [hp.ne', Ne.symm hp.ne']

end SimpleGraph
