/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.ColinDeVerdiere.Bounds
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Eigenvalues.Inertia
import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.LinearAlgebra.Matrix.Rank.Block

/-!
# The Colin de Verdière invariant of a disjoint union

If `G` or `H` has at least two vertices, in particular if one of them has an edge, then
`μ(G + H) = max (μ(G)) (μ(H))`. For two one-vertex graphs this fails: `μ(2 K₁) = 1` and
`μ(K₁) = 0`.

A generalized Laplacian of `G + H` is block diagonal, with blocks `A` and `B`. If `f` and `g` are
kernel vectors of `A` and of `B`, the symmetric matrix with off-diagonal blocks `f gᵀ` and `g fᵀ`
shows that under the strong Arnold hypothesis one block is nonsingular. For a Colin de Verdière
matrix, the unique negative eigenvalue belongs to one block. If the other block is singular, it
is positive semidefinite with a one-dimensional kernel by the strong Arnold hypothesis and the
fact that the positive and negative parts of a kernel vector are again kernel vectors.

## Main results

* `SimpleGraph.hasStrongArnold_sum_fromBlocks_iff`: the strong Arnold hypothesis for a block
  diagonal matrix relative to a disjoint union.
* `SimpleGraph.colinDeVerdiere_sum`: the invariant of a disjoint union.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §7.3, p. 102.
* K. Naderi and K. Pankrashkin, *Introduction to Spectral Graph Theory*, Birkhäuser, 2025,
  Exercise 4.4.3, pp. 172–173. We adapt the block-kernel argument to a disjoint union.
* The statement for disjoint unions also appears, without proof, in B. Braams, `lean-ASGT`,
  `ASGT/LaplacianSpectra/ColinDeVerdiere.lean` (<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Finset Matrix Module

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {A : Matrix V V ℝ} {B : Matrix W W ℝ}

variable [Fintype V] [Fintype W]

/-- The strong Arnold hypothesis for a block diagonal matrix relative to the disjoint union: both
blocks satisfy it, and one of the blocks has trivial kernel. -/
theorem hasStrongArnold_sum_fromBlocks_iff :
    (G ⊕g H).HasStrongArnold (fromBlocks A 0 0 B) ↔ G.HasStrongArnold A ∧ H.HasStrongArnold B ∧
      ((∀ f, A *ᵥ f = 0 → f = 0) ∨ ∀ g, B *ᵥ g = 0 → g = 0) := by
  simp only [hasStrongArnold_iff]
  refine ⟨fun h ↦ ⟨fun X hX hd he h0 ↦ ?_, fun X hX hd he h0 ↦ ?_, ?_⟩, ?_⟩
  · have := h (fromBlocks X 0 0 0) (hX.fromBlocks (by simp) (by simp [IsSymm]))
      (by rintro (_ | _) <;> simp [hd]) (by rintro (_ | _) (_ | _) hxy <;> simp_all)
      (by simp [fromBlocks_multiply, h0])
    rw [← fromBlocks_zero, fromBlocks_inj] at this
    exact this.1
  · have := h (fromBlocks 0 0 0 X) (.fromBlocks (by simp [IsSymm]) (by simp) hX)
      (by rintro (_ | _) <;> simp [hd]) (by rintro (_ | _) (_ | _) hxy <;> simp_all)
      (by simp [fromBlocks_multiply, h0])
    rw [← fromBlocks_zero, fromBlocks_inj] at this
    exact this.2.2.2
  · by_contra! hfg
    obtain ⟨⟨f, hf, hf0⟩, g, hg, hg0⟩ := hfg
    have := h (fromBlocks 0 (vecMulVec f g) (vecMulVec g f) 0)
      (.fromBlocks (by simp [IsSymm]) (transpose_vecMulVec f g) (by simp [IsSymm]))
      (by rintro (_ | _) <;> simp) (by rintro (_ | _) (_ | _) hxy <;> simp_all)
      (by simp [fromBlocks_multiply, mul_vecMulVec, hf, hg])
    rw [← fromBlocks_zero, fromBlocks_inj] at this
    exact vecMulVec_ne_zero hf0 hg0 this.2.1
  · rintro ⟨hA, hB, hker⟩ X hX hd he h0
    obtain ⟨P, Q, R, S, rfl⟩ : ∃ P Q R S, X = fromBlocks P Q R S :=
      ⟨_, _, _, _, (fromBlocks_toBlocks X).symm⟩
    obtain ⟨hP, hQR, -, hS⟩ := isSymm_fromBlocks_iff.1 hX
    simp only [fromBlocks_multiply, Matrix.zero_mul, add_zero, zero_add, ← fromBlocks_zero,
      fromBlocks_inj] at h0
    obtain ⟨hAP, hAQ, hBR, hBS⟩ := h0
    obtain rfl := hA P hP (fun x ↦ hd (.inl x)) (fun x y h ↦ he (.inl x) (.inl y) h) hAP
    obtain rfl := hB S hS (fun x ↦ hd (.inr x)) (fun x y h ↦ he (.inr x) (.inr y) h) hBS
    have hQ : Q = 0 := by
      rcases hker with hker | hker
      · exact mul_left_cancel_of_mulVec_injective ((injective_iff_map_eq_zero A.mulVecLin).2 hker)
          (hAQ.trans (Matrix.mul_zero _).symm)
      · have hR : R = 0 := mul_left_cancel_of_mulVec_injective
          ((injective_iff_map_eq_zero B.mulVecLin).2 hker) (hBR.trans (Matrix.mul_zero _).symm)
        rw [← transpose_transpose Q, hQR, hR, transpose_zero]
    rw [← hQR, hQ, transpose_zero, fromBlocks_zero]

variable [DecidableEq V] [DecidableEq W]

/-- The invariant of a disjoint union is at least the invariant of the first summand. -/
theorem colinDeVerdiere_le_sum_left (G : SimpleGraph V) (H : SimpleGraph W) :
    G.colinDeVerdiere ≤ (G ⊕g H).colinDeVerdiere := by
  classical
  refine colinDeVerdiere_le_iff.2 fun A hAmem ↦ ?_
  have hA := isGeneralizedLaplacian_of_mem_colinDeVerdiereMatrices hAmem
  obtain ⟨-, hA1, hAs⟩ := (mem_colinDeVerdiereMatrices_iff hA.isHermitian).1 hAmem
  -- extend a Colin de Verdière matrix of `G` by a positive definite generalized Laplacian of `H`
  have hB : H.IsGeneralizedLaplacian (H.lapMatrix ℝ + 1) := by
    simpa using H.isGeneralizedLaplacian_lapMatrix.add_diagonal 1
  have hBpos : (H.lapMatrix ℝ + 1).PosDef := .posSemidef_add (H.posSemidef_lapMatrix ℝ) .one
  have hrank := rank_of_isUnit _ hBpos.isUnit
  have hM := isGeneralizedLaplacian_sum_fromBlocks_iff.2 ⟨hA, hB⟩
  have h0 : #{i | hB.isHermitian.eigenvalues i < 0} = 0 := by
    simpa using fun i ↦ (hBpos.eigenvalues_pos i).le
  have hs := (hasStrongArnold_sum_fromBlocks_iff (H := H)).2 ⟨hAs, .of_isUnit hBpos.isUnit,
    .inr fun g hg ↦ mulVec_injective_of_isUnit hBpos.isUnit (hg.trans (mulVec_zero _).symm)⟩
  have := card_sub_rank_le_colinDeVerdiere <| (mem_colinDeVerdiereMatrices_iff hM.isHermitian).2
    ⟨hM, by rw [hA.isHermitian.card_eigenvalues_fromBlocks hB.isHermitian (· < 0), hA1, h0],
      hs⟩
  rw [rank_fromBlocks_zero₁₂_zero₂₁, hrank, Fintype.card_sum] at this
  omega

/-- The invariant of a disjoint union is at least the invariant of the second summand. -/
theorem colinDeVerdiere_le_sum_right (G : SimpleGraph V) (H : SimpleGraph W) :
    H.colinDeVerdiere ≤ (G ⊕g H).colinDeVerdiere :=
  (colinDeVerdiere_le_sum_left H G).trans_eq Iso.sumComm.colinDeVerdiere_eq

/-- The corank of a block diagonal matrix with the strong Arnold hypothesis, when the first block
carries the negative eigenvalue. -/
private theorem card_add_card_sub_rank_add_rank_le (hA : A ∈ G.colinDeVerdiereMatrices)
    (hB : H.IsGeneralizedLaplacian B) (hB0 : #{i | hB.isHermitian.eigenvalues i < 0} = 0)
    (hBs : H.HasStrongArnold B)
    (hker : (∀ f, A *ᵥ f = 0 → f = 0) ∨ ∀ g, B *ᵥ g = 0 → g = 0) :
    Fintype.card V + Fintype.card W - (A.rank + B.rank) ≤ max G.colinDeVerdiere 1 := by
  have hμ := card_sub_rank_le_colinDeVerdiere hA
  have hB1 := hBs.card_le_rank_add_one hB <| hB.isHermitian.posSemidef_iff_eigenvalues_nonneg.2
    fun i ↦ by simpa using filter_eq_empty_iff.1 (card_eq_zero.1 hB0) (mem_univ i)
  rcases hker with h | h
  · have := A.rank_eq_card_iff_mulVec_injective.2 ((injective_iff_map_eq_zero A.mulVecLin).2 h)
    omega
  · have := B.rank_eq_card_iff_mulVec_injective.2 ((injective_iff_map_eq_zero B.mulVecLin).2 h)
    omega

/-- **Disjoint unions**: `μ(G + H) = max (μ(G)) (μ(H))` when one of the graphs has at least two
vertices. -/
theorem colinDeVerdiere_sum_of_nontrivial (G : SimpleGraph V) (H : SimpleGraph W)
    (h : Nontrivial V ∨ Nontrivial W) :
    (G ⊕g H).colinDeVerdiere = max G.colinDeVerdiere H.colinDeVerdiere := by
  have h1 : 1 ≤ max G.colinDeVerdiere H.colinDeVerdiere := by
    rcases h with h | h
    · exact le_max_of_le_left G.one_le_colinDeVerdiere
    · exact le_max_of_le_right H.one_le_colinDeVerdiere
  refine le_antisymm (colinDeVerdiere_le_iff.2 fun M hMmem ↦ ?_)
    (max_le (colinDeVerdiere_le_sum_left G H) (colinDeVerdiere_le_sum_right G H))
  have hM := isGeneralizedLaplacian_of_mem_colinDeVerdiereMatrices hMmem
  obtain ⟨-, hM1, hMs⟩ := (mem_colinDeVerdiereMatrices_iff hM.isHermitian).1 hMmem
  obtain ⟨A, B, rfl⟩ : ∃ A B, M = fromBlocks A 0 0 B := ⟨_, _, hM.fromBlocks_toBlocks_eq.symm⟩
  obtain ⟨hA, hB⟩ := isGeneralizedLaplacian_sum_fromBlocks_iff.1 hM
  obtain ⟨hAs, hBs, hker⟩ := hasStrongArnold_sum_fromBlocks_iff.1 hMs
  rw [hA.isHermitian.card_eigenvalues_fromBlocks hB.isHermitian (· < 0)] at hM1
  rw [rank_fromBlocks_zero₁₂_zero₂₁, Fintype.card_sum]
  rcases Nat.add_eq_one_iff.1 hM1 with ⟨hA0, hB1⟩ | ⟨hA1, hB0⟩
  · have := card_add_card_sub_rank_add_rank_le
      ((mem_colinDeVerdiereMatrices_iff hB.isHermitian).2 ⟨hB, hB1, hBs⟩) hA hA0 hAs hker.symm
    omega
  · have := card_add_card_sub_rank_add_rank_le
      ((mem_colinDeVerdiereMatrices_iff hA.isHermitian).2 ⟨hA, hA1, hAs⟩) hB hB0 hBs hker
    omega

/-- **Disjoint unions**: if one of the graphs has an edge, then `μ(G + H) = max (μ(G)) (μ(H))`. -/
theorem colinDeVerdiere_sum (G : SimpleGraph V) (H : SimpleGraph W)
    (hE : G.edgeSet.Nonempty ∨ H.edgeSet.Nonempty) :
    (G ⊕g H).colinDeVerdiere = max G.colinDeVerdiere H.colinDeVerdiere := by
  refine colinDeVerdiere_sum_of_nontrivial G H (hE.imp ?_ ?_) <;>
  · rintro ⟨⟨x, y⟩, h⟩
    exact ⟨x, y, Adj.ne h⟩

end SimpleGraph
