/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.Hamming
import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.SpectralExcess
import TauCeti.Combinatorics.SimpleGraph.DistanceRegular.StronglyRegular
import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Moore

/-!
# Predistance polynomials and the spectral excess of small graphs

On `K_5`, the Petersen graph and the cube the predistance polynomials at the adjacency matrix are
the distance matrices, and their values at the degree are the numbers of vertices at each distance.
A connected regular graph with `D + 1` distinct eigenvalues and diameter less than `D` has positive
spectral excess but no pairs of vertices at distance `D`, so it is not distance-regular.
-/

open Finset Polynomial SimpleGraph TauCeti

-- On `K_5`, `p_1(A) = A`, and the spectral excess is `p_1(4) = 4`.
example : aeval ((⊤ : SimpleGraph (Fin 5)).adjMatrix ℝ)
      ((⊤ : SimpleGraph (Fin 5)).predistancePolynomial 4 1) =
        (⊤ : SimpleGraph (Fin 5)).adjMatrix ℝ ∧
    ((⊤ : SimpleGraph (Fin 5)).predistancePolynomial 4 1).eval 4 = 4 := by
  have hG : (⊤ : SimpleGraph (Fin 5)).IsDistanceRegular :=
    (IsSRGWith.top (μ := 0)).isDistanceRegular connected_top
  have hb : (⊤ : SimpleGraph (Fin 5)).intersectionB 0 = 4 := by
    rw [← hG.isRegularOfDegree 0]
    simp
  exact ⟨by simpa [hb] using hG.aeval_predistancePolynomial 1,
    by simpa [hb, hG.sphereCount_one] using hG.eval_predistancePolynomial 1⟩

-- On the Petersen graph, `p_2(A) = A_2`, and the spectral excess is `p_2(3) = 6`.
example : aeval (petersenGraph.adjMatrix ℝ) (petersenGraph.predistancePolynomial 3 2) =
      petersenGraph.distAdjMatrix ℝ 2 ∧
    (petersenGraph.predistancePolynomial 3 2).eval 3 = 6 := by
  have h := petersenGraph_isSRGWith
  have hc := (h.connected_iff petersenGraph_ne_top).2 one_pos
  obtain ⟨h0, h1, -, h2⟩ := h.intersectionArray hc petersenGraph_ne_top
  have hG := h.isDistanceRegular hc
  have hk : petersenGraph.sphereCount 2 = 6 := by
    simpa [h0, h1, h2, hG.sphereCount_one] using hG.sphereCount_succ_mul_intersectionC 1
  exact ⟨by simpa [h0] using hG.aeval_predistancePolynomial 2,
    by simpa [h0, hk] using hG.eval_predistancePolynomial 2⟩

-- On the cube, `p_2(A) = A_2`, `p_2(3) = 3`, and the spectral excess is `p_3(3) = 1`.
example : aeval ((hammingGraph 3 (Fin 2)).adjMatrix ℝ)
      ((hammingGraph 3 (Fin 2)).predistancePolynomial 3 2) =
        (hammingGraph 3 (Fin 2)).distAdjMatrix ℝ 2 ∧
    ((hammingGraph 3 (Fin 2)).predistancePolynomial 3 2).eval 3 = 3 ∧
      ((hammingGraph 3 (Fin 2)).predistancePolynomial 3 3).eval 3 = 1 := by
  have hG := (hammingGraph_isDistanceTransitive (d := 3) (Q := Fin 2)).2
  have h := (intersection_hammingGraph (d := 3) (Q := Fin 2)).2
  have h0 : (hammingGraph 3 (Fin 2)).intersectionB 0 = 3 := by simp [h 0]
  have h2 : (hammingGraph 3 (Fin 2)).sphereCount 2 = 3 := by
    have := hG.sphereCount_succ_mul_intersectionC 1
    simp only [hG.sphereCount_one, h0, h 1 (by omega), h 2 (by omega), Fintype.card_fin,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul] at this
    omega
  have h3 : (hammingGraph 3 (Fin 2)).sphereCount 3 = 1 := by
    simpa [h2, h 2, h 3] using hG.sphereCount_succ_mul_intersectionC 2
  exact ⟨by simpa [h0] using hG.aeval_predistancePolynomial 2,
    by simpa [h0, h2] using hG.eval_predistancePolynomial 2,
    by simpa [h0, h3] using hG.eval_predistancePolynomial 3⟩

-- If the diameter is less than `D`, then `κ_D = 0 < p_D(k)`, and the graph is not
-- distance-regular.
example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hc : G.Connected) (hk : G.IsRegularOfDegree k)
    (hD : G.diam < #G.adjSpectrum.toFinset - 1) :
    #{p : V × V | G.dist p.1 p.2 = #G.adjSpectrum.toFinset - 1} = 0 ∧
      0 < (G.predistancePolynomial k (#G.adjSpectrum.toFinset - 1)).eval (k : ℝ) ∧
        ¬G.IsDistanceRegular := by
  have := hc.nonempty
  have h0 : #{p : V × V | G.dist p.1 p.2 = #G.adjSpectrum.toFinset - 1} = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun p _ ↦
      ((dist_le_diam (connected_iff_ediam_ne_top.1 hc)).trans_lt hD).ne)
  have hpos := (G.predistancePolynomial_spec hk (j := 0)
    (by omega : #G.adjSpectrum.toFinset - 1 < #G.adjSpectrum.toFinset)).2.2
  refine ⟨h0, hpos, fun hG ↦ hpos.ne ?_⟩
  rw [← (spectral_excess hc hk).2.2 hG, h0, Nat.cast_zero, zero_div]
