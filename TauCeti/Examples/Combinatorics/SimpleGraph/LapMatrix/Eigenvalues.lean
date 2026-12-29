/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Combinatorics.SimpleGraph.Hasse
import TauCeti.Combinatorics.SimpleGraph.CycleGraph.AdjSpectrum
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Threshold
import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# Sorted Laplacian eigenvalues of small graphs

The sorted Laplacian eigenvalues `SimpleGraph.lapEigenvalues`, listed from index `0`, on the
standard small graphs (Brouwer–Haemers, §1.4).

* The complete graph `Kₙ` has the eigenvalue `n` with multiplicity `n - 1` and `0` once, so
  `a(Kₙ) = n` for `n ≥ 2`. On one vertex the only eigenvalue is `0` and `a = 0`.
* The path `0 - 1 - 2` has eigenvalues `3, 1, 0`, so `a = 1`; the star `K_(1,4)` has
  `5, 1, 1, 1, 0`, with the largest one at index `0`.
* The `5`-cycle has eigenvalues `(5 + √5)/2` twice, `(5 - √5)/2` twice and `0`.
* The graph without edges has only the eigenvalue `0`, and `n` components. The edge `K₂` with an
  isolated vertex has eigenvalues `2, 0, 0`, two components and `a = 0`. On the empty vertex type
  there are no eigenvalues and no components. These illustrate that the eigenvalue `0` occurs as
  often as there are components (`SimpleGraph.card_lapEigenvalues_eq_zero`).

Every graph here except the `5`-cycle is a threshold graph, whose Laplacian eigenvalues are its
conjugate degrees by Merris's theorem (`SimpleGraph.IsThreshold.lapEigenvalues_eq`). The
`5`-cycle is `2`-regular, so its Laplacian spectrum is `2 - θ` over its adjacency spectrum
`θ = 2 cos (2πj/5)` (`SimpleGraph.adjSpectrum_cycleGraph`).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext, 2012, Proposition
  1.3.7 and §1.4.
-/

open Finset Real SimpleGraph

/-! ### Complete graphs -/

-- `Kₙ` has the eigenvalue `n` at the indices `0, …, n - 2` and `0` at the index `n - 1`, so
-- `a(Kₙ) = n` for `n ≥ 2`.
example {V : Type*} [Fintype V] [DecidableEq V] :
    (∀ i, (⊤ : SimpleGraph V).lapEigenvalues i =
      if (i : ℕ) + 1 < Fintype.card V then (Fintype.card V : ℝ) else 0) ∧
    (2 ≤ Fintype.card V → (⊤ : SimpleGraph V).algebraicConnectivity = Fintype.card V) := by
  have h : ∀ i, (⊤ : SimpleGraph V).lapEigenvalues i =
      if (i : ℕ) + 1 < Fintype.card V then (Fintype.card V : ℝ) else 0 := fun i ↦ by
    rw [isThreshold_top.lapEigenvalues_eq, conjDegree_def]
    simp_rw [IsRegularOfDegree.top.degree_eq]
    split_ifs with h
    · rw [filter_true_of_mem fun x _ ↦ by omega, card_univ]
    · rw [filter_false_of_mem fun x _ ↦ by omega, card_empty, Nat.cast_zero]
  refine ⟨h, fun hn ↦ ?_⟩
  rw [algebraicConnectivity_of_two_le _ hn, h, ite_eq_left (by simp only; omega)]

-- On one vertex the only eigenvalue is `0`, and `a = 0` by convention.
example {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : Fintype.card V = 1) :
    (∀ i, G.lapEigenvalues i = 0) ∧ G.algebraicConnectivity = 0 :=
  ⟨fun _ ↦ G.lapEigenvalues_eq_zero_of_add_one_eq (by omega),
    G.algebraicConnectivity_of_lt_two (by omega)⟩

/-! ### The path on three vertices and the star `K_(1,4)` -/

-- The path `0 - 1 - 2`, the star centred at `1`, has eigenvalues `3, 1, 0`, so `a = 1`.
example : List.ofFn (pathGraph 3).lapEigenvalues = [3, 1, 0] ∧
    (pathGraph 3).algebraicConnectivity = 1 := by
  have ht : (pathGraph 3).IsThreshold := by
    rw [show pathGraph 3 = starGraph 1 by ext a b; revert a b; decide]
    exact isThreshold_starGraph 1
  constructor
  · rw [funext ht.lapEigenvalues_eq, List.ofFn_congr (Fintype.card_fin 3)]
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true, conjDegree_def]
    norm_cast
  · rw [algebraicConnectivity_of_two_le _ (by simp), ht.lapEigenvalues_eq, conjDegree_def]
    norm_cast

-- The star `K_(1,4)` has eigenvalues `5, 1, 1, 1, 0`. The largest one is at index `0`.
example : List.ofFn (starGraph (0 : Fin 5)).lapEigenvalues = [5, 1, 1, 1, 0] ∧
    (starGraph (0 : Fin 5)).largestLapEigenvalue = 5 := by
  constructor
  · rw [funext (isThreshold_starGraph 0).lapEigenvalues_eq, List.ofFn_congr (Fintype.card_fin 5)]
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true, conjDegree_def]
    norm_cast
  · rw [largestLapEigenvalue_def, (isThreshold_starGraph 0).lapEigenvalues_eq, conjDegree_def]
    norm_cast

/-! ### The 5-cycle -/

-- The 5-cycle has eigenvalues `(5 + √5)/2` twice, `(5 - √5)/2` twice and `0`.
example : List.ofFn (cycleGraph 5).lapEigenvalues =
    [(5 + √5) / 2, (5 + √5) / 2, (5 - √5) / 2, (5 - √5) / 2, 0] := by
  set f : ℕ → ℝ := fun j ↦ if j < 2 then (5 + √5) / 2 else if j < 4 then (5 - √5) / 2 else 0
    with hf_def
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have hf : Antitone f := by
    intro i j hij
    simp only [hf_def]
    split_ifs <;> first | omega | nlinarith [sqrt_nonneg 5]
  -- The Laplacian eigenvalues `2 - 2 cos (2πj/5)`, from `2 cos (2π/5) = -ψ` and
  -- `2 cos (4π/5) = -φ`.
  have hψ := TauCeti.two_mul_cos_two_pi_div_five_eq_neg_goldenConj
  have hφ := TauCeti.two_mul_cos_four_pi_div_five_eq_neg_goldenRatio
  have e0 : (2 : ℝ) - 2 * cos (2 * π * 0 / 5) = 0 := by
    rw [mul_zero, zero_div, cos_zero, mul_one, sub_self]
  have e1 : (2 : ℝ) - 2 * cos (2 * π * 1 / 5) = (5 - √5) / 2 := by
    rw [mul_one, hψ, Real.goldenConj]
    ring
  have e2 : (2 : ℝ) - 2 * cos (2 * π * 2 / 5) = (5 + √5) / 2 := by
    rw [show 2 * π * 2 / 5 = 4 * π / 5 by ring, hφ, Real.goldenRatio]
    ring
  have e3 : (2 : ℝ) - 2 * cos (2 * π * 3 / 5) = (5 + √5) / 2 := by
    rw [show 2 * π * 3 / 5 = -(4 * π / 5) + 2 * π by ring, cos_add_two_pi, cos_neg, hφ,
      Real.goldenRatio]
    ring
  have e4 : (2 : ℝ) - 2 * cos (2 * π * 4 / 5) = (5 - √5) / 2 := by
    rw [show 2 * π * 4 / 5 = -(2 * π / 5) + 2 * π by ring, cos_add_two_pi, cos_neg, hψ,
      Real.goldenConj]
    ring
  have hspec : (cycleGraph 5).lapSpectrum = (Multiset.range (Fintype.card (Fin 5))).map f := by
    have hreg : (cycleGraph 5).IsRegularOfDegree 2 := fun _ ↦ cycleGraph_degree_three_le
    rw [hreg.lapSpectrum_eq_map_adjSpectrum, adjSpectrum_cycleGraph (by norm_num)]
    simp only [Fintype.card_fin, Multiset.range_succ, Multiset.range_zero, Multiset.map_cons,
      Multiset.map_zero, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, e0, e1, e2, e3, e4, hf_def,
      Nat.reduceLT, ↓reduceIte]
    simp only [← Multiset.singleton_add, add_comm, add_left_comm, add_assoc]
  refine List.ext_getElem (by simp) fun j _ hj ↦ ?_
  rw [List.getElem_ofFn, (cycleGraph 5).lapEigenvalues_eq_of_lapSpectrum_eq hf hspec]
  simp only [List.length_cons, List.length_nil] at hj
  interval_cases j <;> simp [hf_def]

/-! ### Graphs that are not connected -/

-- The graph without edges has only the eigenvalue `0`, so it has `n` components.
example {V : Type*} [Fintype V] [DecidableEq V] :
    (∀ i, (⊥ : SimpleGraph V).lapEigenvalues i = 0) ∧
      Fintype.card (⊥ : SimpleGraph V).ConnectedComponent = Fintype.card V := by
  have h : ∀ i, (⊥ : SimpleGraph V).lapEigenvalues i = 0 := fun i ↦ by
    rw [isThreshold_bot.lapEigenvalues_eq, conjDegree_def]
    simp
  refine ⟨h, ?_⟩
  rw [← card_lapEigenvalues_eq_zero, filter_true_of_mem fun i _ ↦ h i, card_univ,
    Fintype.card_fin]

-- The edge `{0, 1}` with the isolated vertex `2`, the complement of the star centred at `2`, has
-- eigenvalues `2, 0, 0`. So it has two components and `a = 0`, and it is not connected.
example : List.ofFn (fromRel fun a b : Fin 3 ↦ a = 0 ∧ b = 1).lapEigenvalues = [2, 0, 0] ∧
    Fintype.card (fromRel fun a b : Fin 3 ↦ a = 0 ∧ b = 1).ConnectedComponent = 2 ∧
    (fromRel fun a b : Fin 3 ↦ a = 0 ∧ b = 1).algebraicConnectivity = 0 ∧
    ¬ (fromRel fun a b : Fin 3 ↦ a = 0 ∧ b = 1).Connected := by
  set G := fromRel fun a b : Fin 3 ↦ a = 0 ∧ b = 1
  have ht : G.IsThreshold := by
    rw [show G = (starGraph 2)ᶜ by ext a b; revert a b; decide]
    exact (isThreshold_starGraph 2).compl
  have h : ∀ j, G.lapEigenvalues j = #{x | j.val + 1 ≤ G.degree x} := fun j ↦ by
    rw [ht.lapEigenvalues_eq, conjDegree_def]
  have hl : List.ofFn G.lapEigenvalues = [2, 0, 0] := by
    rw [funext h, List.ofFn_congr (Fintype.card_fin 3)]
    simp only [List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true]
    norm_cast
  -- The eigenvalue at index `0` is nonzero and the one at index `1` vanishes, so `c = 2`.
  have h0 := (G.lapEigenvalues_eq_zero_iff ⟨0, by simp⟩).not.1 (by rw [h]; norm_cast)
  have h1 := (G.lapEigenvalues_eq_zero_iff ⟨1, by simp⟩).1 (by rw [h]; norm_cast)
  simp only [Fintype.card_fin] at h0 h1
  have ha : G.algebraicConnectivity = 0 := by
    rw [algebraicConnectivity_of_two_le _ (by simp), h]
    norm_cast
  have hc : Fintype.card G.ConnectedComponent = 2 := by omega
  refine ⟨hl, hc, ha, fun hG ↦ ?_⟩
  exact (lt_irrefl 0) (ha ▸ (algebraicConnectivity_pos_iff_connected _ (by simp)).2 hG)

-- On the empty vertex type there are no eigenvalues and no components.
example {V : Type*} [Fintype V] [DecidableEq V] [IsEmpty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    #{i | G.lapEigenvalues i = 0} = 0 ∧ Fintype.card G.ConnectedComponent = 0 := by
  have h : #{i | G.lapEigenvalues i = 0} = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun i ↦ (Fin.cast Fintype.card_eq_zero i).elim0
  exact ⟨h, G.card_lapEigenvalues_eq_zero ▸ h⟩
