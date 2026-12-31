/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Spectrum
public import TauCeti.Combinatorics.SimpleGraph.Star
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.HoffmanColoring
import TauCeti.Combinatorics.SimpleGraph.Coloring.Spectral
import TauCeti.Combinatorics.SimpleGraph.Matching.Numbers
import TauCeti.Combinatorics.SimpleGraph.Spectrum.CompleteMultipartite

/-!
# The spectral bounds on the star `K_(1,4)`

The star `K_(1,4)` is Mathlib's `starGraph (0 : Fin 5)`: the centre `0` is adjacent to the four
other vertices, and there are no other edges. It is isomorphic to the complete bipartite graph
`completeBipartiteGraph Unit (Fin 4)`, so its adjacency spectrum is `±√(1 · 4) = ±2` together
with `0` three times (`SimpleGraph.adjSpectrum_completeBipartiteGraph`). Sorted, the eigenvalues
are `2, 0, 0, 0, -2`: the value at index `0` is `2`, while a nondecreasing listing would put `-2`
there. This file evaluates the spectral bounds on the star, which is not regular and so separates
several of them from their equality cases.

* The average degree `8/5` is below `λ₁ = 2`, which is below the maximum degree `Δ = 4`
  (`SimpleGraph.two_mul_card_edgeFinset_le_card_mul_largestEigenvalue`,
  `SimpleGraph.largestEigenvalue_le_maxDegree`); since the first bound is strict, the star is not
  regular (`SimpleGraph.card_mul_largestEigenvalue_eq_two_mul_card_edgeFinset_iff`).
* `λₙ = -2 = -λ₁`, so the bound `|λᵢ| ≤ λ₁` (`SimpleGraph.abs_adjEigenvalues_le`) is attained.
* Wilf's bound (`SimpleGraph.colorable_floor_largestEigenvalue_add_one`) gives `1 + ⌊λ₁⌋ = 3`
  colours, while `χ = 2` and `Δ + 1 = 5`. Hoffman's bound
  (`SimpleGraph.largestEigenvalue_add_mul_smallestEigenvalue_nonpos`) rules out one colour, and is
  attained by two: `λ₁ + λₙ = 0`.
* Cvetković's inertia bound (`SimpleGraph.indepNum_le_card_nonneg`,
  `SimpleGraph.indepNum_le_card_nonpos`): `α = 4`, and there are four nonnegative and four
  nonpositive eigenvalues, so both halves are attained. Only one eigenvalue is positive, so the
  zero eigenvalues must be counted.
* Regularity is needed in Hoffman's ratio bound (`SimpleGraph.indepNum_mul_le`): with the degree
  replaced by the maximum degree `4`, `α (4 - λₙ) = 24` exceeds `n (-λₙ) = 10`.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Propositions 3.1.1 and 3.1.2 (bounds on `λ₁`), Theorems 3.5.1 and 3.5.2 (the inertia and ratio
  bounds), Proposition 3.6.1 and Theorem 3.6.2 (Wilf's and Hoffman's bounds).
-/

public section

open Finset SimpleGraph

namespace TauCeti.StarExample

/-- The adjacency spectrum of the star `K_(1,4)` is `2, -2, 0, 0, 0`. -/
theorem adjSpectrum_starGraph_fin_five :
    (starGraph (0 : Fin 5)).adjSpectrum = 2 ::ₘ -2 ::ₘ Multiset.replicate 3 0 := by
  -- Transport the spectrum of `completeBipartiteGraph Unit (Fin 4)` along an isomorphism.
  obtain ⟨e⟩ := (nonempty_iso_completeBipartiteGraph_unit_iff_exists_eq_starGraph
    (V := Fin 5) (W := Fin 4) (by simp)).2 ⟨0, rfl⟩
  have h : √((Fintype.card Unit : ℝ) * Fintype.card (Fin 4)) = 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  rw [e.adjSpectrum_eq, adjSpectrum_completeBipartiteGraph, h]
  simp

/-- The sorted adjacency eigenvalues of the star `K_(1,4)` are `2, 0, 0, 0, -2`. -/
theorem ofFn_adjEigenvalues_starGraph_fin_five :
    List.ofFn (starGraph (0 : Fin 5)).adjEigenvalues = [2, 0, 0, 0, -2] := by
  -- Both lists are nonincreasing and have the same entries, so they are equal.
  refine List.Perm.eq_of_sortedGE (starGraph 0).adjEigenvalues_antitone.sortedGE_ofFn
    (by simp [List.sortedGE_iff_pairwise]) (Multiset.coe_eq_coe.1 ?_)
  rw [← Fin.univ_val_map, ← adjSpectrum_def, adjSpectrum_starGraph_fin_five]
  exact Multiset.coe_eq_coe.2 (.cons 2 (List.perm_middle (l₁ := [0, 0, 0]) (l₂ := [])).symm)

/-- The sorted adjacency eigenvalues of the star `K_(1,4)`, index by index: `2` at index `0`,
`-2` at index `4` and `0` in between. -/
theorem adjEigenvalues_starGraph_fin_five (i : Fin (Fintype.card (Fin 5))) :
    (starGraph (0 : Fin 5)).adjEigenvalues i =
      if (i : ℕ) = 0 then 2 else if (i : ℕ) = 4 then -2 else 0 := by
  have h : List.ofFn (fun j : Fin (Fintype.card (Fin 5)) ↦
      if (j : ℕ) = 0 then (2 : ℝ) else if (j : ℕ) = 4 then -2 else 0) = [2, 0, 0, 0, -2] := by
    rw [List.ofFn_congr (Fintype.card_fin 5)]
    simp [List.ofFn_succ]
  exact congrFun (List.ofFn_injective (ofFn_adjEigenvalues_starGraph_fin_five.trans h.symm)) i

/-- The largest adjacency eigenvalue of the star `K_(1,4)` is `2`. -/
theorem largestEigenvalue_starGraph_fin_five :
    (starGraph (0 : Fin 5)).largestEigenvalue = 2 := by
  simp [largestEigenvalue_def, adjEigenvalues_starGraph_fin_five]

/-- The smallest adjacency eigenvalue of the star `K_(1,4)` is `-2`. -/
theorem smallestEigenvalue_starGraph_fin_five :
    (starGraph (0 : Fin 5)).smallestEigenvalue = -2 := by
  simp [smallestEigenvalue_def, adjEigenvalues_starGraph_fin_five]

/-- The star `K_(1,4)` has `4` edges. -/
theorem card_edgeFinset_starGraph_fin_five : #(starGraph (0 : Fin 5)).edgeFinset = 4 := by decide

/-- The maximum degree of the star `K_(1,4)` is `4`, the degree of its centre. -/
theorem maxDegree_starGraph_fin_five : (starGraph (0 : Fin 5)).maxDegree = 4 := by decide

/-! ### The adjacency spectrum -/

-- The sorted eigenvalues are `2, 0, 0, 0, -2`, so `λ₁ = 2` and `λₙ = -2`.
example : List.ofFn (starGraph (0 : Fin 5)).adjEigenvalues = [2, 0, 0, 0, -2] ∧
    (starGraph (0 : Fin 5)).largestEigenvalue = 2 ∧
    (starGraph (0 : Fin 5)).smallestEigenvalue = -2 :=
  ⟨ofFn_adjEigenvalues_starGraph_fin_five, largestEigenvalue_starGraph_fin_five,
    smallestEigenvalue_starGraph_fin_five⟩

/-! ### Degrees and the largest eigenvalue -/

-- The average degree `2|E| / n` is `8 / 5`, and the maximum degree `Δ` is `4`.
example : 2 * (#(starGraph (0 : Fin 5)).edgeFinset : ℝ) / Fintype.card (Fin 5) = 8 / 5 ∧
    (starGraph (0 : Fin 5)).maxDegree = 4 := by
  rw [card_edgeFinset_starGraph_fin_five, maxDegree_starGraph_fin_five]
  norm_num

-- Both degree bounds are strict: `2|E| = 8 < n λ₁ = 10` and `λ₁ = 2 < Δ = 4`.
example : 2 * (#(starGraph (0 : Fin 5)).edgeFinset : ℝ) <
      Fintype.card (Fin 5) * (starGraph (0 : Fin 5)).largestEigenvalue ∧
    (starGraph (0 : Fin 5)).largestEigenvalue < (starGraph (0 : Fin 5)).maxDegree := by
  rw [card_edgeFinset_starGraph_fin_five, maxDegree_starGraph_fin_five,
    largestEigenvalue_starGraph_fin_five]
  norm_num

-- Since `n λ₁ ≠ 2|E|`, the star is not regular.
example : ¬∃ d, (starGraph (0 : Fin 5)).IsRegularOfDegree d := by
  rw [← card_mul_largestEigenvalue_eq_two_mul_card_edgeFinset_iff,
    largestEigenvalue_starGraph_fin_five, card_edgeFinset_starGraph_fin_five]
  norm_num

/-! ### The Perron–Frobenius bound -/

-- `λₙ = -2 = -λ₁`, so the bound `|λᵢ| ≤ λ₁` is attained at the last index.
example : |(starGraph (0 : Fin 5)).smallestEigenvalue| =
    (starGraph (0 : Fin 5)).largestEigenvalue := by
  rw [smallestEigenvalue_starGraph_fin_five, largestEigenvalue_starGraph_fin_five]
  norm_num

/-! ### Colourings -/

-- Wilf's bound: the star is `⌊λ₁⌋ + 1 = 3`-colourable, while `Δ + 1 = 5`.
example : (starGraph (0 : Fin 5)).Colorable 3 ∧ (starGraph (0 : Fin 5)).maxDegree + 1 = 5 := by
  refine ⟨?_, by rw [maxDegree_starGraph_fin_five]⟩
  simpa [largestEigenvalue_starGraph_fin_five] using colorable_floor_largestEigenvalue_add_one
    (starGraph (0 : Fin 5))

-- The chromatic number is `2`: the star is bipartite, and Hoffman's bound
-- `λ₁ + (k - 1) λₙ ≤ 0` fails for `k = 1`, as `λ₁ = 2 > 0`.
example : (starGraph (0 : Fin 5)).Colorable 2 ∧ ¬(starGraph (0 : Fin 5)).Colorable 1 := by
  refine ⟨IsBipartite.starGraph 0, fun h ↦ ?_⟩
  have h₁ := largestEigenvalue_add_mul_smallestEigenvalue_nonpos _ h
  rw [largestEigenvalue_starGraph_fin_five, smallestEigenvalue_starGraph_fin_five] at h₁
  norm_num at h₁

-- Hoffman's bound is attained by the `2`-colouring: `λ₁ + (2 - 1) λₙ = 0`, that is,
-- `χ = 2 = 1 - λ₁ / λₙ`.
example : (starGraph (0 : Fin 5)).largestEigenvalue +
    ((2 : ℕ) - 1 : ℝ) * (starGraph (0 : Fin 5)).smallestEigenvalue = 0 := by
  rw [largestEigenvalue_starGraph_fin_five, smallestEigenvalue_starGraph_fin_five]
  norm_num

/-! ### Independent sets -/

-- Cvetković's inertia bound: `α = 4`, and four eigenvalues are nonnegative and four are
-- nonpositive, so both halves are attained. Only one eigenvalue is positive, so counting the
-- positive eigenvalues alone would not bound `α`.
example : (starGraph (0 : Fin 5)).indepNum = 4 ∧
    #{i | 0 ≤ (starGraph (0 : Fin 5)).adjEigenvalues i} = 4 ∧
    #{i | (starGraph (0 : Fin 5)).adjEigenvalues i ≤ 0} = 4 ∧
    #{i | 0 < (starGraph (0 : Fin 5)).adjEigenvalues i} = 1 := by
  have h₀ (i : Fin (Fintype.card (Fin 5))) :
      0 ≤ (starGraph (0 : Fin 5)).adjEigenvalues i ↔ (i : ℕ) ≠ 4 := by
    rw [adjEigenvalues_starGraph_fin_five]
    split_ifs <;> norm_num [*]
  have h₁ (i : Fin (Fintype.card (Fin 5))) :
      (starGraph (0 : Fin 5)).adjEigenvalues i ≤ 0 ↔ (i : ℕ) ≠ 0 := by
    rw [adjEigenvalues_starGraph_fin_five]
    split_ifs <;> norm_num [*]
  have h₂ (i : Fin (Fintype.card (Fin 5))) :
      0 < (starGraph (0 : Fin 5)).adjEigenvalues i ↔ (i : ℕ) = 0 := by
    rw [adjEigenvalues_starGraph_fin_five]
    split_ifs <;> norm_num [*]
  simp only [indepNum_starGraph, Nat.card_eq_fintype_card, Fintype.card_fin, h₀, h₁, h₂]
  decide

-- Regularity is needed in Hoffman's ratio bound `α (d - λₙ) ≤ n (-λₙ)`: with `d` replaced by
-- the maximum degree `4`, the left side `α (4 - λₙ) = 24` exceeds the right side `n (-λₙ) = 10`.
example : ((starGraph (0 : Fin 5)).indepNum : ℝ) *
      ((starGraph (0 : Fin 5)).maxDegree - (starGraph (0 : Fin 5)).smallestEigenvalue) = 24 ∧
    (Fintype.card (Fin 5) : ℝ) * -(starGraph (0 : Fin 5)).smallestEigenvalue = 10 := by
  rw [indepNum_starGraph, maxDegree_starGraph_fin_five, smallestEigenvalue_starGraph_fin_five]
  norm_num

end TauCeti.StarExample
