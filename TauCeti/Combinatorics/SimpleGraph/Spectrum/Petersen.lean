/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.IndepNum
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Moore
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Multiplicity
import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Johnson

/-!
# The spectrum of the Petersen graph and Hoffman's ratio bound

The Petersen graph `KG(5, 2)` (`TauCeti.petersenGraph`) is strongly regular with parameters
`(10, 3, 0, 1)` (`TauCeti.petersenGraph_isSRGWith`). The quadratic `x² + x - 2` of these
parameters has the roots `1` and `-2`, and the multiplicity formulas for strongly regular graphs
give them the multiplicities `5` and `4`. So the sorted adjacency spectrum of the Petersen graph
is `3, 1, 1, 1, 1, 1, -2, -2, -2, -2`. As a multiset the spectrum is the case `n = 5`, `k = 2` of
the spectrum of the Kneser graphs, `TauCeti.adjSpectrum_kneserGraph`.

With `n = 10`, `d = 3` and `λₙ = -2`, Hoffman's ratio bound
`α (d - λₙ) ≤ n (-λₙ)` (`SimpleGraph.indepNum_mul_le`) reads `5 α ≤ 20`, that is `α ≤ 4`, and the
star of the `2`-subsets through a fixed point is an independent set with `4` vertices: the
Petersen graph attains the ratio bound. Consequently every vertex outside an independent set of
size `4` has exactly `-λₙ = 2` neighbours in it (`SimpleGraph.card_neighbor_inter_eq_of_eq`).

## Main results

* `TauCeti.adjEigenvalues_petersenGraph`: the sorted adjacency eigenvalues of the Petersen graph
  are `3` at index `0`, `1` at the indices `1, …, 5` and `-2` at the indices `6, …, 9`.
* `TauCeti.adjSpectrum_petersenGraph`: the adjacency spectrum of the Petersen graph as a multiset is
  `3, 1⁵, (-2)⁴`.
* `TauCeti.smallestEigenvalue_petersenGraph`, `TauCeti.nontrivialSpectralRadius_petersenGraph`:
  `λₙ = -2`, and the largest absolute value of an eigenvalue after the first is `2`. The largest
  eigenvalue is the degree `3`, as for every regular graph
  (`SimpleGraph.IsRegularOfDegree.largestEigenvalue_eq`).
* `TauCeti.indepNum_mul_sub_smallestEigenvalue_petersenGraph`: equality `α (3 - λₙ) = n (-λₙ)` in
  Hoffman's ratio bound.
* `TauCeti.card_neighborFinset_inter_petersenGraph`: every vertex outside an independent set of
  size `4` has exactly `2` neighbours in it.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Theorem 3.5.2, p. 39 (the ratio bound), Theorem 9.1.3 (the spectrum of a strongly regular
  graph) and §1.4.5, p. 10 (the Petersen graph).

The proofs of the sorted spectrum, of `λₙ` and of the nontrivial spectral radius follow those for
the Paley graph in `TauCeti.Combinatorics.SimpleGraph.Paley.Spectrum`.
-/

public section

open Finset SimpleGraph

namespace TauCeti

/-- **The spectrum of the Petersen graph.** The sorted adjacency eigenvalues of the Petersen graph
are `3` at index `0`, `1` at the indices `1, …, 5` and `-2` at the remaining indices `6, …, 9`. -/
theorem adjEigenvalues_petersenGraph
    (i : Fin (Fintype.card {s : Finset (Fin 5) | s.card = 2})) :
    petersenGraph.adjEigenvalues i =
      if (i : ℕ) = 0 then 3 else if (i : ℕ) ≤ 5 then 1 else -2 := by
  have h := petersenGraph_isSRGWith
  -- The vertices `{0, 1}` and `{0, 2}` meet, so they are not adjacent.
  have htop : petersenGraph ≠ ⊤ := fun heq ↦
    (by decide : ¬petersenGraph.Adj ⟨{0, 1}, by decide⟩ ⟨{0, 2}, by decide⟩)
      (heq ▸ (top_adj _ _).mpr (by decide))
  -- The discriminant is `(0 - 1)² + 4 (3 - 1) = 9 = 3²`, so the roots are `1` and `-2`.
  have hΔ : √(srgDiscriminant 3 0 1) = 3 := by
    rw [show srgDiscriminant 3 0 1 = 3 ^ 2 by norm_num [srgDiscriminant_def]]
    exact Real.sqrt_sq (by norm_num)
  have hr : srgEigenvalueR 3 0 1 = 1 := by
    rw [srgEigenvalueR_def, hΔ]
    norm_num
  have hs : srgEigenvalueS 3 0 1 = -2 := by
    rw [srgEigenvalueS_def, hΔ]
    norm_num
  -- The multiplicity formula reads `2 f · 3 = 9 · 3 - (6 - 9)`, so `f = 5`.
  have hf : petersenGraph.adjEigenMultiplicity (srgEigenvalueR 3 0 1) = 5 := by
    have hspec := (h.adjEigenMultiplicity_spec one_pos htop).2.1
    rw [hΔ] at hspec
    norm_num at hspec
    exact_mod_cast (by linarith : (petersenGraph.adjEigenMultiplicity (srgEigenvalueR 3 0 1) : ℝ)
      = 5)
  rw [h.adjEigenvalues_eq one_pos htop i, hf, hr, hs]
  norm_num

/-- **The adjacency spectrum of the Petersen graph**, as a multiset, is `3, 1⁵, (-2)⁴`. The sorted
form is `TauCeti.adjEigenvalues_petersenGraph`. -/
@[simp]
theorem adjSpectrum_petersenGraph :
    petersenGraph.adjSpectrum =
      (3 : ℝ) ::ₘ (Multiset.replicate 5 1 + Multiset.replicate 4 (-2)) := by
  have h : min 2 (Fintype.card (Fin 5) - 2) = 2 := by simp
  rw [adjSpectrum_kneserGraph two_pos (by simp), h, sum_range_succ, sum_range_one,
    add_comm (Multiset.replicate 5 _)]
  norm_num [Nat.choose]

/-- The smallest adjacency eigenvalue of the Petersen graph is `-2`. -/
@[simp]
theorem smallestEigenvalue_petersenGraph : petersenGraph.smallestEigenvalue = -2 := by
  rw [smallestEigenvalue_def, adjEigenvalues_petersenGraph, Fin.val_mk, petersenGraph_card.1]
  norm_num

/-- The nontrivial spectral radius of the Petersen graph, the largest absolute value of an
adjacency eigenvalue after the first, is `2`. -/
@[simp]
theorem nontrivialSpectralRadius_petersenGraph : petersenGraph.nontrivialSpectralRadius = 2 := by
  refine le_antisymm ((petersenGraph.nontrivialSpectralRadius_le_iff (by norm_num)).2
    fun i hi ↦ ?_) ?_
  · rw [adjEigenvalues_petersenGraph, ite_eq_right hi]
    split_ifs <;> norm_num
  · -- The smallest eigenvalue `-2` attains the bound.
    rw [nontrivialSpectralRadius_eq_max, smallestEigenvalue_petersenGraph]
    exact le_trans (by norm_num) (le_max_right _ _)

/-- **The Petersen graph attains Hoffman's ratio bound.** Its independence number `α = 4`
satisfies `α (3 - λₙ) = n (-λₙ)`, where `n = 10` and `λₙ = -2` is the smallest adjacency
eigenvalue; compare `SimpleGraph.indepNum_mul_le`. -/
theorem indepNum_mul_sub_smallestEigenvalue_petersenGraph :
    (petersenGraph.indepNum : ℝ) * (3 - petersenGraph.smallestEigenvalue) =
      Fintype.card {s : Finset (Fin 5) | s.card = 2} * -petersenGraph.smallestEigenvalue := by
  rw [indepNum_petersenGraph, smallestEigenvalue_petersenGraph, petersenGraph_card.1]
  norm_num

/-- Every vertex of the Petersen graph outside an independent set `S` of size `4` has exactly
`2 = -λₙ` neighbours in `S`. This is the equality case of Hoffman's ratio bound
(`SimpleGraph.card_neighbor_inter_eq_of_eq`). -/
theorem card_neighborFinset_inter_petersenGraph {S : Finset {s : Finset (Fin 5) | s.card = 2}}
    (hS : petersenGraph.IsIndepSet (S : Set {s : Finset (Fin 5) | s.card = 2})) (hcard : #S = 4)
    {v : {s : Finset (Fin 5) | s.card = 2}} (hv : v ∉ S) :
    #(petersenGraph.neighborFinset v ∩ S) = 2 := by
  have h4 := indepNum_mul_sub_smallestEigenvalue_petersenGraph
  rw [indepNum_petersenGraph] at h4
  have h := card_neighbor_inter_eq_of_eq petersenGraph_card.2.1 hS
    (by rw [hcard]; exact_mod_cast h4) hv
  rw [smallestEigenvalue_petersenGraph, neg_neg] at h
  exact_mod_cast h

end TauCeti
