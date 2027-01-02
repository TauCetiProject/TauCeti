/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Hypercube.Folded
public import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Multiplicity

/-!
# The folded 5-cube

The folded `5`-cube `TauCeti.foldedCube 4`, also called the (`5`-regular) Clebsch graph, has as
vertices the sixteen words of length four over `ZMod 2`, two words being adjacent when they differ
in exactly one coordinate or in all four. It is strongly regular with parameters
`(16, 5, 0, 2)`: it has no triangle, and two distinct nonadjacent vertices, which differ in
exactly two or three coordinates, have exactly two common neighbours. Its restricted eigenvalues
are `r = 1` and `s = -3`, and the multiplicity formulas give them the multiplicities `10` and
`5`, so its adjacency spectrum is `5¹ 1¹⁰ (-3)⁵`.

## Main results

* `TauCeti.foldedCube_four_isSRGWith`: the folded `5`-cube has parameters `(16, 5, 0, 2)`.
* `TauCeti.foldedCube_four_ne_top`: it is not complete.
* `TauCeti.adjSpectrum_foldedCube_four`: its adjacency spectrum is `5¹ 1¹⁰ (-3)⁵`.

## Implementation notes

The degree comes from `TauCeti.foldedCube_isRegularOfDegree`. The counts of common neighbours
are checked by evaluating them over all pairs of vertices in the kernel (`decide +kernel`).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Section 9.1 (the spectrum of a strongly regular graph, Theorem 9.1.3).
* A. E. Brouwer, A. M. Cohen and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989,
  Section 9.2 (Hamming graphs and folded cubes).
-/

public section

open SimpleGraph

namespace TauCeti

/-- **The folded `5`-cube** (the Clebsch graph) is strongly regular with parameters
`(16, 5, 0, 2)`. -/
theorem foldedCube_four_isSRGWith : (foldedCube 4).IsSRGWith 16 5 0 2 where
  card := by simp
  regular := foldedCube_isRegularOfDegree (by norm_num)
  of_adj := by decide +kernel
  of_not_adj := by unfold Pairwise; decide +kernel

/-- The folded `5`-cube is not complete: the zero word is not adjacent to a word of weight
two. -/
theorem foldedCube_four_ne_top : foldedCube 4 ≠ ⊤ :=
  ne_top_iff_exists_not_adj.2 ⟨0, ![1, 1, 0, 0], by decide, by decide⟩

/-- **The spectrum of the folded `5`-cube**: the eigenvalue `5` is simple, `1` has multiplicity
`10` and `-3` has multiplicity `5`. -/
@[simp]
theorem adjSpectrum_foldedCube_four :
    (foldedCube 4).adjSpectrum =
      5 ::ₘ (Multiset.replicate 10 (1 : ℝ) + Multiset.replicate 5 (-3 : ℝ)) := by
  exact_mod_cast foldedCube_four_isSRGWith.adjSpectrum_eq_of_add_eq_of_mul_eq (θ := 1) (τ := -3)
    (a := 10) (b := 5) (by norm_num) (by norm_num) rfl (by norm_num)

end TauCeti
