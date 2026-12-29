/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Clique
public import TauCeti.Combinatorics.SimpleGraph.StrongProduct

import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Bounds
import TauCeti.Combinatorics.SimpleGraph.Coloring.Fractional.Operations
import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Uniqueness

/-!
# Fractional clique covers of the pentagon

The fractional clique cover number of a graph is the fractional chromatic number of its
complement. For the pentagon `C₅` it is `5 / 2`. From below, the constant vertex weight `1 / 2`
has total weight `5 / 2` and gives every clique weight at most `1`, as no clique of `C₅` has more
than two vertices. From above, the weight `1 / 2` on each of the five edges covers every vertex
with total weight `1`. The proof below instead uses that `C₅` is vertex-transitive and isomorphic
to its complement, so that the value is `n / α = 5 / 2`.

The value is not an integer, so it differs from the clique cover number of `C₅`, which is `3`, and
from the independence number, which is `2`. The values of `C₅ ⊠ C₅` and of the disjoint union of
`C₅` and a point follow by multiplicativity and additivity.
-/

public section

open Finset SimpleGraph

namespace TauCeti.FractionalColoringExample

/-- The constant weight `1 / 2` on the vertices of the pentagon gives every clique total weight at
most `1`. -/
theorem isFractionalClique_compl_cycleGraph_five :
    (cycleGraph 5)ᶜ.IsFractionalClique fun _ ↦ 1 / 2 := by
  refine isFractionalClique_compl_iff.2 ⟨fun _ ↦ by norm_num, fun s hs ↦ ?_⟩
  have h : (#s : ℝ) ≤ 2 := by
    exact_mod_cast hs.card_le_cliqueNum.trans_eq ((cliqueNum_cycleGraph 5).trans (by simp))
  rw [sum_const, nsmul_eq_mul]
  linarith

/-- The fractional clique cover number of the pentagon is `5 / 2`. -/
theorem fractionalChromaticNumber_compl_cycleGraph_five :
    (cycleGraph 5)ᶜ.fractionalChromaticNumber = 5 / 2 := by
  obtain ⟨e⟩ := nonempty_iso_compl_cycleGraph_five
  have h : (cycleGraph 5).indepNum = 2 := by
    rw [indepNum_congr e, indepNum_compl, cliqueNum_cycleGraph]
    simp
  rw [← fractionalChromaticNumber_congr e,
    (isVertexTransitive_cycleGraph 5).fractionalChromaticNumber_eq, h]
  simp

/-- The constant weight `1 / 2` on the pentagon is optimal. -/
example : ∑ _ : Fin 5, (1 / 2 : ℝ) = (cycleGraph 5)ᶜ.fractionalChromaticNumber := by
  rw [fractionalChromaticNumber_compl_cycleGraph_five]
  norm_num

/-- The fractional clique cover number of `C₅ ⊠ C₅` is `(5 / 2) ^ 2 = 25 / 4`. -/
example : (cycleGraph 5 ⊠ cycleGraph 5)ᶜ.fractionalChromaticNumber = 25 / 4 := by
  rw [fractionalChromaticNumber_compl_strongProd, fractionalChromaticNumber_compl_cycleGraph_five]
  norm_num

/-- The fractional clique cover number of the disjoint union of `C₅` and a point is
`5 / 2 + 1 = 7 / 2`. -/
example : (cycleGraph 5 ⊕g (⊥ : SimpleGraph (Fin 1)))ᶜ.fractionalChromaticNumber = 7 / 2 := by
  rw [fractionalChromaticNumber_compl_sum, fractionalChromaticNumber_compl_cycleGraph_five]
  norm_num

end TauCeti.FractionalColoringExample
