/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Schensted.Symmetry
public import TauCeti.Combinatorics.Young.StandardTableau.Skew.Chain

/-!
# The insertion and recording tableaux of a permutation as saturated chains

A standard Young tableau with `n` cells is the same thing as a saturated chain
`∅ = κ₀ ⋖ κ₁ ⋖ ⋯ ⋖ κₙ` in Young's lattice: the diagram `κ_k` consists of the cells labelled below
`k` (`TauCeti.SkewStandardYoungTableau.chainEquiv`). For a permutation `σ` of `Fin n` these chains
are two edges of the growth diagram `σ.rskGrowth`: the diagrams `σ.rskGrowth n k` form the chain of
the insertion tableau, and the diagrams `σ.rskGrowth i n` form the chain of the recording tableau.
Since Fomin's local rules determine the growth diagram (`Equiv.Perm.IsRSKGrowth.eq_rskGrowth`), they
determine both tableaux.

The chain of a tableau `T` of straight shape is written as the chain of the skew tableau
`(SkewStandardYoungTableau.botEquiv _).symm T` with empty inner diagram, whose diagrams are defined
for every natural number and constant from the number of cells on. For the cutoffs that are labels
of `T` the diagrams are also stated as `TauCeti.StandardYoungTableau.initialDiagram`.

## Main results

* `Equiv.Perm.initialDiagram_botEquiv_symm_snd_fst_rsk_apply`: the chain of the insertion tableau
  is the edge `i = n` of the growth diagram.
* `Equiv.Perm.initialDiagram_botEquiv_symm_snd_snd_rsk_apply`: the chain of the recording tableau
  is the edge `k = n` of the growth diagram.

## References

* S. Fomin, *Schensted algorithms for dual graded graphs*, J. Algebraic Combin. 4 (1995), 5--45.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Theorem 7.13.5.
* Axiom Math, *Stanley's Enumerative Combinatorics formalized in Lean 4*
  (https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0), by Colin Defant. The two main results
  correspond to `EnumerativeCombinatorics.rsk_permNatMatrix_eq_growth` in
  `EnumerativeCombinatorics/YoungTableau/GrowthDiagram.lean`, which says that the tableaux of the
  two chains are the insertion and recording tableaux. Here the chains of the two tableaux are
  computed instead: that of the recording tableau from the recording word, and that of the insertion
  tableau from the symmetry `Equiv.Perm.rsk_inv`.
-/

public section

namespace Equiv.Perm

open TauCeti SkewStandardYoungTableau

variable {n : ℕ}

/-- **The chain of the recording tableau** of a permutation `σ` is the edge `k = n` of its growth
diagram: the cells of the recording tableau labelled below `i` form the diagram
`σ.rskGrowth i n`. -/
@[simp]
theorem initialDiagram_botEquiv_symm_snd_snd_rsk_apply (σ : Equiv.Perm (Fin n)) (i : ℕ) :
    ((botEquiv _).symm (rsk n σ).2.2).initialDiagram i = σ.rskGrowth i n := by
  refine YoungDiagram.rowLen_injective <| funext fun r => ?_
  -- Row `r` of both diagrams counts the letters `r` among the first `i` letters of the recording
  -- word of `σ`.
  rw [rowLen_initialDiagram_botEquiv_symm, rowWord_rsk_apply, rskGrowth_of_le_right _ _ le_rfl,
    List.rowLen_wordShape, length_getD_robinsonSchensted_fst, List.robinsonSchensted_take_snd]

/-- **The chain of the insertion tableau** of a permutation `σ` is the edge `i = n` of its growth
diagram: the cells of the insertion tableau labelled below `k` form the diagram
`σ.rskGrowth n k`. -/
@[simp]
theorem initialDiagram_botEquiv_symm_snd_fst_rsk_apply (σ : Equiv.Perm (Fin n)) (k : ℕ) :
    ((botEquiv _).symm (rsk n σ).2.1).initialDiagram k = σ.rskGrowth n k := by
  have h := σ⁻¹.initialDiagram_botEquiv_symm_snd_snd_rsk_apply k
  rwa [rsk_inv, rskGrowth_inv] at h

/-- For a label `i`, the cells labelled below `i` in the recording tableau of a permutation `σ` form
the diagram `σ.rskGrowth i n` of its growth diagram. -/
@[simp]
theorem initialDiagram_snd_snd_rsk_apply (σ : Equiv.Perm (Fin n))
    (i : Fin (YoungDiagram.ofPartition (rsk n σ).1).card) :
    (rsk n σ).2.2.initialDiagram i = σ.rskGrowth i n := by
  rw [← initialDiagram_botEquiv_symm, initialDiagram_botEquiv_symm_snd_snd_rsk_apply]

/-- For a label `k`, the cells labelled below `k` in the insertion tableau of a permutation `σ` form
the diagram `σ.rskGrowth n k` of its growth diagram. -/
@[simp]
theorem initialDiagram_snd_fst_rsk_apply (σ : Equiv.Perm (Fin n))
    (k : Fin (YoungDiagram.ofPartition (rsk n σ).1).card) :
    (rsk n σ).2.1.initialDiagram k = σ.rskGrowth n k := by
  rw [← initialDiagram_botEquiv_symm, initialDiagram_botEquiv_symm_snd_fst_rsk_apply]

end Equiv.Perm
