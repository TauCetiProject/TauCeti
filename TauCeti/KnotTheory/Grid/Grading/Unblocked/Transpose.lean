/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Differential.Transpose
public import TauCeti.KnotTheory.Grid.Grading.Unblocked.Collapsed

/-!
# The diagonal reflection preserves the bigrading of the unblocked grid complex

The diagonal reflection carries a grid diagram `G` to `G.transpose` and its grid states to their
reflections; on unblocked chains it also renames the coefficient variables along the permutation
`G.O` (`GridDiagram.transposeRenameEquiv`, in `Differential/Transpose.lean`). It preserves the
`O`-Maslov grading and the collapsed Alexander grading of grid states, so on chains it preserves
the (`O`-Maslov, collapsed Alexander) bigrading of a diagram with any number of components. For an
odd number of components the knot-normalized bigrading is a shift of it, so the reflection
preserves that bigrading too. These chain-level statements work over commutative semirings;
`Homology/Transpose.lean` descends them to `GH⁻`.

## Main results

* `TauCeti.GridDiagram.transposeRenameEquiv_mem_collapsedBigradedChainMinusPiece`: the diagonal
  reflection preserves the (`O`-Maslov, collapsed Alexander) bigrading of unblocked chains.
* `TauCeti.OddComponentGridDiagram.transposeRenameEquiv_mem_bigradedChainMinusPiece`: for an odd
  number of components it preserves the `O`-Maslov--Alexander bigrading of unblocked chains.

## References

The symmetries of grid diagrams are in Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and
Links*, Chapter 3, and the unblocked grid complex is defined in Chapter 4.6.
-/

public section

open MvPolynomial

namespace TauCeti

namespace GridDiagram

/-- The diagonal reflection, including the renaming of the coefficient variables along `G.O`,
preserves the (`O`-Maslov, collapsed Alexander) bigrading of unblocked chains, for a diagram with
any number of components. -/
theorem transposeRenameEquiv_mem_collapsedBigradedChainMinusPiece {n : ℕ} (G : GridDiagram n)
    (R : Type*) [CommSemiring R] {g : ℤ × ℤ} {c : GridChainMinus R n}
    (hc : c ∈ G.collapsedBigradedChainMinusPiece R g) :
    G.transposeRenameEquiv R c ∈ G.transpose.collapsedBigradedChainMinusPiece R g := by
  classical
  rw [mem_collapsedBigradedChainMinusPiece] at hc ⊢
  intro x e he
  rw [transposeRenameEquiv_apply, support_rename_of_injective G.O.toPerm.injective,
    Finset.mem_image] at he
  obtain ⟨e, he, rfl⟩ := he
  have hM := G.maslovOℤ_transpose x.transpose
  have hA := G.collapsedAlexander_transpose x.transpose
  rw [GridState.transpose_transpose] at hM hA
  have hdegree : G.transpose.collapsedMonomialBidegree x (e.mapDomain G.O.toPerm) =
      G.collapsedMonomialBidegree x.transpose e := by
    apply Prod.ext <;>
      simp only [collapsedMonomialBidegree_fst, collapsedMonomialBidegree_snd, hM, hA,
        Finsupp.degree_mapDomain]
  rw [hdegree]
  exact hc x.transpose e he

end GridDiagram

namespace OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*) [CommSemiring R]

/-- The diagonal reflection, including the renaming of the coefficient variables along `G.O`,
preserves the full `O`-Maslov--Alexander bigrading of unblocked chains. -/
theorem transposeRenameEquiv_mem_bigradedChainMinusPiece {g : ℤ × ℤ} {c : GridChainMinus R n}
    (hc : c ∈ G.bigradedChainMinusPiece R g) :
    G.val.transposeRenameEquiv R c ∈ G.transpose.bigradedChainMinusPiece R g := by
  rw [← collapsedBigradedChainMinusPiece_add_eq_bigradedChainMinusPiece] at hc ⊢
  rw [val_transpose, GridDiagram.componentCount_transpose]
  exact G.val.transposeRenameEquiv_mem_collapsedBigradedChainMinusPiece R hc

end OddComponentGridDiagram

end TauCeti
