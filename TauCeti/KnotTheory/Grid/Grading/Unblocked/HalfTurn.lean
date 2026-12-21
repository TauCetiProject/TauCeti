/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Differential.HalfTurn
public import TauCeti.KnotTheory.Grid.Grading.HalfTurn
public import TauCeti.KnotTheory.Grid.Grading.Unblocked.Collapsed

/-!
# The half-turn preserves the bigrading of the unblocked grid complex

The half-turn of the torus carries a grid diagram `G` to `G.rotate` and its grid states to their
images under `GridState.halfTurn`; on unblocked chains it also reverses the indices of the
coefficient variables (`GridChain.halfTurnRenameEquiv`, in `Differential/HalfTurn.lean`). It
preserves the `O`-Maslov grading and the collapsed Alexander grading of grid states, so on chains
it preserves the (`O`-Maslov, collapsed Alexander) bigrading of a diagram with any number of
components. For an odd number of components the knot-normalized bigrading is a shift of it, so
the half-turn preserves that bigrading too. These chain-level statements work over commutative
semirings. `Homology/HalfTurn.lean` descends the odd-component statement to `GH⁻`; the collapsed
one is used at chain level, by
`TauCeti.GridDiagram.stabilizeXSuccChainMap_mem_collapsedBigradedChainMinusPiece`.

## Main results

* `TauCeti.GridDiagram.halfTurnRenameEquiv_mem_collapsedBigradedChainMinusPiece`: the half-turn
  preserves the (`O`-Maslov, collapsed Alexander) bigrading of unblocked chains.
* `TauCeti.OddComponentGridDiagram.halfTurnRenameEquiv_mem_bigradedChainMinusPiece`: for an odd
  number of components it preserves the `O`-Maslov--Alexander bigrading of unblocked chains.

## References

The symmetries of grid diagrams are in Ozsváth--Stipsicz--Szabó, *Grid Homology for Knots and
Links*, Chapter 3, and the unblocked grid complex is defined in Chapter 4.6.
-/

public section

open MvPolynomial

namespace TauCeti

namespace GridDiagram

/-- The half-turn, including reversal of coefficient-variable indices, preserves the
(`O`-Maslov, collapsed Alexander) bigrading of unblocked chains, for a diagram with any number of
components. -/
theorem halfTurnRenameEquiv_mem_collapsedBigradedChainMinusPiece {n : ℕ} (G : GridDiagram n)
    (R : Type*) [CommSemiring R] {g : ℤ × ℤ} {c : GridChainMinus R n}
    (hc : c ∈ G.collapsedBigradedChainMinusPiece R g) :
    GridChain.halfTurnRenameEquiv R c ∈ G.rotate.collapsedBigradedChainMinusPiece R g := by
  classical
  rw [mem_collapsedBigradedChainMinusPiece] at hc ⊢
  intro x e he
  rw [GridChain.halfTurnRenameEquiv_apply,
    support_rename_of_injective Fin.rev_injective, Finset.mem_image] at he
  obtain ⟨e, he, rfl⟩ := he
  have hM := G.maslovOℤ_rotate_halfTurn x.halfTurn
  have hA := G.collapsedAlexander_rotate_halfTurn x.halfTurn
  rw [GridState.halfTurn_halfTurn] at hM hA
  have hdegree : G.rotate.collapsedMonomialBidegree x (e.mapDomain Fin.rev) =
      G.collapsedMonomialBidegree x.halfTurn e := by
    apply Prod.ext <;>
      simp only [collapsedMonomialBidegree_fst, collapsedMonomialBidegree_snd, hM, hA,
        Finsupp.degree_mapDomain]
  rw [hdegree]
  exact hc x.halfTurn e he

end GridDiagram

namespace OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n) (R : Type*) [CommSemiring R]

/-- The half-turn, including reversal of coefficient-variable indices, preserves the full
`O`-Maslov--Alexander bigrading of unblocked chains. -/
theorem halfTurnRenameEquiv_mem_bigradedChainMinusPiece {g : ℤ × ℤ} {c : GridChainMinus R n}
    (hc : c ∈ G.bigradedChainMinusPiece R g) :
    GridChain.halfTurnRenameEquiv R c ∈ G.rotate.bigradedChainMinusPiece R g := by
  rw [← collapsedBigradedChainMinusPiece_add_eq_bigradedChainMinusPiece] at hc ⊢
  rw [val_rotate, GridDiagram.componentCount_rotate]
  exact G.val.halfTurnRenameEquiv_mem_collapsedBigradedChainMinusPiece R hc

end OddComponentGridDiagram

end TauCeti
