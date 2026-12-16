/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Grid.Homology.FullyBlocked.Invariance
public import TauCeti.KnotTheory.Grid.Homology.Series.FullyBlocked

/-!
# Grid-move invariance of the bigraded series of simply blocked homology of links

For a grid diagram `G` of size `n` presenting an `ℓ`-component link and a set `S` containing
exactly one column of each component, simply blocked grid homology `G-hat` is the partially blocked
grid homology of `S`, with the (`O`-Maslov, collapsed Alexander) bigrading. This file proves that
when `ℓ` is odd its Poincaré series
`TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries` is a grid-move
invariant: diagrams related by grid moves have the same series, whatever the blocked columns
(`OddComponentGridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_movesTo`).
Since a finite-dimensional bigraded vector space over `𝔽₂` is determined by its Poincaré series,
this says that `G-hat` of a link with an odd number of components is invariant as a bigraded vector
space.

The proof cancels factors of `W` from the invariance of fully blocked grid homology up to
stabilization. If the `n × n` diagram `G` and the `m × m` diagram `G'` are related by grid moves,
the Poincaré series of fully blocked grid homology satisfy `P(GH~(G)) W^m = P(GH~(G')) W^n`
(`OddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries_mul_W_pow_eq_of_movesTo`),
while `P(GH~(G)) = P(G-hat(G)) W^(n - ℓ)` in collapsed bidegrees
(`TauCeti.GridDiagram.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow`), and the
two bigradings of `GH~` differ by a shift depending only on `ℓ`, which grid moves preserve
(`TauCeti.OddComponentGridDiagram.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq`).
So `P(G-hat(G)) W^(n - ℓ + m) = P(G-hat(G')) W^(m - ℓ + n)`, and multiplication by `W` is
injective. For a knot the invariance of `G-hat` is
`TauCeti.GridDiagram.IsKnot.bigradedSimplyBlockedHomologyIsomorphic_of_movesTo`, which also
supplies the isomorphism.

## Main results

* `OddComponentGridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_movesTo`:
  for links with an odd number of components, the bigraded Poincaré series of `G-hat` is a
  grid-move invariant.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 8.2 (Proposition 8.2.8, `GH~ ≅ G-hat ⊗ W ^ (n - ℓ)`, and the
  invariance of `G-hat` of a link under grid moves).
-/

public section

namespace TauCeti.OddComponentGridDiagram

open GridDiagram

variable {n m : ℕ}

/-- **Grid-move invariance of the bigraded series of `G-hat` of a link with an odd number of
components.** If the grid diagrams `G` and `G'` are related by grid moves and `S` and `S'` contain
exactly one column of each link component of `G` and of `G'`, then the simply blocked grid
homologies blocking `S` and `S'` have the same Poincaré series in (`O`-Maslov, collapsed Alexander)
bidegrees. -/
theorem collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_movesTo
    {G : OddComponentGridDiagram n} {G' : OddComponentGridDiagram m} (h : MovesTo G.val G'.val)
    {S : Finset (Fin n)} {S' : Finset (Fin m)}
    (hS : Set.BijOn G.val.componentOfColumn S Set.univ)
    (hS' : Set.BijOn G'.val.componentOfColumn S' Set.univ) :
    G.val.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
        (G.val.exists_mem_sameCycle_of_surjOn hS.surjOn) =
      G'.val.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
        (G'.val.exists_mem_sameCycle_of_surjOn hS'.surjOn) := by
  have hℓ := h.componentCount_eq
  -- `ℓ ≤ n` and `ℓ ≤ m`, so both sides below carry `n - ℓ + m = m - ℓ + n` factors of `W`.
  have hn := (G.val.card_eq_componentCount_of_bijOn hS).symm.trans_le (Finset.card_le_univ S)
  have hm := (G'.val.card_eq_componentCount_of_bijOn hS').symm.trans_le (Finset.card_le_univ S')
  rw [Fintype.card_fin] at hn hm
  refine mul_left_injective₀
    (pow_ne_zero (n - G.val.componentCount + m) Bigraded.W_ne_zero) ?_
  -- `s` is the shift between the two bigradings of `GH~`, the same for `G` and `G'`.
  set s : Bigraded.Series :=
    AddMonoidAlgebra.single ((0 : ℤ), ((G.val.componentCount : ℤ) - 1) / 2) 1
  have hG := G.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq
  have hG' := G'.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq
  rw [hℓ] at hG'
  calc G.val.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
          (G.val.exists_mem_sameCycle_of_surjOn hS.surjOn) *
        Bigraded.W ^ (n - G.val.componentCount + m)
      = G.val.collapsedBigradedFullyBlockedHomologyPoincareSeries * Bigraded.W ^ m := by
        rw [G.val.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow hS,
          pow_add, mul_assoc]
    _ = bigradedFullyBlockedHomologyPoincareSeries G * Bigraded.W ^ m * s := by
        rw [hG]
        ring
    _ = bigradedFullyBlockedHomologyPoincareSeries G' * Bigraded.W ^ n * s := by
        rw [bigradedFullyBlockedHomologyPoincareSeries_mul_W_pow_eq_of_movesTo h]
    _ = G'.val.collapsedBigradedFullyBlockedHomologyPoincareSeries * Bigraded.W ^ n := by
        rw [hG']
        ring
    _ = G'.val.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
            (G'.val.exists_mem_sameCycle_of_surjOn hS'.surjOn) *
          Bigraded.W ^ (n - G.val.componentCount + m) := by
        rw [G'.val.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow hS',
          hℓ, mul_assoc, ← pow_add, show m - G.val.componentCount + n =
            n - G.val.componentCount + m by omega]

end TauCeti.OddComponentGridDiagram
