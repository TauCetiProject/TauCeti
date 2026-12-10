/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bigraded.Stabilization
public import TauCeti.KnotTheory.Grid.Homology.PartiallyBlocked.Bigraded
public import TauCeti.KnotTheory.Grid.Homology.Series.SimplyBlocked
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# The bigraded series of fully blocked grid homology

For a grid diagram `G` of size `n` presenting an `ℓ`-component link, fully blocked grid homology is
simply blocked grid homology tensored with `n - ℓ` copies of the two-dimensional bigraded space
`W`, which has one generator in bidegree `(0, 0)` and one in bidegree `(-1, -1)`. At the level of
Poincaré series over `𝔽₂` this reads

`P(GH~(G)) = P(G-hat(G)) * W ^ (n - ℓ)`

(`TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_univ_eq_mul_W_pow`),
in the (`O`-Maslov, collapsed Alexander) bidegrees, the collapsed Alexander grading being
`(M_O - M_X) / 2 - (n - ℓ) / 2`. It refines the dimension count `dim GH~ = 2 ^ (n - ℓ) dim G-hat`
(`TauCeti.GridDiagram.finrank_fullyBlockedHomology_eq_two_pow_sub_componentCount_mul`) to each
bidegree, and the two series have the same class modulo `W`-stabilization
(`TauCeti.Bigraded.stableMk_mul_W_pow`).

Both sides are partially blocked grid homologies `TauCeti.GridDiagram.partiallyBlockedHomology`,
which interpolate between `G-hat` (one blocked column on each component) and `GH~` (every column
blocked), so the statement is about the Poincaré series
`TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries` of the collapsed
bigrading of the partially blocked homology of a set of columns meeting every component. Blocking
one more column `t` on the component of a blocked column `i` splits the homology along a homotopy
from `V_t` to `V_i`, which has bidegree `(-1, -1)`; so the bidegree-`g` piece after blocking `t`
has the rank of the bidegree-`g` piece plus that of the bidegree-`(g + (1, 1))` piece before
(`TauCeti.GridDiagram.rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_insert`). This is
the coefficient formula `(P * W)(g) = P(g) + P(g + (1, 1))` of `TauCeti.Bigraded.W`, so blocking
the columns of `T ⊇ S` multiplies the series by `W ^ (|T| - |S|)`.

At the two ends the series is that of `GH~` and, for a knot, that of `G-hat`, in the bigradings
these carry on their own. For an odd number `ℓ` of components the series of every column is the
`(O-Maslov, Alexander)` series of `GH~` shifted by `(0, (ℓ - 1) / 2)`
(`TauCeti.OddComponentGridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_univ`);
for a knot the series of one column is that of `G-hat`
(`TauCeti.GridDiagram.IsKnot.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_singleton`),
which gives the knot form `P(GH~(G)) = P(G-hat(G)) * W ^ (n - 1)`
(`TauCeti.GridDiagram.IsKnot.bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow`).

## Main definitions

* `TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries`: the Poincaré
  series of the partially blocked homology of a set of columns meeting every link component, in
  collapsed bidegrees.

## Main results

* `TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_mul_W_pow`:
  blocking further columns of blocked components multiplies the series by a power of `W`.
* `TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_univ_eq_mul_W_pow`:
  the Poincaré series of `GH~` of a link is that of `G-hat` times `W ^ (n - ℓ)`.
* `TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_bijOn`: the
  Poincaré series of `G-hat` of a link does not depend on the blocked markings.
* `TauCeti.OddComponentGridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_univ`:
  for an odd number of components, comparison with the series of `GH~`.
* `TauCeti.GridDiagram.IsKnot.bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow`: the
  Poincaré series of `GH~` of a knot grid of size `n` is that of `G-hat` times `W ^ (n - 1)`.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 4.6 (Proposition 4.6.15: `GH~ ≅ G-hat ⊗ W ^ (n - 1)` as
  bigraded vector spaces for a knot) and Section 8.2 (Proposition 8.2.8:
  `GH~ ≅ G-hat ⊗ W ^ (n - ℓ)` for an `ℓ`-component link).
* C. Manolescu, P. Ozsváth, Z. Szabó, D. Thurston, *On combinatorial link Floer homology*,
  Geom. Topol. 11 (2007), [arXiv:math/0610559](https://arxiv.org/abs/math/0610559), Section 2.
-/

public section

namespace TauCeti.GridDiagram

variable {n : ℕ} (G : GridDiagram n)

local notation "F" => ZMod 2

/-! ### The Poincaré series of partially blocked homology -/

/-- If the columns `S` meet every link component, only finitely many collapsed bidegree pieces of
the partially blocked homology of `S` are nonzero, since that homology is finite-dimensional. -/
private theorem finite_support_finrank_collapsedBigradedPartiallyBlockedHomologyGrading_piece
    {S : Finset (Fin n)} (hS : Set.SurjOn G.componentOfColumn S Set.univ) :
    (Function.support fun g => Module.finrank F
      ((G.collapsedBigradedPartiallyBlockedHomologyGrading S).piece g)).Finite := by
  have := G.finite_partiallyBlockedHomology (G.exists_mem_sameCycle_of_surjOn hS)
  exact (G.collapsedBigradedPartiallyBlockedHomologyGrading S).finite_piece_ne_bot.subset
    fun g hg hbot => by
      rw [Function.mem_support, hbot, finrank_bot] at hg
      exact hg rfl

/-- The bigraded Poincaré series of the partially blocked grid homology of a set `S` of columns
meeting every link component, in the (`O`-Maslov, collapsed Alexander) bidegrees: its coefficient
in bidegree `g` is the dimension of the bidegree-`g` piece. When `S` contains exactly one column of
each component it is the Poincaré series of simply blocked grid homology `G-hat` of the link, and
when `S` contains every column it is that of fully blocked grid homology `GH~`. -/
noncomputable def collapsedBigradedPartiallyBlockedHomologyPoincareSeries {S : Finset (Fin n)}
    (hS : Set.SurjOn G.componentOfColumn S Set.univ) : Bigraded.Series :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.ofSupportFinite _
    (G.finite_support_finrank_collapsedBigradedPartiallyBlockedHomologyGrading_piece hS)

/-- Each coefficient is the dimension of the corresponding homogeneous piece of partially blocked
homology. -/
@[simp]
theorem coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries {S : Finset (Fin n)}
    (hS : Set.SurjOn G.componentOfColumn S Set.univ) (g : ℤ × ℤ) :
    (G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS).coeff g =
      Module.finrank F ((G.collapsedBigradedPartiallyBlockedHomologyGrading S).piece g) := by
  rw [collapsedBigradedPartiallyBlockedHomologyPoincareSeries, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.ofSupportFinite_coe]

/-- The total dimension of the series is the dimension of the partially blocked homology. -/
@[simp]
theorem totalDim_collapsedBigradedPartiallyBlockedHomologyPoincareSeries {S : Finset (Fin n)}
    (hS : Set.SurjOn G.componentOfColumn S Set.univ) :
    Bigraded.totalDim (G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS) =
      Module.finrank F (G.partiallyBlockedHomology S) := by
  have := G.finite_partiallyBlockedHomology (G.exists_mem_sameCycle_of_surjOn hS)
  rw [Bigraded.totalDim_apply, ← finsum_finrank_eq_finrank_of_isInternal
    (G.collapsedBigradedPartiallyBlockedHomologyGrading S).isInternal
    (G.collapsedBigradedPartiallyBlockedHomologyGrading S).finite_piece_ne_bot,
    finsum_eq_sum_of_support_subset _ (s :=
      (G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS).coeff.support) fun g hg => ?_]
  · simp only [Finsupp.sum, coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries]
  · rwa [Finset.mem_coe, Finsupp.mem_support_iff,
      coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries]

/-- Blocking the columns of `D`, disjoint from columns `S` that meet every link component,
multiplies the series of `S` by `W ^ |D|`, bidegree by bidegree. -/
private theorem rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_union
    {S : Finset (Fin n)} (hS : Set.SurjOn G.componentOfColumn S Set.univ) {D : Finset (Fin n)}
    (hSD : Disjoint S D) (g : ℤ × ℤ) :
    Module.rank F ((G.collapsedBigradedPartiallyBlockedHomologyGrading (S ∪ D)).piece g) =
      (G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS * Bigraded.W ^ D.card).coeff
        g := by
  induction D using Finset.induction_on generalizing g with
  | empty =>
    have := G.finite_partiallyBlockedHomology (G.exists_mem_sameCycle_of_surjOn hS)
    rw [Finset.union_empty, Finset.card_empty, pow_zero, mul_one,
      coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries, Module.finrank_eq_rank]
  | insert t D htD ih =>
    rw [Finset.disjoint_insert_right] at hSD
    obtain ⟨i, hi, hti⟩ := G.exists_mem_sameCycle_of_surjOn hS t
    rw [Finset.union_insert, rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_insert _
      hti (Finset.mem_union_left D hi) (by simp [hSD.1, htD]), ih hSD.2 g, ih hSD.2 (g + (1, 1)),
      Finset.card_insert_of_notMem htD, pow_succ, ← mul_assoc, Bigraded.coeff_mul_W, Nat.cast_add]

/-- **Blocking further columns multiplies the series by a power of `W`.** If the columns `S` meet
every link component and `S ⊆ T`, the Poincaré series of the partially blocked homology of `T` is
that of `S` times `W ^ (|T| - |S|)`. -/
theorem collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_mul_W_pow
    {S T : Finset (Fin n)} (hS : Set.SurjOn G.componentOfColumn S Set.univ)
    (hT : Set.SurjOn G.componentOfColumn T Set.univ) (hST : S ⊆ T) :
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hT =
      G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS *
        Bigraded.W ^ (T.card - S.card) := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  have h := G.rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_union hS
    (Finset.disjoint_sdiff (t := T)) g
  rw [Finset.union_sdiff_of_subset hST, Finset.card_sdiff_of_subset hST] at h
  rw [coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries]
  exact Module.finrank_eq_of_rank_eq h

/-- **Fully blocked grid homology of a link is `G-hat ⊗ W ^ (n - ℓ)`, bigraded.** For a grid of
size `n` presenting an `ℓ`-component link and a set `S` containing exactly one column of each
component, the collapsed-bidegree Poincaré series of fully blocked grid homology `GH~` (the
partially blocked homology of every column) is that of simply blocked grid homology `G-hat`
(the partially blocked homology of `S`) times `W ^ (n - ℓ)`, where `W` has one generator in
bidegree `(0, 0)` and one in bidegree `(-1, -1)`. -/
theorem collapsedBigradedPartiallyBlockedHomologyPoincareSeries_univ_eq_mul_W_pow
    {S : Finset (Fin n)} (hS : Set.BijOn G.componentOfColumn S Set.univ) :
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries G.surjOn_componentOfColumn_univ =
      G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS.surjOn *
        Bigraded.W ^ (n - G.componentCount) := by
  rw [G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_mul_W_pow hS.surjOn
    G.surjOn_componentOfColumn_univ (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
    G.card_eq_componentCount_of_bijOn hS]

/-- **The Poincaré series of `G-hat` of a link does not depend on the blocked markings.** Any two
sets containing exactly one column of each link component give partially blocked homologies with
the same Poincaré series. -/
theorem collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_bijOn
    {S S' : Finset (Fin n)} (hS : Set.BijOn G.componentOfColumn S Set.univ)
    (hS' : Set.BijOn G.componentOfColumn S' Set.univ) :
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS.surjOn =
      G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS'.surjOn :=
  AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => by
    simp only [coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries,
      G.finrank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_eq_of_bijOn hS hS' g])

end TauCeti.GridDiagram

namespace TauCeti.OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n)

local notation "F" => ZMod 2

/-- **Comparison with the series of `GH~`.** For a grid diagram with an odd number `ℓ` of
components, the collapsed-bidegree Poincaré series of the partially blocked homology of every
column is the `(O-Maslov, Alexander)` Poincaré series of fully blocked grid homology `GH~` shifted
by `(0, (ℓ - 1) / 2)`. -/
theorem collapsedBigradedPartiallyBlockedHomologyPoincareSeries_univ :
    G.val.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
        G.val.surjOn_componentOfColumn_univ =
      G.bigradedFullyBlockedHomologyPoincareSeries *
        AddMonoidAlgebra.single (0, ((G.val.componentCount : ℤ) - 1) / 2) 1 := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  obtain ⟨h, rfl⟩ : ∃ h, h + (0, ((G.val.componentCount : ℤ) - 1) / 2) = g :=
    ⟨g - (0, ((G.val.componentCount : ℤ) - 1) / 2), sub_add_cancel _ _⟩
  rw [GridDiagram.coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries,
    collapsedBigradedPartiallyBlockedHomologyGrading_piece_add_eq,
    (G.isHomogeneous_partiallyBlockedHomologyUnivEquiv.pieceEquiv h).finrank_eq,
    bigradedFullyBlockedHomologyGrading_piece, AddMonoidAlgebra.coeff_mul_single_add,
    coeff_bigradedFullyBlockedHomologyPoincareSeries, mul_one]

end TauCeti.OddComponentGridDiagram

namespace TauCeti.GridDiagram.IsKnot

open OddComponentGridDiagram

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)

local notation "F" => ZMod 2

/-- **Comparison with the series of `G-hat` of a knot.** For a knot grid, the collapsed-bidegree
Poincaré series of the partially blocked homology of one column `i` is the
`(O-Maslov, Alexander)` Poincaré series of simply blocked grid homology `G-hat` blocking `i`. -/
theorem collapsedBigradedPartiallyBlockedHomologyPoincareSeries_singleton (i : Fin n) :
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
        (hG.bijOn_componentOfColumn_singleton i).surjOn =
      hG.bigradedSimplyBlockedHomologyPoincareSeries F i :=
  AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => by
    rw [coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries,
      hG.collapsedBigradedPartiallyBlockedHomologyGrading_piece_eq,
      ((hG.isHomogeneous_partiallyBlockedHomologySingletonEquiv i).pieceEquiv g).finrank_eq,
      bigradedHatHomologyGrading_piece, coeff_bigradedSimplyBlockedHomologyPoincareSeries])

/-- **Fully blocked grid homology is `G-hat ⊗ W ^ (n - 1)`, bigraded.** For a knot grid of size
`n` and any blocked column `i`, the `(O-Maslov, Alexander)` Poincaré series of fully blocked grid
homology `GH~` is that of simply blocked grid homology `G-hat` times `W ^ (n - 1)`, where `W` has
one generator in bidegree `(0, 0)` and one in bidegree `(-1, -1)`. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow (i : Fin n) :
    hG.toOddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries =
      hG.bigradedSimplyBlockedHomologyPoincareSeries F i * Bigraded.W ^ (n - 1) := by
  have h :=
    hG.toOddComponentGridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_univ
  rw [G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_univ_eq_mul_W_pow
    (hG.bijOn_componentOfColumn_singleton i),
    hG.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_singleton, G.isKnot_def.mp hG] at h
  -- For a knot the Alexander shift `(ℓ - 1) / 2` vanishes.
  rwa [Nat.cast_one, sub_self, Int.zero_ediv, Prod.mk_zero_zero, ← AddMonoidAlgebra.one_def,
    mul_one, eq_comm] at h

end TauCeti.GridDiagram.IsKnot
