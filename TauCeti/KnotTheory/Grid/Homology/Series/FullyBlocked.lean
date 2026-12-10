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

For a grid diagram `G` of size `n` presenting an `ℓ`-component link, fully blocked grid homology
`GH~` is simply blocked grid homology `G-hat` tensored with `n - ℓ` copies of the
two-dimensional bigraded space `W`, which has one generator in bidegree `(0, 0)` and one in
bidegree `(-1, -1)`. At the level of Poincaré series this reads

`P(GH~(G)) = P(G-hat(G)) * W ^ (n - ℓ)`

(`TauCeti.GridDiagram.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow`), with
both series in the (`O`-Maslov, collapsed Alexander) bidegrees over `𝔽₂`, for any number of
components.
It refines the dimension count `dim GH~ = 2 ^ (n - ℓ) dim G-hat`
(`TauCeti.GridDiagram.finrank_fullyBlockedHomology_eq_two_pow_sub_componentCount_mul`) to each
bidegree. In particular the two series have the same class modulo `W`-stabilization
(`TauCeti.Bigraded.stableMk_mul_W_pow`).

* **Partially blocked series.** The partially blocked homology
  `TauCeti.GridDiagram.partiallyBlockedHomology S` of a set `S` of columns meeting every link
  component is finite-dimensional, so its collapsed bigrading has a finite Poincaré series
  (`TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries`). When `S` has
  exactly one column on each component this is the series of `G-hat` of the link, and it does not
  depend on the choice of `S`
  (`TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_bijOn`).
* **Blocking more columns.** Blocking one more column `t` on the component of a blocked column
  splits the homology along a homotopy of bidegree `(-1, -1)`, so the bidegree-`g` piece after
  blocking `t` has the rank of the bidegree-`g` piece plus that of the bidegree-`(g + (1, 1))`
  piece before
  (`TauCeti.GridDiagram.rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_insert`). This
  is the coefficient formula `(P * W)(g) = P(g) + P(g + (1, 1))` of `TauCeti.Bigraded.W`, so
  blocking the columns of `T ⊇ S` multiplies the series by `W ^ (|T| - |S|)`
  (`TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_mul_W_pow`).
* **Fully blocked homology.** Blocking every column gives `GH~`
  (`TauCeti.GridDiagram.partiallyBlockedHomologyUnivEquiv`), which this file grades by transport
  along that identification
  (`TauCeti.GridDiagram.collapsedBigradedFullyBlockedHomologyGrading`). For an odd number of
  components this is the `(O-Maslov, Alexander)` bigrading of `GH~` with the Alexander degree
  shifted by `(ℓ - 1) / 2`
  (`TauCeti.OddComponentGridDiagram.collapsedBigradedFullyBlockedHomologyGrading_piece_add_eq`).
  For a knot the two bigradings agree, and the formula specializes to
  `P(GH~(G)) = P(G-hat(G)) * W ^ (n - 1)` in the `(O-Maslov, Alexander)` bidegrees
  (`TauCeti.GridDiagram.IsKnot.bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow`).

## Main definitions

* `TauCeti.GridDiagram.collapsedBigradedPartiallyBlockedHomologyPoincareSeries`: the Poincaré
  series of partially blocked homology, for columns meeting every link component.
* `TauCeti.GridDiagram.collapsedBigradedFullyBlockedHomologyGrading` and
  `TauCeti.GridDiagram.collapsedBigradedFullyBlockedHomologyPoincareSeries`: the collapsed
  bigrading of `GH~` and its Poincaré series.

## Main results

* `TauCeti.GridDiagram.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow`: the
  Poincaré series of `GH~` of a grid of size `n` presenting an `ℓ`-component link is that of
  `G-hat` times `W ^ (n - ℓ)`.
* `TauCeti.GridDiagram.IsKnot.bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow`: the case of
  a knot, in the `(O-Maslov, Alexander)` bidegrees.

## References

* P. Ozsváth, A. Stipsicz, Z. Szabó, *Grid Homology for Knots and Links*, AMS Mathematical Surveys
  and Monographs 208, 2015, Section 4.6 (Proposition 4.6.15: `GH~ ≅ G-hat ⊗ W ^ (n - 1)` as
  bigraded vector spaces for knots) and Section 8.2 (Proposition 8.2.8: `GH~ ≅ G-hat ⊗ W ^ (n - ℓ)`
  for an `ℓ`-component link).
* C. Manolescu, P. Ozsváth, Z. Szabó, D. Thurston, *On combinatorial link Floer homology*,
  Geom. Topol. 11 (2007), [arXiv:math/0610559](https://arxiv.org/abs/math/0610559), Section 2.
-/

public section

namespace TauCeti.GridDiagram

variable {n : ℕ} (G : GridDiagram n)

local notation "F" => ZMod 2

/-! ### The series of partially blocked homology -/

section PartiallyBlocked

variable {S : Finset (Fin n)} (hS : ∀ t, ∃ i ∈ S, G.componentPerm.SameCycle t i)
include hS

/-- If the columns `S` meet every link component, only finitely many collapsed bidegree pieces of
the partially blocked homology of `S` are nonzero. -/
private theorem finite_support_finrank_collapsedBigradedPartiallyBlockedHomologyGrading_piece :
    (Function.support fun g =>
      Module.finrank F ((G.collapsedBigradedPartiallyBlockedHomologyGrading S).piece g)).Finite :=
  have := G.finite_partiallyBlockedHomology hS
  (G.collapsedBigradedPartiallyBlockedHomologyGrading S).finite_piece_ne_bot.subset
    fun g hg hbot => by
      rw [Function.mem_support, hbot, finrank_bot] at hg
      exact hg rfl

/-- The (`O`-Maslov, collapsed Alexander) Poincaré series of the partially blocked grid homology
of a set `S` of columns meeting every link component: its coefficient in bidegree `g` is the
dimension of the bidegree-`g` piece. When `S` has exactly one column on each component, this is
the series of simply blocked grid homology `G-hat` of the link. -/
noncomputable def collapsedBigradedPartiallyBlockedHomologyPoincareSeries : Bigraded.Series :=
  AddMonoidAlgebra.ofCoeff <| Finsupp.ofSupportFinite
    (fun g => Module.finrank F ((G.collapsedBigradedPartiallyBlockedHomologyGrading S).piece g))
    (G.finite_support_finrank_collapsedBigradedPartiallyBlockedHomologyGrading_piece hS)

/-- The coefficient of the partially blocked series in bidegree `g` is the dimension of the
collapsed bidegree-`g` piece. -/
@[simp]
theorem coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries (g : ℤ × ℤ) :
    (G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS).coeff g =
      Module.finrank F ((G.collapsedBigradedPartiallyBlockedHomologyGrading S).piece g) := by
  rw [collapsedBigradedPartiallyBlockedHomologyPoincareSeries, AddMonoidAlgebra.coeff_ofCoeff,
    Finsupp.ofSupportFinite_coe]

/-- The total dimension of the partially blocked series is the dimension of the partially blocked
homology. -/
@[simp]
theorem totalDim_collapsedBigradedPartiallyBlockedHomologyPoincareSeries :
    Bigraded.totalDim (G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS) =
      Module.finrank F (G.partiallyBlockedHomology S) := by
  classical
  have := G.finite_partiallyBlockedHomology hS
  rw [Bigraded.totalDim_apply, ← finsum_finrank_eq_finrank_of_isInternal
    (G.collapsedBigradedPartiallyBlockedHomologyGrading S).isInternal
    (G.collapsedBigradedPartiallyBlockedHomologyGrading S).finite_piece_ne_bot,
    finsum_eq_sum_of_support_subset _ (s :=
      (G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS).coeff.support) fun g hg =>
        Finsupp.mem_support_iff.mpr (by
          rwa [coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries])]
  simp only [Finsupp.sum, coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries]

/-- Blocking the columns of `U` in addition to columns `S` meeting every link component multiplies
the partially blocked series by `W ^ |U|`, bidegree by bidegree. -/
private theorem rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_union
    {U : Finset (Fin n)} (hSU : Disjoint S U) (g : ℤ × ℤ) :
    Module.rank F ((G.collapsedBigradedPartiallyBlockedHomologyGrading (S ∪ U)).piece g) =
      (G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS * Bigraded.W ^ U.card).coeff
        g := by
  induction U using Finset.induction_on generalizing g with
  | empty =>
    have := G.finite_partiallyBlockedHomology hS
    rw [Finset.union_empty, Finset.card_empty, pow_zero, mul_one,
      coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries, Module.finrank_eq_rank]
  | insert t U htU ih =>
    obtain ⟨i, hi, hti⟩ := hS t
    have htS : t ∉ S := Finset.disjoint_right.mp hSU (Finset.mem_insert_self t U)
    have hSU' : Disjoint S U := hSU.mono_right (Finset.subset_insert t U)
    rw [Finset.union_insert, G.rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_insert
      hti (Finset.mem_union_left U hi) (by simp [htS, htU]), ih hSU' g, ih hSU' (g + (1, 1)),
      Finset.card_insert_of_notMem htU, pow_succ, ← mul_assoc, Bigraded.coeff_mul_W, Nat.cast_add]

/-- **Blocking more columns multiplies the series by a power of `W`.** If the columns `S` meet
every link component and `S ⊆ T`, the (`O`-Maslov, collapsed Alexander) Poincaré series of the
partially blocked homology of `T` is that of `S` times `W ^ (|T| - |S|)`. -/
theorem collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_mul_W_pow {T : Finset (Fin n)}
    (hST : S ⊆ T) :
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
        (fun t => (hS t).imp fun _ h => ⟨hST h.1, h.2⟩) =
      G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries hS *
        Bigraded.W ^ (T.card - S.card) := by
  refine AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  have h := G.rank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_union hS (U := T \ S)
    Finset.disjoint_sdiff g
  have := G.finite_partiallyBlockedHomology fun t => (hS t).imp fun _ h => ⟨hST h.1, h.2⟩
  rw [Finset.union_sdiff_of_subset hST, Finset.card_sdiff_of_subset hST,
    ← Module.finrank_eq_rank] at h
  rw [coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries]
  exact_mod_cast h

end PartiallyBlocked

/-- **The series of `G-hat` of a link does not depend on the blocked markings.** Any two sets
`S` and `S'` containing exactly one column of each link component have the same partially blocked
series. -/
theorem collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_of_bijOn
    {S S' : Finset (Fin n)} (hS : Set.BijOn G.componentOfColumn S Set.univ)
    (hS' : Set.BijOn G.componentOfColumn S' Set.univ) :
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
        (G.exists_mem_sameCycle_of_surjOn hS.surjOn) =
      G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
        (G.exists_mem_sameCycle_of_surjOn hS'.surjOn) :=
  AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => by
    simp only [coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries,
      G.finrank_collapsedBigradedPartiallyBlockedHomologyGrading_piece_eq_of_bijOn hS hS' g])

/-! ### The collapsed bigrading and series of fully blocked homology -/

/-- The (`O`-Maslov, collapsed Alexander) grading of the fully blocked grid homology `GH~` of a
grid diagram with any number of link components, transported from the partially blocked homology
of every column (`TauCeti.GridDiagram.partiallyBlockedHomologyUnivEquiv`). For an odd number of
components it is the `(O-Maslov, Alexander)` grading shifted in the Alexander degree
(`TauCeti.OddComponentGridDiagram.collapsedBigradedFullyBlockedHomologyGrading_piece_add_eq`). -/
noncomputable def collapsedBigradedFullyBlockedHomologyGrading :
    InternalGrading F G.fullyBlockedHomology (ℤ × ℤ) :=
  (G.collapsedBigradedPartiallyBlockedHomologyGrading Finset.univ).map
    G.partiallyBlockedHomologyUnivEquiv

/-- A class of `GH~` is homogeneous of collapsed bidegree `g` exactly when the corresponding class
of the partially blocked homology of every column is. -/
theorem mem_collapsedBigradedFullyBlockedHomologyGrading_piece_iff {g : ℤ × ℤ}
    {y : G.fullyBlockedHomology} :
    y ∈ G.collapsedBigradedFullyBlockedHomologyGrading.piece g ↔
      G.partiallyBlockedHomologyUnivEquiv.symm y ∈
        (G.collapsedBigradedPartiallyBlockedHomologyGrading Finset.univ).piece g :=
  InternalGrading.mem_map_piece_iff _ _ _ _

/-- The finite (`O`-Maslov, collapsed Alexander) Poincaré series of fully blocked grid homology
`GH~`: its coefficient in bidegree `g` is the dimension of the bidegree-`g` piece. -/
noncomputable def collapsedBigradedFullyBlockedHomologyPoincareSeries : Bigraded.Series :=
  G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries (S := Finset.univ)
    fun t => ⟨t, Finset.mem_univ t, Equiv.Perm.SameCycle.refl _ t⟩

/-- The coefficient of the series of `GH~` in bidegree `g` is the dimension of the collapsed
bidegree-`g` piece. -/
@[simp]
theorem coeff_collapsedBigradedFullyBlockedHomologyPoincareSeries (g : ℤ × ℤ) :
    G.collapsedBigradedFullyBlockedHomologyPoincareSeries.coeff g =
      Module.finrank F (G.collapsedBigradedFullyBlockedHomologyGrading.piece g) := by
  rw [collapsedBigradedFullyBlockedHomologyPoincareSeries,
    coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries,
    collapsedBigradedFullyBlockedHomologyGrading, InternalGrading.map_piece,
    LinearEquiv.finrank_map_eq]

/-- The total dimension of the series of `GH~` is the dimension of `GH~`. -/
@[simp]
theorem totalDim_collapsedBigradedFullyBlockedHomologyPoincareSeries :
    Bigraded.totalDim G.collapsedBigradedFullyBlockedHomologyPoincareSeries =
      Module.finrank F G.fullyBlockedHomology := by
  rw [collapsedBigradedFullyBlockedHomologyPoincareSeries,
    totalDim_collapsedBigradedPartiallyBlockedHomologyPoincareSeries,
    G.partiallyBlockedHomologyUnivEquiv.finrank_eq]

/-- **Fully blocked grid homology is `G-hat ⊗ W ^ (n - ℓ)`, bigraded.** For a grid diagram of size
`n` presenting an `ℓ`-component link and a set `S` containing exactly one column of each
component, the (`O`-Maslov, collapsed Alexander) Poincaré series of fully blocked grid homology
`GH~` is that of simply blocked grid homology `G-hat`, the partially blocked homology of `S`, times
`W ^ (n - ℓ)`, where `W` has one generator in bidegree `(0, 0)` and one in bidegree `(-1, -1)`. -/
theorem collapsedBigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow {S : Finset (Fin n)}
    (hS : Set.BijOn G.componentOfColumn S Set.univ) :
    G.collapsedBigradedFullyBlockedHomologyPoincareSeries =
      G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries
          (G.exists_mem_sameCycle_of_surjOn hS.surjOn) *
        Bigraded.W ^ (n - G.componentCount) := by
  rw [collapsedBigradedFullyBlockedHomologyPoincareSeries,
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_mul_W_pow
      (G.exists_mem_sameCycle_of_surjOn hS.surjOn) (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin, G.card_eq_componentCount_of_bijOn hS]

end TauCeti.GridDiagram

namespace TauCeti.OddComponentGridDiagram

variable {n : ℕ} (G : OddComponentGridDiagram n)

/-- For a diagram with an odd number `ℓ` of components, the collapsed homogeneous pieces of fully
blocked homology `GH~` are the (`O`-Maslov, Alexander) ones, with the Alexander degree shifted by
`(ℓ - 1) / 2`. -/
theorem collapsedBigradedFullyBlockedHomologyGrading_piece_add_eq (g : ℤ × ℤ) :
    G.val.collapsedBigradedFullyBlockedHomologyGrading.piece
        (g + (0, ((G.val.componentCount : ℤ) - 1) / 2)) =
      G.bigradedFullyBlockedHomologyGrading.piece g := by
  ext y
  rw [GridDiagram.mem_collapsedBigradedFullyBlockedHomologyGrading_piece_iff,
    collapsedBigradedPartiallyBlockedHomologyGrading_piece_add_eq,
    ← G.isHomogeneous_partiallyBlockedHomologyUnivEquiv.linearEquiv_mem_piece_iff,
    LinearEquiv.apply_symm_apply]

end TauCeti.OddComponentGridDiagram

namespace TauCeti.GridDiagram.IsKnot

open OddComponentGridDiagram

variable {n : ℕ} {G : GridDiagram n} (hG : G.IsKnot)

local notation "F" => ZMod 2

/-- For a knot the collapsed homogeneous pieces of fully blocked homology `GH~` are the
(`O`-Maslov, Alexander) ones. -/
theorem collapsedBigradedFullyBlockedHomologyGrading_piece_eq (g : ℤ × ℤ) :
    G.collapsedBigradedFullyBlockedHomologyGrading.piece g =
      hG.toOddComponentGridDiagram.bigradedFullyBlockedHomologyGrading.piece g := by
  ext y
  have he := hG.toOddComponentGridDiagram.isHomogeneous_partiallyBlockedHomologyUnivEquiv
  rw [mem_collapsedBigradedFullyBlockedHomologyGrading_piece_iff,
    hG.collapsedBigradedPartiallyBlockedHomologyGrading_piece_eq, ← he.linearEquiv_mem_piece_iff,
    LinearEquiv.apply_symm_apply]

/-- For a knot, the collapsed series of fully blocked homology is its `(O-Maslov, Alexander)`
series. -/
theorem collapsedBigradedFullyBlockedHomologyPoincareSeries_eq :
    G.collapsedBigradedFullyBlockedHomologyPoincareSeries =
      hG.toOddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries :=
  AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => by
    rw [coeff_collapsedBigradedFullyBlockedHomologyPoincareSeries,
      coeff_bigradedFullyBlockedHomologyPoincareSeries,
      hG.collapsedBigradedFullyBlockedHomologyGrading_piece_eq,
      bigradedFullyBlockedHomologyGrading_piece])

/-- For a knot, the collapsed series of the partially blocked homology of one column `i` is the
`(O-Maslov, Alexander)` series of simply blocked homology `G-hat`. -/
theorem collapsedBigradedPartiallyBlockedHomologyPoincareSeries_singleton_eq (i : Fin n) :
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries (S := {i})
        (fun t => ⟨i, Finset.mem_singleton_self i, hG.sameCycle_componentPerm t i⟩) =
      hG.bigradedSimplyBlockedHomologyPoincareSeries F i :=
  AddMonoidAlgebra.coeff_injective (Finsupp.ext fun g => by
    rw [coeff_collapsedBigradedPartiallyBlockedHomologyPoincareSeries,
      coeff_bigradedSimplyBlockedHomologyPoincareSeries,
      hG.collapsedBigradedPartiallyBlockedHomologyGrading_piece_eq,
      ((hG.isHomogeneous_partiallyBlockedHomologySingletonEquiv i).pieceEquiv g).finrank_eq,
      bigradedHatHomologyGrading_piece])

/-- **Fully blocked grid homology is `G-hat ⊗ W ^ (n - 1)`, bigraded.** For a knot grid of size
`n` and any blocked column `i`, the `(O-Maslov, Alexander)` Poincaré series of fully blocked grid
homology `GH~` is that of simply blocked grid homology `G-hat` times `W ^ (n - 1)`, where `W` has
one generator in bidegree `(0, 0)` and one in bidegree `(-1, -1)`. -/
theorem bigradedFullyBlockedHomologyPoincareSeries_eq_mul_W_pow (i : Fin n) :
    hG.toOddComponentGridDiagram.bigradedFullyBlockedHomologyPoincareSeries =
      hG.bigradedSimplyBlockedHomologyPoincareSeries F i * Bigraded.W ^ (n - 1) := by
  rw [← hG.collapsedBigradedFullyBlockedHomologyPoincareSeries_eq,
    ← hG.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_singleton_eq i,
    collapsedBigradedFullyBlockedHomologyPoincareSeries,
    G.collapsedBigradedPartiallyBlockedHomologyPoincareSeries_eq_mul_W_pow _
      (Finset.subset_univ {i}),
    Finset.card_univ, Fintype.card_fin, Finset.card_singleton]

end TauCeti.GridDiagram.IsKnot
