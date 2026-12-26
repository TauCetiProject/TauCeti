/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Frobenius.FixedPoints
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Geck.Realization
public import TauCeti.Algebra.Lie.E6.Minuscule.Realization
public import TauCeti.Algebra.Lie.E7.Minuscule.Realization
public import TauCeti.Algebra.Lie.Orthogonal.TypeB.SpinCarrier.Realization
public import TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Realization
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeB.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeD.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeE6.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.TypeE7.Frobenius
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Unimodular

/-!
# The Steinberg fixed points of the untwisted orthogonal and exceptional families

The untwisted families `Bₙ(q)`, `Dₙ(q)`, `E₆(q)`, `E₇(q)`, `E₈(q)`, `F₄(q)` and `G₂(q)` of the
classification list are formed on explicit matrix carriers over the algebraic closure `K` of the
prime field: the type-`B` and type-`D` spin carriers, the minuscule carriers of `E₆` and `E₇`, and
the Geck carrier for `E₈`, `F₄` and `G₂`. The points of each carrier are the points of a Chevalley
datum `D`, and the Steinberg map of the family is the `q`-power Frobenius of the carrier.

This file identifies the fixed points of that Steinberg map with the group `D(𝔽_q)` of points of
the datum over the field with `q` elements. The realization of `D(K)` as the carrier intertwines
the Frobenius of the datum with the Steinberg map, so `TauCeti.fixedSubgroupCongr` identifies
their fixed subgroups, and the fixed subgroup of the Frobenius of the datum is `D(𝔽_q)` by
`TauCeti.DynkinType.ChevalleyDatum.pointsMulEquivFixedSubgroupFrobenius`. As in
`TauCeti.TypeCLieIndex.symplecticEquivFixedPoints`, the field with `q` elements is Mathlib's
`GaloisField`, embedded in `K` by the chosen `TauCeti.ValidLieTypeIndex.galoisFieldEmbedding`.
The identification sends the root element `x_{α_i}(u)` of `D(𝔽_q)` at a simple root to the element
of the simple root subgroup of the family at the same node whose parameter is the image of `u`
in `K`.

Through `TauCeti.DerivedCentralQuotient.congr`, each of these isomorphisms identifies the candidate
group of the family with the derived subgroup of `D(𝔽_q)` modulo its centre. No generation, order
or simplicity statement for `D(𝔽_q)` is proved here, and the isogeny type of the datum is that of
its carrier: no datum below is asserted to be simply connected or adjoint.

`TauCeti.TypeBSpinCarrier.pointsMulEquivFixedSubgroupFrobenius` and
`TauCeti.TypeDSpinCarrier.pointsMulEquivFixedSubgroupFrobenius` describe the fixed points of the
two spin carriers as the carrier's own points over the Frobenius-fixed subring of the closure. The
isomorphisms here land instead in the points of the Chevalley datum over `GaloisField`, where the
root subgroups and the elementary subgroup of the datum are available.

## Main definitions

* `TauCeti.TypeBLieIndex.chevalleyDatumPointsEquivFixedPoints`,
  `TauCeti.TypeDLieIndex.chevalleyDatumPointsEquivFixedPoints`,
  `TauCeti.TypeE6LieIndex.chevalleyDatumPointsEquivFixedPoints`,
  `TauCeti.TypeE7LieIndex.chevalleyDatumPointsEquivFixedPoints` and
  `TauCeti.UnimodularExceptionalIndex.geckChevalleyDatumPointsEquivFixedPoints`: the isomorphism
  from `D(𝔽_q)` onto the Steinberg fixed points of the family, for `D` the Chevalley datum of the
  carrier.

## Main results

* `chevalleyDatumPointsEquiv_frobenius` in the four namespaces of the first four definitions and
  `TauCeti.UnimodularExceptionalIndex.geckChevalleyDatumPointsEquiv_frobenius`: the realization of
  the carrier intertwines the Frobenius of the datum with the Steinberg map of the family.

Each isomorphism comes with two statements, named after it:

* `coe_chevalleyDatumPointsEquivFixedPoints`, for instance
  `TauCeti.TypeE7LieIndex.coe_chevalleyDatumPointsEquivFixedPoints`: the isomorphism extends the
  coefficients of a point along the embedding of `𝔽_q` in `K` and then applies the realization of
  the carrier.
* `coe_chevalleyDatumPointsEquivFixedPoints_rootSubgroupPoints_simpleIndex`, for instance
  `TauCeti.TypeE7LieIndex.coe_chevalleyDatumPointsEquivFixedPoints_rootSubgroupPoints_simpleIndex`:
  the isomorphism matches the simple root elements.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 11.
* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17.

The organization follows `TauCeti.GroupTheory.SpecificGroups.CFSG.BasicProperties.TypeC`, the same
transport for the symplectic matrix group, and
`TauCeti.GroupTheory.SpecificGroups.CFSG.Canonical.Frobenius.FixedPoints`, the same identification
on the canonical carrier.
-/

public section

noncomputable section

open TauCeti.DynkinType

/-! ## The family `Bₙ(q)` -/

namespace TauCeti.TypeBLieIndex

variable (d : TypeBLieIndex)

/-- The realization of the type-`B` spin carrier by its Chevalley datum intertwines the `q`-power
Frobenius of the datum with the Steinberg map of `Bₙ(q)`. -/
-- Not `@[simp]`: the carrier's `chevalleyDatumPointsEquiv_frobenius` rewrites the left-hand
-- side first.
theorem chevalleyDatumPointsEquiv_frobenius
    (g : (TypeBSpinCarrier.chevalleyDatum d.carrierRank d.valid_B_carrierRank_add_one).points
      d.val.Closure) :
    TypeBSpinCarrier.chevalleyDatumPointsEquiv d.carrierRank d.valid_B_carrierRank_add_one
        d.val.Closure
        ((TypeBSpinCarrier.chevalleyDatum d.carrierRank d.valid_B_carrierRank_add_one).frobenius
          d.val.characteristic d.val.fieldExponent d.val.Closure g) =
      d.steinberg
        (TypeBSpinCarrier.chevalleyDatumPointsEquiv d.carrierRank d.valid_B_carrierRank_add_one
          d.val.Closure g) := by
  rw [steinberg_def, frobenius_def, TypeBSpinCarrier.chevalleyDatumPointsEquiv_frobenius]

/-- **The Steinberg fixed points of `Bₙ(q)` are the points over `𝔽_q` of the Chevalley datum of
the type-`B` spin carrier.** Here `n = carrierRank + 1` is the rank of the index, and the field
with `q` elements is embedded in the closure by `TauCeti.ValidLieTypeIndex.galoisFieldEmbedding`. -/
def chevalleyDatumPointsEquivFixedPoints :
    (TypeBSpinCarrier.chevalleyDatum d.carrierRank d.valid_B_carrierRank_add_one).points
        (GaloisField d.val.characteristic d.val.fieldExponent) ≃*
      d.FixedPoints :=
  ((TypeBSpinCarrier.chevalleyDatum d.carrierRank
        d.valid_B_carrierRank_add_one).pointsMulEquivFixedSubgroupFrobenius
      d.val.galoisFieldEmbedding.injective
      d.val.range_galoisFieldEmbedding_eq_frobeniusFixedSubring).trans
    (fixedSubgroupCongr
      (TypeBSpinCarrier.chevalleyDatumPointsEquiv d.carrierRank d.valid_B_carrierRank_add_one
        d.val.Closure)
      (MonoidHom.ext d.chevalleyDatumPointsEquiv_frobenius))

/-- The isomorphism onto the Steinberg fixed points of `Bₙ(q)` extends the coefficients of a point
over `𝔽_q` to the closure and applies the realization of the spin carrier. -/
@[simp]
theorem coe_chevalleyDatumPointsEquivFixedPoints
    (g : (TypeBSpinCarrier.chevalleyDatum d.carrierRank d.valid_B_carrierRank_add_one).points
      (GaloisField d.val.characteristic d.val.fieldExponent)) :
    (d.chevalleyDatumPointsEquivFixedPoints g : d.AmbientGroup) =
      TypeBSpinCarrier.chevalleyDatumPointsEquiv d.carrierRank d.valid_B_carrierRank_add_one
        d.val.Closure
        (((TypeBSpinCarrier.chevalleyDatum d.carrierRank
            d.valid_B_carrierRank_add_one).pointsPresentation
            (GaloisField d.val.characteristic d.val.fieldExponent)).map
          ((TypeBSpinCarrier.chevalleyDatum d.carrierRank
            d.valid_B_carrierRank_add_one).pointsPresentation d.val.Closure)
          d.val.galoisFieldEmbedding g) := by
  rw [chevalleyDatumPointsEquivFixedPoints, MulEquiv.trans_apply, coe_fixedSubgroupCongr_apply,
    ChevalleyDatum.coe_pointsMulEquivFixedSubgroupFrobenius_apply]

/-- **The isomorphism onto the Steinberg fixed points of `Bₙ(q)` matches the simple root
elements**: it sends `x_{α_i}(u)`, for `u` in `𝔽_q`, to the element of the simple root subgroup of
the family at the node `i` whose parameter is the image of `u` in the closure. -/
-- Not `@[simp]`: `coe_chevalleyDatumPointsEquivFixedPoints` rewrites the left-hand side first.
theorem coe_chevalleyDatumPointsEquivFixedPoints_rootSubgroupPoints_simpleIndex
    (i : Fin d.val.rank)
    (u : Multiplicative (GaloisField d.val.characteristic d.val.fieldExponent)) :
    (d.chevalleyDatumPointsEquivFixedPoints
        ((TypeBSpinCarrier.chevalleyDatum d.carrierRank
            d.valid_B_carrierRank_add_one).rootSubgroupPoints
          ((DynkinType.B (d.carrierRank + 1)).simpleIndex d.valid_B_carrierRank_add_one
            (d.carrierNode i)) _ u) :
      d.AmbientGroup) =
      d.simpleRootSubgroup i
        (Multiplicative.ofAdd (d.val.galoisFieldEmbedding (Multiplicative.toAdd u))) := by
  rw [coe_chevalleyDatumPointsEquivFixedPoints, ChevalleyDatum.map_rootSubgroupPoints,
    simpleRootSubgroup_def]
  -- The node is typed by the carrier's `Fin (carrierRank + 1)`, which is the datum's
  -- `Fin (B (carrierRank + 1)).rank` only after unfolding `DynkinType.rank`.
  exact TypeBSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex _ _ _ _ _

end TauCeti.TypeBLieIndex

/-! ## The family `Dₙ(q)` -/

namespace TauCeti.TypeDLieIndex

variable (d : TypeDLieIndex)

/-- The realization of the type-`D` spin carrier by its Chevalley datum intertwines the `q`-power
Frobenius of the datum with the Steinberg map of `Dₙ(q)`. -/
-- Not `@[simp]`: the carrier's `chevalleyDatumPointsEquiv_frobenius` rewrites the left-hand
-- side first.
theorem chevalleyDatumPointsEquiv_frobenius
    (g : (TypeDSpinCarrier.chevalleyDatum d.val.rank
      d.toTypeDDiagramLieIndex.four_le_rank).points d.val.Closure) :
    TypeDSpinCarrier.chevalleyDatumPointsEquiv d.val.rank d.toTypeDDiagramLieIndex.four_le_rank
        d.val.Closure
        ((TypeDSpinCarrier.chevalleyDatum d.val.rank
            d.toTypeDDiagramLieIndex.four_le_rank).frobenius
          d.val.characteristic d.val.fieldExponent d.val.Closure g) =
      d.steinberg
        (TypeDSpinCarrier.chevalleyDatumPointsEquiv d.val.rank
          d.toTypeDDiagramLieIndex.four_le_rank d.val.Closure g) := by
  rw [steinberg_def, TypeDDiagramLieIndex.frobenius_def,
    TypeDSpinCarrier.chevalleyDatumPointsEquiv_frobenius]

/-- **The Steinberg fixed points of `Dₙ(q)` are the points over `𝔽_q` of the Chevalley datum of
the type-`D` spin carrier.** The field with `q` elements is embedded in the closure by
`TauCeti.ValidLieTypeIndex.galoisFieldEmbedding`. -/
def chevalleyDatumPointsEquivFixedPoints :
    (TypeDSpinCarrier.chevalleyDatum d.val.rank d.toTypeDDiagramLieIndex.four_le_rank).points
        (GaloisField d.val.characteristic d.val.fieldExponent) ≃*
      ↥(fixedSubgroup d.steinberg) :=
  ((TypeDSpinCarrier.chevalleyDatum d.val.rank
        d.toTypeDDiagramLieIndex.four_le_rank).pointsMulEquivFixedSubgroupFrobenius
      d.val.galoisFieldEmbedding.injective
      d.val.range_galoisFieldEmbedding_eq_frobeniusFixedSubring).trans
    (fixedSubgroupCongr
      (TypeDSpinCarrier.chevalleyDatumPointsEquiv d.val.rank
        d.toTypeDDiagramLieIndex.four_le_rank d.val.Closure)
      (MonoidHom.ext d.chevalleyDatumPointsEquiv_frobenius))

/-- The isomorphism onto the Steinberg fixed points of `Dₙ(q)` extends the coefficients of a point
over `𝔽_q` to the closure and applies the realization of the spin carrier. -/
@[simp]
theorem coe_chevalleyDatumPointsEquivFixedPoints
    (g : (TypeDSpinCarrier.chevalleyDatum d.val.rank
        d.toTypeDDiagramLieIndex.four_le_rank).points
      (GaloisField d.val.characteristic d.val.fieldExponent)) :
    (d.chevalleyDatumPointsEquivFixedPoints g : d.toTypeDDiagramLieIndex.AmbientGroup) =
      TypeDSpinCarrier.chevalleyDatumPointsEquiv d.val.rank
        d.toTypeDDiagramLieIndex.four_le_rank d.val.Closure
        (((TypeDSpinCarrier.chevalleyDatum d.val.rank
            d.toTypeDDiagramLieIndex.four_le_rank).pointsPresentation
            (GaloisField d.val.characteristic d.val.fieldExponent)).map
          ((TypeDSpinCarrier.chevalleyDatum d.val.rank
            d.toTypeDDiagramLieIndex.four_le_rank).pointsPresentation d.val.Closure)
          d.val.galoisFieldEmbedding g) := by
  rw [chevalleyDatumPointsEquivFixedPoints, MulEquiv.trans_apply, coe_fixedSubgroupCongr_apply,
    ChevalleyDatum.coe_pointsMulEquivFixedSubgroupFrobenius_apply]

/-- **The isomorphism onto the Steinberg fixed points of `Dₙ(q)` matches the simple root
elements**: it sends `x_{α_i}(u)`, for `u` in `𝔽_q`, to the element of the simple root subgroup of
the family at the node `i` whose parameter is the image of `u` in the closure. -/
-- Not `@[simp]`: `coe_chevalleyDatumPointsEquivFixedPoints` rewrites the left-hand side first.
theorem coe_chevalleyDatumPointsEquivFixedPoints_rootSubgroupPoints_simpleIndex
    (i : Fin d.val.rank)
    (u : Multiplicative (GaloisField d.val.characteristic d.val.fieldExponent)) :
    (d.chevalleyDatumPointsEquivFixedPoints
        ((TypeDSpinCarrier.chevalleyDatum d.val.rank
            d.toTypeDDiagramLieIndex.four_le_rank).rootSubgroupPoints
          ((DynkinType.D d.val.rank).simpleIndex
            (DynkinType.valid_D.mpr d.toTypeDDiagramLieIndex.four_le_rank) i) _ u) :
      d.toTypeDDiagramLieIndex.AmbientGroup) =
      d.toTypeDDiagramLieIndex.simpleRootSubgroup i
        (Multiplicative.ofAdd (d.val.galoisFieldEmbedding (Multiplicative.toAdd u))) := by
  rw [coe_chevalleyDatumPointsEquivFixedPoints, ChevalleyDatum.map_rootSubgroupPoints,
    TypeDDiagramLieIndex.simpleRootSubgroup_def]
  -- The node is typed by `Fin n`, which is the datum's `Fin (D n).rank` only after unfolding
  -- `DynkinType.rank`.
  exact TypeDSpinCarrier.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex _ _ _ _ _

end TauCeti.TypeDLieIndex

/-! ## The family `E₆(q)` -/

namespace TauCeti.TypeE6LieIndex

variable (d : TypeE6LieIndex)

/-- The realization of the minuscule `E₆` carrier by its Chevalley datum intertwines the
`q`-power Frobenius of the datum with the Steinberg map of `E₆(q)`. -/
-- Not `@[simp]`: the carrier's `chevalleyDatumPointsEquiv_frobenius` rewrites the left-hand
-- side first.
theorem chevalleyDatumPointsEquiv_frobenius (g : E6Minuscule.chevalleyDatum.points d.val.Closure) :
    E6Minuscule.chevalleyDatumPointsEquiv d.val.Closure
        (E6Minuscule.chevalleyDatum.frobenius d.val.characteristic d.val.fieldExponent
          d.val.Closure g) =
      d.steinberg (E6Minuscule.chevalleyDatumPointsEquiv d.val.Closure g) := by
  rw [steinberg_def, E6Minuscule.chevalleyDatumPointsEquiv_frobenius]

/-- **The Steinberg fixed points of `E₆(q)` are the points over `𝔽_q` of the Chevalley datum of
the minuscule `E₆` carrier.** The field with `q` elements is embedded in the closure by
`TauCeti.ValidLieTypeIndex.galoisFieldEmbedding`. -/
def chevalleyDatumPointsEquivFixedPoints :
    E6Minuscule.chevalleyDatum.points (GaloisField d.val.characteristic d.val.fieldExponent) ≃*
      ↥(fixedSubgroup d.steinberg) :=
  (E6Minuscule.chevalleyDatum.pointsMulEquivFixedSubgroupFrobenius
      d.val.galoisFieldEmbedding.injective
      d.val.range_galoisFieldEmbedding_eq_frobeniusFixedSubring).trans
    (fixedSubgroupCongr (E6Minuscule.chevalleyDatumPointsEquiv d.val.Closure)
      (MonoidHom.ext d.chevalleyDatumPointsEquiv_frobenius))

/-- The isomorphism onto the Steinberg fixed points of `E₆(q)` extends the coefficients of a point
over `𝔽_q` to the closure and applies the realization of the minuscule carrier. -/
-- `simp↓` matches before `chevalleyDatum_dim` rewrites the implicit matrix size.
@[simp↓]
theorem coe_chevalleyDatumPointsEquivFixedPoints
    (g : E6Minuscule.chevalleyDatum.points
      (GaloisField d.val.characteristic d.val.fieldExponent)) :
    (d.chevalleyDatumPointsEquivFixedPoints g : d.AmbientGroup) =
      E6Minuscule.chevalleyDatumPointsEquiv d.val.Closure
        ((E6Minuscule.chevalleyDatum.pointsPresentation
            (GaloisField d.val.characteristic d.val.fieldExponent)).map
          (E6Minuscule.chevalleyDatum.pointsPresentation d.val.Closure)
          d.val.galoisFieldEmbedding g) := by
  rw [chevalleyDatumPointsEquivFixedPoints, MulEquiv.trans_apply, coe_fixedSubgroupCongr_apply,
    ChevalleyDatum.coe_pointsMulEquivFixedSubgroupFrobenius_apply]

/-- **The isomorphism onto the Steinberg fixed points of `E₆(q)` matches the simple root
elements**: it sends `x_{α_i}(u)`, for `u` in `𝔽_q`, to the element of the simple root subgroup of
the family at the node `i` whose parameter is the image of `u` in the closure. -/
-- Not `@[simp]`: `coe_chevalleyDatumPointsEquivFixedPoints` rewrites the left-hand side first.
theorem coe_chevalleyDatumPointsEquivFixedPoints_rootSubgroupPoints_simpleIndex
    (i : Fin d.val.rank)
    (u : Multiplicative (GaloisField d.val.characteristic d.val.fieldExponent)) :
    (d.chevalleyDatumPointsEquivFixedPoints
        (E6Minuscule.chevalleyDatum.rootSubgroupPoints
          (DynkinType.E6.simpleIndex DynkinType.valid_E6 (finCongr d.rank_eq_six i)) _ u) :
      d.AmbientGroup) =
      d.simpleRootSubgroup i
        (Multiplicative.ofAdd (d.val.galoisFieldEmbedding (Multiplicative.toAdd u))) := by
  rw [coe_chevalleyDatumPointsEquivFixedPoints, ChevalleyDatum.map_rootSubgroupPoints,
    simpleRootSubgroup_def]
  -- The node is typed by `Fin 6`, which is the datum's `Fin E6.rank` only after unfolding
  -- `DynkinType.rank`.
  exact E6Minuscule.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex _ _ _

end TauCeti.TypeE6LieIndex

/-! ## The family `E₇(q)` -/

namespace TauCeti.TypeE7LieIndex

variable (d : TypeE7LieIndex)

/-- The realization of the minuscule `E₇` carrier by its Chevalley datum intertwines the
`q`-power Frobenius of the datum with the Steinberg map of `E₇(q)`. -/
-- Not `@[simp]`: the carrier's `chevalleyDatumPointsEquiv_frobenius` rewrites the left-hand
-- side first.
theorem chevalleyDatumPointsEquiv_frobenius (g : E7Minuscule.chevalleyDatum.points d.val.Closure) :
    E7Minuscule.chevalleyDatumPointsEquiv d.val.Closure
        (E7Minuscule.chevalleyDatum.frobenius d.val.characteristic d.val.fieldExponent
          d.val.Closure g) =
      d.steinberg (E7Minuscule.chevalleyDatumPointsEquiv d.val.Closure g) := by
  rw [steinberg_def, E7Minuscule.chevalleyDatumPointsEquiv_frobenius]

/-- **The Steinberg fixed points of `E₇(q)` are the points over `𝔽_q` of the Chevalley datum of
the minuscule `E₇` carrier.** The field with `q` elements is embedded in the closure by
`TauCeti.ValidLieTypeIndex.galoisFieldEmbedding`. -/
def chevalleyDatumPointsEquivFixedPoints :
    E7Minuscule.chevalleyDatum.points (GaloisField d.val.characteristic d.val.fieldExponent) ≃*
      ↥(fixedSubgroup d.steinberg) :=
  (E7Minuscule.chevalleyDatum.pointsMulEquivFixedSubgroupFrobenius
      d.val.galoisFieldEmbedding.injective
      d.val.range_galoisFieldEmbedding_eq_frobeniusFixedSubring).trans
    (fixedSubgroupCongr (E7Minuscule.chevalleyDatumPointsEquiv d.val.Closure)
      (MonoidHom.ext d.chevalleyDatumPointsEquiv_frobenius))

/-- The isomorphism onto the Steinberg fixed points of `E₇(q)` extends the coefficients of a point
over `𝔽_q` to the closure and applies the realization of the minuscule carrier. -/
-- `simp↓` matches before `chevalleyDatum_dim` rewrites the implicit matrix size.
@[simp↓]
theorem coe_chevalleyDatumPointsEquivFixedPoints
    (g : E7Minuscule.chevalleyDatum.points
      (GaloisField d.val.characteristic d.val.fieldExponent)) :
    (d.chevalleyDatumPointsEquivFixedPoints g : d.AmbientGroup) =
      E7Minuscule.chevalleyDatumPointsEquiv d.val.Closure
        ((E7Minuscule.chevalleyDatum.pointsPresentation
            (GaloisField d.val.characteristic d.val.fieldExponent)).map
          (E7Minuscule.chevalleyDatum.pointsPresentation d.val.Closure)
          d.val.galoisFieldEmbedding g) := by
  rw [chevalleyDatumPointsEquivFixedPoints, MulEquiv.trans_apply, coe_fixedSubgroupCongr_apply,
    ChevalleyDatum.coe_pointsMulEquivFixedSubgroupFrobenius_apply]

/-- **The isomorphism onto the Steinberg fixed points of `E₇(q)` matches the simple root
elements**: it sends `x_{α_i}(u)`, for `u` in `𝔽_q`, to the element of the simple root subgroup of
the family at the node `i` whose parameter is the image of `u` in the closure. -/
-- Not `@[simp]`: `coe_chevalleyDatumPointsEquivFixedPoints` rewrites the left-hand side first.
theorem coe_chevalleyDatumPointsEquivFixedPoints_rootSubgroupPoints_simpleIndex
    (i : Fin d.val.rank)
    (u : Multiplicative (GaloisField d.val.characteristic d.val.fieldExponent)) :
    (d.chevalleyDatumPointsEquivFixedPoints
        (E7Minuscule.chevalleyDatum.rootSubgroupPoints
          (DynkinType.E7.simpleIndex DynkinType.valid_E7 (finCongr d.rank_eq_seven i)) _ u) :
      d.AmbientGroup) =
      d.simpleRootSubgroup i
        (Multiplicative.ofAdd (d.val.galoisFieldEmbedding (Multiplicative.toAdd u))) := by
  rw [coe_chevalleyDatumPointsEquivFixedPoints, ChevalleyDatum.map_rootSubgroupPoints,
    simpleRootSubgroup_def]
  -- The node is typed by `Fin 7`, which is the datum's `Fin E7.rank` only after unfolding
  -- `DynkinType.rank`.
  exact E7Minuscule.chevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex _ _ _

end TauCeti.TypeE7LieIndex

/-! ## The families `E₈(q)`, `F₄(q)` and `G₂(q)` -/

namespace TauCeti.UnimodularExceptionalIndex

variable (d : UnimodularExceptionalIndex)

/-- The realization of the Geck carrier by the Geck Chevalley datum intertwines the `q`-power
Frobenius of the datum with the Steinberg map of `E₈(q)`, `F₄(q)` and `G₂(q)`. -/
-- Not `@[simp]`: `TauCeti.DynkinType.geckChevalleyDatumPointsEquiv_frobenius` rewrites the
-- left-hand side first.
theorem geckChevalleyDatumPointsEquiv_frobenius
    (g : (d.val.val.dynkinType.geckChevalleyDatum d.val.val.dynkinType_valid).points
      d.val.val.Closure) :
    d.val.val.dynkinType.geckChevalleyDatumPointsEquiv d.val.val.dynkinType_valid
        d.val.val.Closure
        ((d.val.val.dynkinType.geckChevalleyDatum d.val.val.dynkinType_valid).frobenius
          d.val.val.characteristic d.val.val.fieldExponent d.val.val.Closure g) =
      d.steinberg
        (d.val.val.dynkinType.geckChevalleyDatumPointsEquiv d.val.val.dynkinType_valid
          d.val.val.Closure g) := by
  rw [steinberg_eq_geckFrobenius, ValidLieTypeIndex.geckFrobenius_def,
    DynkinType.geckChevalleyDatumPointsEquiv_frobenius]

/-- **The Steinberg fixed points of `E₈(q)`, `F₄(q)` and `G₂(q)` are the points over `𝔽_q` of the
Geck Chevalley datum of the diagram.** The field with `q` elements is embedded in the closure by
`TauCeti.ValidLieTypeIndex.galoisFieldEmbedding`. -/
def geckChevalleyDatumPointsEquivFixedPoints :
    (d.val.val.dynkinType.geckChevalleyDatum d.val.val.dynkinType_valid).points
        (GaloisField d.val.val.characteristic d.val.val.fieldExponent) ≃*
      ↥(fixedSubgroup d.steinberg) :=
  ((d.val.val.dynkinType.geckChevalleyDatum
        d.val.val.dynkinType_valid).pointsMulEquivFixedSubgroupFrobenius
      d.val.val.galoisFieldEmbedding.injective
      d.val.val.range_galoisFieldEmbedding_eq_frobeniusFixedSubring).trans
    (fixedSubgroupCongr
      (d.val.val.dynkinType.geckChevalleyDatumPointsEquiv d.val.val.dynkinType_valid
        d.val.val.Closure)
      (MonoidHom.ext d.geckChevalleyDatumPointsEquiv_frobenius))

/-- The isomorphism onto the Steinberg fixed points of `E₈(q)`, `F₄(q)` and `G₂(q)` extends the
coefficients of a point over `𝔽_q` to the closure and applies the realization of the Geck
carrier. -/
@[simp]
theorem coe_geckChevalleyDatumPointsEquivFixedPoints
    (g : (d.val.val.dynkinType.geckChevalleyDatum d.val.val.dynkinType_valid).points
      (GaloisField d.val.val.characteristic d.val.val.fieldExponent)) :
    (d.geckChevalleyDatumPointsEquivFixedPoints g : d.AmbientGroup) =
      d.val.val.dynkinType.geckChevalleyDatumPointsEquiv d.val.val.dynkinType_valid
        d.val.val.Closure
        (((d.val.val.dynkinType.geckChevalleyDatum d.val.val.dynkinType_valid).pointsPresentation
            (GaloisField d.val.val.characteristic d.val.val.fieldExponent)).map
          ((d.val.val.dynkinType.geckChevalleyDatum
            d.val.val.dynkinType_valid).pointsPresentation d.val.val.Closure)
          d.val.val.galoisFieldEmbedding g) := by
  rw [geckChevalleyDatumPointsEquivFixedPoints, MulEquiv.trans_apply,
    coe_fixedSubgroupCongr_apply, ChevalleyDatum.coe_pointsMulEquivFixedSubgroupFrobenius_apply]

/-- **The isomorphism onto the Steinberg fixed points of `E₈(q)`, `F₄(q)` and `G₂(q)` matches the
simple root elements**: it sends `x_{α_i}(u)`, for `u` in `𝔽_q`, to the element of the simple root
subgroup of the family at the node `i` whose parameter is the image of `u` in the closure. -/
-- Not `@[simp]`: `coe_geckChevalleyDatumPointsEquivFixedPoints` rewrites the left-hand side first.
theorem coe_geckChevalleyDatumPointsEquivFixedPoints_rootSubgroupPoints_simpleIndex
    (i : Fin d.val.val.dynkinType.rank)
    (u : Multiplicative (GaloisField d.val.val.characteristic d.val.val.fieldExponent)) :
    (d.geckChevalleyDatumPointsEquivFixedPoints
        ((d.val.val.dynkinType.geckChevalleyDatum d.val.val.dynkinType_valid).rootSubgroupPoints
          (d.val.val.dynkinType.simpleIndex d.val.val.dynkinType_valid i) _ u) :
      d.AmbientGroup) =
      d.simpleRootSubgroup i
        (Multiplicative.ofAdd (d.val.val.galoisFieldEmbedding (Multiplicative.toAdd u))) := by
  rw [coe_geckChevalleyDatumPointsEquivFixedPoints, ChevalleyDatum.map_rootSubgroupPoints,
    DynkinType.geckChevalleyDatumPointsEquiv_rootSubgroupPoints_simpleIndex]
  exact Subtype.ext ((coe_geckRootSubgroupPoints _ _ _ _ _).trans
    (d.val.val.coe_geckRootSubgroup _ _).symm)

end TauCeti.UnimodularExceptionalIndex

end
