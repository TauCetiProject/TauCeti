/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Heisenberg
public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.Floor.Weyl.Basic
public import TauCeti.MeasureTheory.Measure.Haar.DistribChar.Units
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The measures of the floors below the top floor

Let `A` be a place (`TauCeti.HermitianPlace`) and `G` the unitary group of the split form
`splitGram ϱ T` on `A^{BesselIndex ϱ κ}`, for a hermitian `T`. For `a < ϱ` and a unit `c` let
`w_a(c)` be the Weyl element of floor `a` (`TauCeti.floorWeylElement`), with `e_a ↦ c e*_a` and
`e*_a ↦ (star c)⁻¹ e_a`. The measure `θ_a` of floor `a` (`TauCeti.HermitianPlace.lowerFloorMeasure`)
is the image of the product of `|c|^d dc`, `d = #κ + 1 + 2 (ϱ - (a + 1))`, and the Heisenberg
measure `η_a` (`TauCeti.HermitianPlace.floorHeisenbergMeasure`) under `(c, n) ↦ w_a(c)⁻¹ n`. Here
`|c|` is the modulus `MeasureTheory.distribHaarChar A c`, and the exponent `d` is the number of
basis vectors of floor at least `a + 1` (`TauCeti.card_subtype_le_splitFloor` with middle block
`κ ⊕ Unit`).

Both `|c|` and `w_a(c)` are defined for units `c` only, and almost every element of a place is a
unit. So `|c|^d dc` is taken as a measure on `Aˣ` (`MeasureTheory.Measure.unitsModulusMeasure`),
and no value has to be chosen at the non-units.

The middle block is indexed by `κ ⊕ Unit`, as for the Weyl elements `TauCeti.floorWeylElement` and
the fixers `TauCeti.floorFixingSubgroup`.

## Main definitions

* `TauCeti.HermitianPlace.lowerFloorMeasure`: the measure `θ_a` of a floor `a < ϱ`.

## Main results

* `TauCeti.measurableSet_floorFixingSubgroup`: the fixer `G_l` of the basis vectors of floor below
  `l` is measurable.
* `TauCeti.HermitianPlace.sFinite_lowerFloorMeasure`: `θ_a` is s-finite.
* `TauCeti.HermitianPlace.lowerFloorMeasure_eq_mconv`: `θ_a` is the convolution of the image of
  `|c|^d dc` under `c ↦ w_a(c)⁻¹` and `η_a`.
* `TauCeti.HermitianPlace.ae_lowerFloorMeasure_mem_floorFixingSubgroup`: `θ_a` is carried by the
  fixer `TauCeti.floorFixingSubgroup ϱ T a` of the basis vectors of floor below `a`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`grh/src/Lib/DiscreteSeries/Bruhat/FloorMeasures.lean`, declaration `New.Floors.Place.weylLaw`, and
`grh/src/New/Spanning/Frames/Levels.lean`, the case `l < ϱ` of
`New.Floors.PlaceData.floorMeasure` and of `New.Floors.PlaceData.ae_floorMeasure_mem`. There the
Weyl element is extended by `1` to the non-units and `|c|^d dc` is a measure on `A`; here it is a
measure on `Aˣ`.
-/

public section

open MeasureTheory Matrix
open scoped MeasureTheory

namespace TauCeti

/-- The fixer `G_l` of the basis vectors of floor below `l` is a measurable set. -/
theorem measurableSet_floorFixingSubgroup {A : Type*} [CommRing A] [StarRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [MeasurableSpace A] [PolishSpace A] [BorelSpace A]
    {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] (T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A) (l : ℕ) :
    MeasurableSet (floorFixingSubgroup ϱ T l : Set (unitaryGroupOf (splitGram ϱ T))) :=
  (isClosed_floorFixingSubgroup T l).measurableSet

namespace HermitianPlace

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] (P : HermitianPlace A) {ϱ : ℕ} {κ : Type*} [Fintype κ]
  [DecidableEq κ] {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A}

/-- The measure `θ_a` of a floor `a < ϱ`: the image of the product of the measure `|c|^d dc` on
the units, `d = #κ + 1 + 2 (ϱ - (a + 1))`, and the Heisenberg measure `η_a` under
`(c, n) ↦ w_a(c)⁻¹ n`, with the Weyl element `w_a(c)` of floor `a`. The exponent `d` is the number
of basis vectors of floor at least `a + 1`: it is `#μ + 2 (ϱ - (a + 1))` for the middle block
`μ = κ ⊕ Unit` (`TauCeti.card_subtype_le_splitFloor`). -/
noncomputable def lowerFloorMeasure (hT : T.IsHermitian) (a : Fin ϱ) :
    Measure (unitaryGroupOf (splitGram ϱ T)) :=
  (((volume : Measure A).unitsModulusMeasure (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))).prod
    (P.floorHeisenbergMeasure hT a)).map fun p ↦ (floorWeylElement T a p.1)⁻¹ * p.2

/-- `θ_a` is the image of `|c|^d dc × η_a` under `(c, n) ↦ w_a(c)⁻¹ n`. -/
theorem lowerFloorMeasure_def (hT : T.IsHermitian) (a : Fin ϱ) : P.lowerFloorMeasure hT a =
    (((volume : Measure A).unitsModulusMeasure (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))).prod
      (P.floorHeisenbergMeasure hT a)).map fun p ↦ (floorWeylElement T a p.1)⁻¹ * p.2 := (rfl)

/-- The measure `θ_a` of a floor `a < ϱ` is s-finite. -/
instance sFinite_lowerFloorMeasure [SigmaFinite (volume : Measure A)] (hT : T.IsHermitian)
    (a : Fin ϱ) : SFinite (P.lowerFloorMeasure hT a) := by
  unfold lowerFloorMeasure
  infer_instance

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A] (hT : T.IsHermitian) (a : Fin ϱ)

/-- `θ_a` is the convolution of the image of `|c|^d dc` under `c ↦ w_a(c)⁻¹` and the Heisenberg
measure `η_a`. -/
theorem lowerFloorMeasure_eq_mconv : P.lowerFloorMeasure hT a =
    ((volume : Measure A).unitsModulusMeasure (Fintype.card κ + 1 + 2 * (ϱ - (a + 1)))).map
      (fun c ↦ (floorWeylElement T a c)⁻¹) ∗ₘ P.floorHeisenbergMeasure hT a := by
  have := P.isAddHaarMeasure_volume
  have hw : Measurable fun c : Aˣ ↦ (floorWeylElement T a c)⁻¹ :=
    (continuous_floorWeylElement T a).inv.measurable
  have h := Measure.map_prod_map
    ((volume : Measure A).unitsModulusMeasure (Fintype.card κ + 1 + 2 * (ϱ - (a + 1))))
    (P.floorHeisenbergMeasure hT a) hw measurable_id
  rw [Measure.map_id] at h
  rw [Measure.mconv, h, Measure.map_map measurable_mul (hw.prodMap measurable_id)]
  rfl

/-- The measure `θ_a` is carried by the fixer of the basis vectors of floor below `a`. -/
theorem ae_lowerFloorMeasure_mem_floorFixingSubgroup :
    ∀ᵐ g ∂P.lowerFloorMeasure hT a, g ∈ floorFixingSubgroup ϱ T a := by
  have hs := measurableSet_floorFixingSubgroup (ϱ := ϱ) T a
  have hm : Measurable fun p : Aˣ × unitaryGroupOf (splitGram ϱ T) ↦
      (floorWeylElement T a p.1)⁻¹ * p.2 :=
    ((continuous_floorWeylElement T a).inv.measurable.comp measurable_fst).mul measurable_snd
  refine (ae_map_iff hm.aemeasurable hs).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae
    (P.ae_floorHeisenbergMeasure_mem_floorUnipotent hT a)] with p hp
  exact mul_mem (inv_mem (floorWeylElement_mem_floorFixingSubgroup a p.1))
    (mem_floorUnipotent.1 hp).1

end HermitianPlace

end TauCeti
