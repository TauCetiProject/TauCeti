/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData
public import TauCeti.MeasureTheory.Group.Convolution.Ordered
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.MeasureTheory.Group.Convolution.MeasureSupport
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Bessel
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.SecondCountable

/-!
# The measure of the group and the convolutions over the floors

Let `F` be a place datum (`TauCeti.PlaceData`) for the unitary group `G` of the split form of `T`,
with floor measures `θ_l = F.floorMeasure l` and Heisenberg measures `η_l`
(`TauCeti.HermitianPlace.floorHeisenbergMeasureAt`), and let
`G_l = TauCeti.floorFixingSubgroup ϱ T l` be the fixer of the basis vectors of floor below `l`. The
measure of the group is the convolution `(η_{ϱ+1} ∗ θ_{ϱ+1}) ∗ ⋯ ∗ (η_0 ∗ θ_0)`. The convolutions of
the factors `η_a ∗ θ_a` of some consecutive floors, and of the `θ_a` from a floor `l` on, are also
defined, and those over floors from `l` on are carried by `G_l`.

## Main definitions

* `TauCeti.PlaceData.partialGroupMeasure`: the convolution of the `η_a ∗ θ_a` over the `i` floors
  from `l` on.
* `TauCeti.PlaceData.groupMeasure`: the measure of the group, the convolution over all floors.
* `TauCeti.PlaceData.quotientMeasureFrom`: the convolution `θ_{ϱ+1} ∗ ⋯ ∗ θ_l`.

## Main results

* `TauCeti.PlaceData.ae_partialGroupMeasure_mem_floorFixingSubgroup`,
  `TauCeti.PlaceData.ae_quotientMeasureFrom_mem_floorFixingSubgroup`: the convolutions over
  floors from `l` on are carried by `G_l`.

## Attribution

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
72fead102f663d5c7a407964a13dc0cf9d977207, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`grh/src/New/Spanning/Frames/Levels.lean`, declarations
`New.Floors.PlaceData.partialGroupMeasure`, `New.Floors.PlaceData.groupMeasure`,
`New.Floors.PlaceData.quotientMeasureFrom` and `New.Floors.PlaceData.ae_partialGroupMeasure_mem`.
-/

public section

open MeasureTheory Matrix
open scoped MeasureTheory Pointwise

namespace TauCeti

namespace PlaceData

variable {A : Type*} [CommRing A] [StarRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [LocallyCompactSpace A] [MeasureSpace A] {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : Matrix (κ ⊕ Unit) (κ ⊕ Unit) A} {P : HermitianPlace A} {hT : T.IsHermitian} {ι : Type*}
  [Fintype ι] [DecidableEq ι] {m : ℕ} (F : PlaceData P ϱ hT ι m)

/-- The convolution `(η_{l+i-1} ∗ θ_{l+i-1}) ∗ ⋯ ∗ (η_l ∗ θ_l)` of the Heisenberg and floor
measures of the `i` floors from `l` on. For `l = 0` it is the convolution of the factors of the
floors below `i`. -/
noncomputable def partialGroupMeasure (l i : ℕ) : Measure (unitaryGroupOf (splitGram ϱ T)) :=
  descConv (fun a ↦ P.floorHeisenbergMeasureAt ϱ hT a ∗ₘ F.floorMeasure a) l i

/-- `partialGroupMeasure` as a descending convolution. -/
theorem partialGroupMeasure_def (l i : ℕ) : F.partialGroupMeasure l i =
    descConv (fun a ↦ P.floorHeisenbergMeasureAt ϱ hT a ∗ₘ F.floorMeasure a) l i := (rfl)

/-- The measure `(η_{ϱ+1} ∗ θ_{ϱ+1}) ∗ ⋯ ∗ (η_0 ∗ θ_0)` of the group, the convolution over all
floors. -/
noncomputable def groupMeasure : Measure (unitaryGroupOf (splitGram ϱ T)) :=
  F.partialGroupMeasure 0 (ϱ + 2)

/-- The measure of the group as a descending convolution. -/
theorem groupMeasure_def : F.groupMeasure =
    descConv (fun a ↦ P.floorHeisenbergMeasureAt ϱ hT a ∗ₘ F.floorMeasure a) 0 (ϱ + 2) := (rfl)

/-- The convolution `θ_{ϱ+1} ∗ ⋯ ∗ θ_l` of the floor measures from `l` on. -/
noncomputable def quotientMeasureFrom (l : ℕ) : Measure (unitaryGroupOf (splitGram ϱ T)) :=
  descConv F.floorMeasure l (ϱ + 2 - l)

/-- `quotientMeasureFrom` as a descending convolution. -/
theorem quotientMeasureFrom_def (l : ℕ) :
    F.quotientMeasureFrom l = descConv F.floorMeasure l (ϱ + 2 - l) := (rfl)

/-- The convolutions over the floors are s-finite. -/
instance (l i : ℕ) : SFinite (F.partialGroupMeasure l i) := by
  unfold partialGroupMeasure
  infer_instance

instance : SFinite F.groupMeasure := by
  unfold groupMeasure
  infer_instance

instance (l : ℕ) : SFinite (F.quotientMeasureFrom l) := by
  unfold quotientMeasureFrom
  infer_instance

variable [ContinuousStar A] [PolishSpace A] [BorelSpace A]

omit [LocallyCompactSpace A] [ContinuousStar A] in
/-- The fixer `G_l` of the basis vectors of floor below `l` is a measurable set. -/
private theorem measurableSet_floorFixingSubgroup (l : ℕ) :
    MeasurableSet (floorFixingSubgroup ϱ T l : Set (unitaryGroupOf (splitGram ϱ T))) :=
  (isClosed_floorFixingSubgroup T l).measurableSet

/-- The convolution `η_l ∗ θ_l` of a floor is carried by `G_l`. -/
private theorem ae_heisenbergMeasure_mconv_floorMeasure_mem (l : ℕ) :
    ∀ᵐ σ ∂P.floorHeisenbergMeasureAt ϱ hT l ∗ₘ F.floorMeasure l, σ ∈ floorFixingSubgroup ϱ T l :=
  Measure.ae_mem_mconv_of_ae_mem (measurableSet_floorFixingSubgroup l)
    (Set.mul_subset_iff.2 fun _ hx _ hy ↦ mul_mem hx hy)
    ((P.ae_floorHeisenbergMeasureAt_mem_floorUnipotent ϱ hT l).mono
      fun _ h ↦ (mem_floorUnipotent.1 h).1)
    (F.ae_floorMeasure_mem_floorFixingSubgroup l)

/-- The convolution of the `η_a ∗ θ_a` over the `i` floors from `l` on is carried by `G_l`. -/
theorem ae_partialGroupMeasure_mem_floorFixingSubgroup (l i : ℕ) :
    ∀ᵐ σ ∂F.partialGroupMeasure l i, σ ∈ floorFixingSubgroup ϱ T l :=
  ae_mem_descConv_of_antitone
    (C := fun a ↦ (floorFixingSubgroup ϱ T a : Set (unitaryGroupOf (splitGram ϱ T))))
    (measurableSet_floorFixingSubgroup l) (floorFixingSubgroup ϱ T l).one_mem
    (Set.mul_subset_iff.2 fun _ hx _ hy ↦ mul_mem hx hy)
    (fun _ _ _ _ h ↦ floorFixingSubgroup_antitone h)
    fun a _ _ ↦ F.ae_heisenbergMeasure_mconv_floorMeasure_mem a

/-- The convolution `θ_{ϱ+1} ∗ ⋯ ∗ θ_l` is carried by `G_l`. -/
theorem ae_quotientMeasureFrom_mem_floorFixingSubgroup (l : ℕ) :
    ∀ᵐ σ ∂F.quotientMeasureFrom l, σ ∈ floorFixingSubgroup ϱ T l :=
  ae_mem_descConv_of_antitone
    (C := fun a ↦ (floorFixingSubgroup ϱ T a : Set (unitaryGroupOf (splitGram ϱ T))))
    (measurableSet_floorFixingSubgroup l) (floorFixingSubgroup ϱ T l).one_mem
    (Set.mul_subset_iff.2 fun _ hx _ hy ↦ mul_mem hx hy)
    (fun _ _ _ _ h ↦ floorFixingSubgroup_antitone h)
    fun a _ _ ↦ F.ae_floorMeasure_mem_floorFixingSubgroup a

end PlaceData

end TauCeti
