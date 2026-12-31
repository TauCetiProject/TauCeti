/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Datum
public import TauCeti.MeasureTheory.Group.Convolution.GelfandPair
public import TauCeti.NumberTheory.HeckeRing.Basic
import TauCeti.Algebra.AlgebraicGroup.Chevalley.BruhatTits.Involution
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.HopfIdealPoints.Topology
import TauCeti.NumberTheory.HeckeRing.Commensurated
import TauCeti.Topology.Algebra.Group.Units

/-!
# Split Chevalley groups over nonarchimedean local fields

Let `F` be a nonarchimedean local field with ring of integers `𝒪`, and `𝒢` the split semisimple
Chevalley group scheme over `ℤ` of a Chevalley datum, of any type and any isogeny class. The
subgroup `𝒢(𝒪)` of `𝒢(F)` is compact and open, so every double coset of it is a finite union of left
cosets. By Gelfand's trick for the Chevalley involution, `(𝒢(F), 𝒢(𝒪))` is a Gelfand pair.

## Main results

All in the namespace `TauCeti.DynkinType.ChevalleyDatum`.

* `isOpen_range_map_integer`, `isCompact_range_map_integer`: `𝒢(𝒪)` is a compact open subgroup of
  `𝒢(F)`.
* `isHeckeTriple_range_map_integer`: `𝒢(𝒪)` is commensurated by `𝒢(F)`.
* `isGelfandPair_range_map_integer`: `(𝒢(F), 𝒢(𝒪))` is a Gelfand pair.

## References

* J. Tits, *Reductive groups over local fields*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), §3.3.3.
-/

public section

open ValuativeRel

namespace TauCeti.DynkinType.ChevalleyDatum

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
  (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The subgroup `𝒢(𝒪)` of `𝒢(F)`. -/
local notation "𝒢𝒪" => MonoidHom.range (GeneralLinear.IntegralPointsPresentation.map
  (pointsPresentation D 𝒪[F]) (pointsPresentation D F) (algebraMap 𝒪[F] F))

/-- `𝒢(𝒪)` is open in `𝒢(F)` for a nonarchimedean local field `F`. -/
theorem isOpen_range_map_integer : IsOpen (𝒢𝒪 : Set (D.points F)) :=
  GeneralLinear.IntegralPointsPresentation.isOpen_range_map _ _
    (valuation F).isOpen_integer.isOpenEmbedding_subtypeVal

/-- `𝒢(𝒪)` is a compact subset of `𝒢(F)` for a nonarchimedean local field `F`. -/
theorem isCompact_range_map_integer : IsCompact (𝒢𝒪 : Set (D.points F)) :=
  GeneralLinear.IntegralPointsPresentation.isCompact_range_map _ _ continuous_subtypeVal

/-- `𝒢(𝒪)` is a compact group for a nonarchimedean local field `F`. -/
instance compactSpace_range_map_integer : CompactSpace 𝒢𝒪 :=
  isCompact_iff_compactSpace.1 (D.isCompact_range_map_integer F)

/-- `𝒢(𝒪)` is commensurated by `𝒢(F)` for a nonarchimedean local field `F`, so every double coset of
it is a finite union of left cosets. -/
instance isHeckeTriple_range_map_integer : IsHeckeTriple (⊤ : Submonoid (D.points F)) 𝒢𝒪 𝒢𝒪 :=
  .top_of_isCompact_of_isOpen (D.isCompact_range_map_integer F) (D.isOpen_range_map_integer F)

open MeasureTheory in
/-- **`(𝒢(F), 𝒢(𝒪))` is a Gelfand pair** for a nonarchimedean local field `F`: convolution of
continuous compactly supported functions on `𝒢(F)` that are invariant under left and right
translation by `𝒢(𝒪)` is commutative, for every Haar measure. -/
theorem isGelfandPair_range_map_integer [MeasurableSpace (D.points F)] [BorelSpace (D.points F)]
    (μ : Measure (D.points F)) [μ.IsHaarMeasure] : μ.IsGelfandPair 𝒢𝒪 :=
  Measure.isGelfandPair_of_antiAut μ _ (σ := fun g ↦ D.chevalleyInvolution F g⁻¹)
    ((D.continuous_chevalleyInvolution F).comp continuous_inv) (fun _ _ ↦ by simp)
    (fun _ ↦ by simp) D.exists_chevalleyInvolution_inv_eq_mul_mul

end TauCeti.DynkinType.ChevalleyDatum
