/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.PlaceData.GroupMeasure.Basic
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.Haar
public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.Bessel.Unipotent.HeisenbergConvolution
public import TauCeti.MeasureTheory.Group.OrbitCutoff.Basic
import TauCeti.MeasureTheory.Group.Arithmetic

/-!
# The measure of the group splits off the unipotent Bessel group

Let `F` be a place datum (`TauCeti.PlaceData`) for the unitary group `G` of the split form of `T`,
with floor measures `θ_l = F.floorMeasure l` and Heisenberg measures `η_l`
(`TauCeti.HermitianPlace.floorHeisenbergMeasureAt`). The measure of the group is the convolution
`(η_{ϱ+1} ∗ θ_{ϱ+1}) ∗ ⋯ ∗ (η_0 ∗ θ_0)` of the factors of the floors. Since `θ_l` is carried by the
fixer of the floors below `l`, which commutes with `η_0 ∗ ⋯ ∗ η_{l-1}`, the Heisenberg measures
move to the left:
`M = (η_0 ∗ ⋯ ∗ η_{ϱ-1}) ∗ θ_{≥0}`, with `θ_{≥0} = θ_{ϱ+1} ∗ ⋯ ∗ θ_0`
(`TauCeti.PlaceData.groupMeasure_eq_ascConv_mconv_quotientMeasureFrom`).

At the place `ℂ`, for `T = diag(1_κ, -1)`, the convolution of the Heisenberg measures is the
measure `μ_U` of the unipotent Bessel group `U` (`TauCeti.besselUVolume`), so `M = μ_U ∗ θ_{≥0}`.
Hence `θ_{≥0}` computes integrals over `U \ G`: a measurable function on `G` that is invariant
under left multiplication by `U` has the same law under `θ_{≥0}` as under `M` weighted by an orbit
cutoff of `μ_U` (`MeasureTheory.Measure.cutoffMeasure`).

## Main results

* `TauCeti.PlaceData.groupMeasure_eq_map_besselUVolume_mconv`: at `ℂ`, `M = μ_U ∗ θ_{≥0}`.
* `TauCeti.PlaceData.identDistrib_cutoffMeasure_groupMeasure_quotientMeasureFrom_zero`,
  `TauCeti.PlaceData.lintegral_quotientMeasureFrom_zero_eq`: at `ℂ`, `θ_{≥0}` integrates
  `U`-invariant functions over `U \ G`.

## Attribution

Adapted from leanprover-community/riemann-hypothesis at commit bc0e48a9c6 (Apache 2.0, descended
from https://github.com/lsernau/grh-lean), file `src/New/Spanning/Frames/RealPlaceGauge.lean`
(`New.Floors.RealPlaceSizes.identDistrib_quotientMeasureFrom_haarRatio_smul` and the third clause
of `New.Floors.RealPlaceSizes.haarRatio_ne_zero_and_groupMeasure_eq_smul`). There the place datum
at `ℂ` is one explicit datum with numerical hypotheses, and the quotient is taken against
`haarRatio` times a fixed Haar measure; here the place datum at `ℂ` is any datum, and the quotient
is taken against the measure of the group itself.
-/

public section

open MeasureTheory Matrix ProbabilityTheory
open scoped MeasureTheory ENNReal

namespace TauCeti.PlaceData

section Complex

variable {ϱ : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
  {hT : (middleGram (κ := κ) (1 : ℂ)).IsHermitian} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {m : ℕ} (F : PlaceData HermitianPlace.complex ϱ hT ι m)

/-- At `ℂ`, the measure of the group is `μ_U ∗ θ_{≥0}`, where `μ_U` is the measure of the
unipotent Bessel group `U` (`TauCeti.besselUVolume`), carried to `G₁` by the inclusion. -/
theorem groupMeasure_eq_map_besselUVolume_mconv :
    F.groupMeasure = (besselUVolume ϱ κ 1).map Subtype.val ∗ₘ F.quotientMeasureFrom 0 := by
  rw [groupMeasure_eq_ascConv_mconv_quotientMeasureFrom,
    ascConv_floorHeisenbergMeasureAt_eq_map_besselUVolume]

/-- **`θ_{≥0}` integrates over `U \ G₁`.** At `ℂ`, a measurable function `f` on `G₁` that is
invariant under left multiplication by the unipotent Bessel group `U` has the same law under the
convolution `θ_{≥0}` of the floor measures as under the measure of the group weighted by an orbit
cutoff of `μ_U` (`MeasureTheory.Measure.cutoffMeasure`), which integrates over `U \ G₁`. -/
theorem identDistrib_cutoffMeasure_groupMeasure_quotientMeasureFrom_zero {α : Type*}
    [MeasurableSpace α] {f : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → α}
    (hf : Measurable f)
    (hinv : ∀ u ∈ besselU ϱ (middleGram (κ := κ) (1 : ℂ)), ∀ g, f (u * g) = f g) :
    IdentDistrib f f ((besselUVolume ϱ κ 1).cutoffMeasure F.groupMeasure)
      (F.quotientMeasureFrom 0) := by
  have := isHaarMeasure_besselUVolume (ϱ := ϱ) (κ := κ) (star_one ℂ)
  set θ := F.quotientMeasureFrom 0
  set ν := besselUVolume ϱ κ (1 : ℂ)
  -- `(g, u) ↦ u g` carries `θ × μ_U` to the measure of the group, which is `μ_U ∗ θ`
  have h_val : MeasurePreserving Subtype.val ν (ν.map Subtype.val) :=
    measurable_subtypeVal.measurePreserving ν
  have h_swap : MeasurePreserving
      (fun p : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) ×
          besselU ϱ (middleGram (κ := κ) (1 : ℂ)) ↦ ((p.2 : unitaryGroupOf _), p.1))
      (θ.prod ν) ((ν.map Subtype.val).prod θ) :=
    (h_val.prod (.id θ)).comp Measure.measurePreserving_swap
  have h_mul : MeasurePreserving (fun p ↦ p.1 * p.2) ((ν.map Subtype.val).prod θ)
      F.groupMeasure :=
    ⟨measurable_mul, by rw [F.groupMeasure_eq_map_besselUVolume_mconv, Measure.mconv]⟩
  have : HasOrbitCutoff ν (unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ)))) :=
    hasOrbitCutoff_of_isHaarMeasure_besselU ν
  exact identDistrib_cutoffMeasure_of_measurePreserving (.id ν) (h_mul.comp h_swap) hf
    measurable_id fun u g ↦ hinv u u.property g

/-- At `ℂ`, the integral against `θ_{≥0}` of a measurable function `f ≥ 0` on `G₁` that is
invariant under left multiplication by the unipotent Bessel group `U` is its integral over `U \ G₁`
against the measure of the group, computed with an orbit cutoff of `μ_U`. -/
theorem lintegral_quotientMeasureFrom_zero_eq
    {f : unitaryGroupOf (splitGram ϱ (middleGram (κ := κ) (1 : ℂ))) → ℝ≥0∞} (hf : Measurable f)
    (hinv : ∀ u ∈ besselU ϱ (middleGram (κ := κ) (1 : ℂ)), ∀ g, f (u * g) = f g) :
    ∫⁻ g, f g ∂F.quotientMeasureFrom 0 =
      ∫⁻ g, f g ∂(besselUVolume ϱ κ 1).cutoffMeasure F.groupMeasure :=
  (F.identDistrib_cutoffMeasure_groupMeasure_quotientMeasureFrom_zero hf hinv).lintegral_eq.symm

end Complex

end TauCeti.PlaceData
