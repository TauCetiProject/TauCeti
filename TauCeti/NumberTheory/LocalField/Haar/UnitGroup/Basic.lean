/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.NumberTheory.LocalField.Haar.Module
import TauCeti.MeasureTheory.Group.Measure
import TauCeti.MeasureTheory.Integral.ComapSubtype
import TauCeti.MeasureTheory.Measure.Haar.DistribChar
import TauCeti.NumberTheory.LocalField.NormedField
import TauCeti.Topology.Algebra.Algebra.Norm.Basic
import TauCeti.Topology.Algebra.Algebra.Units
import TauCeti.Topology.Algebra.Group.Units.Embedding

/-!
# Haar measure on the units of an algebra over a local field

Let `B` be a finite-dimensional algebra over a nonarchimedean local field `K`, with norm
`N : B → K`, `N(b) = det (x ↦ b x)`. If `db` is an additive Haar measure on `B`, then
`|N(b)|⁻¹ db` is a left Haar measure on `Bˣ`, and every left Haar measure on `Bˣ` arises in this way
from exactly one `db`. This file proves the first statement and the existence in the second, for any
topological group `H` with an open embedding `H → B` that is multiplicative. Besides `H = Bˣ` this
covers the group of the units of a larger algebra that lie in `B`.

## Main results

* `Measure.isHaarMeasure_comap_withDensity_inv_normalizedAbsoluteValue_algebraNorm`:
  `|N(b)|⁻¹ db` is a left Haar measure on `H`.
* `Measure.exists_isAddHaarMeasure_eq_comap_withDensity_inv_normalizedAbsoluteValue_algebraNorm`:
  every left Haar measure on `H` is `|N(b)|⁻¹ db` for some `db`.
-/

public section

open MeasureTheory Measure Set Topology TauCeti
open scoped ENNReal NNReal

namespace TauCeti

/-- The density `|N(b)|⁻¹` is measurable. -/
theorem measurable_inv_normalizedAbsoluteValue_algebraNorm {K B : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Ring B] [Algebra K B] [TopologicalSpace B]
    [IsModuleTopology K B] [MeasurableSpace B] [OpensMeasurableSpace B] :
    Measurable fun b : B ↦
      ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) : ℝ≥0∞)⁻¹ := by
  have h := ((continuous_normalizedAbsoluteValue_rpow (K := K) 1).comp
    (continuous_algebraNorm K B)).measurable
  simp only [Function.comp_def, ENNReal.rpow_one] at h
  exact h.inv

end TauCeti

namespace MeasureTheory.Measure

variable {K B H : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Ring B] [Algebra K B] [FiniteDimensional K B]
  [TopologicalSpace B] [IsModuleTopology K B] [MeasurableSpace B] [BorelSpace B]

/-- The measure `|N(b)|⁻¹ db` is invariant under multiplication by units from the left. -/
theorem map_smul_withDensity_inv_normalizedAbsoluteValue_algebraNorm (lam : Measure B)
    [lam.IsAddHaarMeasure] (u : Bˣ) :
    (lam.withDensity fun b ↦ ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) :
      ℝ≥0∞)⁻¹).map (u • ·) =
        lam.withDensity fun b ↦ ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) :
          ℝ≥0∞)⁻¹ := by
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing K B
  have : LocallyCompactSpace B := ModuleTopology.locallyCompactSpace (Module.finBasis K B)
  have : SecondCountableTopology B := ModuleTopology.secondCountableTopology (Module.finBasis K B)
  have hc : ((normalizedAbsoluteValue K (Algebra.norm K u.val) : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.2 (coe_normalizedAbsoluteValue_ne_zero
      (u.isUnit.map (Algebra.norm K)).ne_zero)
  have hdet : LinearMap.det (DistribSMul.toLinearMap K B u) = Algebra.norm K u.val := by
    rw [Algebra.norm_apply]
    exact congrArg LinearMap.det (LinearMap.ext fun _ ↦ by simp [Units.smul_def])
  refine map_smul_withDensity lam u fun b ↦ ?_
  have hmul : ((normalizedAbsoluteValue K (Algebra.norm K (u • b)) : ℝ≥0) : ℝ≥0∞) =
      (normalizedAbsoluteValue K (Algebra.norm K u.val) : ℝ≥0) *
        (normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) := by
    simp only [Units.smul_def, smul_eq_mul, map_mul, NNRat.cast_mul, ENNReal.coe_mul]
  rw [distribHaarChar_eq_normalizedAbsoluteValue_det_of_isModuleTopology K, hdet, hmul,
    ENNReal.mul_inv (.inl hc) (.inl ENNReal.coe_ne_top),
    ENNReal.mul_inv_cancel_left hc ENNReal.coe_ne_top]

/-- A group that is openly embedded in `B` is a second countable locally compact group. -/
private theorem topologicalProperties_of_isOpenEmbedding (K : Type*) {B H : Type*} [Field K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [Ring B] [Algebra K B]
    [FiniteDimensional K B] [TopologicalSpace B] [IsModuleTopology K B] [Group H]
    [TopologicalSpace H] {ι : H →* B} (hι : IsOpenEmbedding ι) :
    IsTopologicalGroup H ∧ LocallyCompactSpace H ∧ SecondCountableTopology H := by
  have : LocallyCompactSpace B := ModuleTopology.locallyCompactSpace (Module.finBasis K B)
  have : SecondCountableTopology B := ModuleTopology.secondCountableTopology (Module.finBasis K B)
  have : ContinuousMul B := (IsModuleTopology.isTopologicalRing K B).toContinuousMul
  have := IsModuleTopology.isOpenUnits K B
  exact ⟨hι.isInducing.isTopologicalGroup_of_isOpenUnits, hι.locallyCompactSpace,
    hι.isEmbedding.secondCountableTopology⟩

variable [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]

/-- **`|N(b)|⁻¹ db` is a Haar measure on an open group of units.** Let `H` be a group with a
multiplicative open embedding `ι` into the finite-dimensional algebra `B`, for instance the group
`Bˣ`. The pullback to `H` of `|N(b)|⁻¹ db`, for an additive Haar measure `db` on `B`, is a left Haar
measure. -/
theorem isHaarMeasure_comap_withDensity_inv_normalizedAbsoluteValue_algebraNorm {ι : H →* B}
    (hι : IsOpenEmbedding ι) (lam : Measure B) [lam.IsAddHaarMeasure] :
    ((lam.withDensity fun b ↦ ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) :
      ℝ≥0∞)⁻¹).comap ι).IsHaarMeasure := by
  have : LocallyCompactSpace B := ModuleTopology.locallyCompactSpace (Module.finBasis K B)
  have : SecondCountableTopology B := ModuleTopology.secondCountableTopology (Module.finBasis K B)
  have : ContinuousMul B := (IsModuleTopology.isTopologicalRing K B).toContinuousMul
  obtain ⟨_, _, _⟩ := topologicalProperties_of_isOpenEmbedding K hι
  have hm : MeasurableEmbedding ι := hι.measurableEmbedding
  let w : B → ℝ≥0∞ := fun b ↦ ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) : ℝ≥0∞)⁻¹
  let v : H → ℝ≥0 := fun h ↦ (normalizedAbsoluteValue K (Algebra.norm K (ι h)) : ℝ≥0)⁻¹
  have hN (h : H) : (normalizedAbsoluteValue K (Algebra.norm K (ι h)) : ℝ≥0) ≠ 0 :=
    coe_normalizedAbsoluteValue_ne_zero (((Group.isUnit h).map ι).map (Algebra.norm K)).ne_zero
  have hv : Continuous v := (continuous_normalizedAbsoluteValue_nnreal.comp
    ((continuous_algebraNorm K B).comp hι.continuous)).inv₀ hN
  -- In terms of the pullback of `db`, the measure has the continuous positive density `v`.
  have : IsFiniteMeasureOnCompacts (lam.comap ι) := .comap' lam hι.continuous hm
  have : (lam.comap ι).IsOpenPosMeasure := .comap lam hι
  have hdensity : (lam.withDensity w).comap ι = (lam.comap ι).withDensity fun h ↦ v h :=
    Measure.ext fun s hs ↦ by
      simp only [v, ENNReal.coe_inv (hN _)]
      rw [hm.comap_apply, withDensity_apply _ (hm.measurableSet_image.2 hs),
        withDensity_apply _ hs, ← hm.setLIntegral_comap_of_subset_range (image_subset_range ι s),
        preimage_image_eq _ hι.injective]
  have : IsLocallyFiniteMeasure ((lam.withDensity w).comap ι) := hdensity ▸ .withDensity_coe hv
  have : ((lam.withDensity w).comap ι).IsOpenPosMeasure :=
    hdensity ▸ (withDensity_absolutelyContinuous' hv.measurable.coe_nnreal_ennreal.aemeasurable
      (ae_of_all _ fun h ↦ ENNReal.coe_ne_zero.2 (inv_ne_zero (hN h)))).isOpenPosMeasure
  -- Left translation by `g` is multiplication by the unit `ι g` in the coordinates of `B`.
  have : ((lam.withDensity w).comap ι).IsMulLeftInvariant :=
    isMulLeftInvariant_comap_of_map_mul_left_eq_self fun g ↦ by
      simpa only [Units.smul_def, smul_eq_mul, MonoidHom.coe_toHomUnits] using
        map_smul_withDensity_inv_normalizedAbsoluteValue_algebraNorm lam (ι.toHomUnits g)
  exact { }

/-- **Every Haar measure on an open group of units is `|N(b)|⁻¹ db`.** Let `H` be a group with
a multiplicative open embedding `ι` into the finite-dimensional algebra `B`, for instance the group
`Bˣ`. Every left Haar measure on `H` is the pullback of `|N(b)|⁻¹ db` for some additive Haar measure
`db` on `B`. -/
theorem exists_isAddHaarMeasure_eq_comap_withDensity_inv_normalizedAbsoluteValue_algebraNorm
    {ι : H →* B} (hι : IsOpenEmbedding ι) (μ : Measure H) [μ.IsHaarMeasure] :
    ∃ lam : Measure B, lam.IsAddHaarMeasure ∧ μ = (lam.withDensity fun b ↦
      ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) : ℝ≥0∞)⁻¹).comap ι := by
  have : IsTopologicalAddGroup B := IsModuleTopology.isTopologicalAddGroup K B
  have : LocallyCompactSpace B := ModuleTopology.locallyCompactSpace (Module.finBasis K B)
  have : SecondCountableTopology B := ModuleTopology.secondCountableTopology (Module.finBasis K B)
  obtain ⟨_, _, _⟩ := topologicalProperties_of_isOpenEmbedding K hι
  let μ₀ : Measure H := ((addHaar : Measure B).withDensity fun b ↦
    ((normalizedAbsoluteValue K (Algebra.norm K b) : ℝ≥0) : ℝ≥0∞)⁻¹).comap ι
  have : μ₀.IsHaarMeasure :=
    isHaarMeasure_comap_withDensity_inv_normalizedAbsoluteValue_algebraNorm hι addHaar
  refine ⟨haarScalarFactor μ μ₀ • addHaar,
    IsAddHaarMeasure.nnreal_smul _ (haarScalarFactor_pos_of_isHaarMeasure μ μ₀).ne', ?_⟩
  conv_lhs => rw [isMulLeftInvariant_eq_smul μ μ₀]
  rw [ENNReal.smul_def, ENNReal.smul_def, withDensity_smul_measure, comap_smul]

end MeasureTheory.Measure
