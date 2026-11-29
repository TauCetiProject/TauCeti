/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Lipschitz.Mass
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Weighted integration and restricted mass of Lipschitz chains

A simplex gives a finite measure by weighting normalized Hausdorff measure with its
fiber cardinality. The chain measure sums these measures with absolute integer
coefficients. Bounded Borel functions are integrable against it, and integrating an
indicator computes the restricted mass.

See Leuzinger and Young, *Filling functions of arithmetic groups*, §2.4, pp. 15–16.
-/

public section

noncomputable section

open CategoryTheory MeasureTheory Set
open scoped ENNReal

universe u

namespace TauCeti.TopCat


variable {Y : Type u} [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {n : ℕ}

/-- The extended number of preimages of a point under a Lipschitz simplex. -/
def lipschitzSimplexMultiplicity (σ : LipschitzSingularSimplex Y n) (y : Y) : ℝ≥0∞ :=
  ((_root_.TopCat.of Y).toSSetObjEquiv _ σ.val ⁻¹' {y}).encard

/-- Point multiplicity of a Lipschitz simplex is Borel measurable. -/
theorem measurable_lipschitzSimplexMultiplicity (σ : LipschitzSingularSimplex Y n) :
    Measurable (lipschitzSimplexMultiplicity σ) :=
  measurable_lipschitzSimplex_multiplicity σ

/-- Normalized Hausdorff measure counted with the multiplicity of a simplex. -/
def lipschitzSimplexVolumeMeasure (σ : LipschitzSingularSimplex Y n) : Measure Y :=
  μHE[n].withDensity (lipschitzSimplexMultiplicity σ)

/-- The total volume measure of a simplex is its normalized volume with multiplicity. -/
theorem lipschitzSimplexVolumeMeasure_univ (σ : LipschitzSingularSimplex Y n) :
    lipschitzSimplexVolumeMeasure σ univ = lipschitzSimplexVolume σ := by
  rw [lipschitzSimplexVolumeMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lipschitzSimplexVolume_def]
  rfl

instance (σ : LipschitzSingularSimplex Y n) : IsFiniteMeasure (lipschitzSimplexVolumeMeasure σ) :=
  ⟨(lipschitzSimplexVolumeMeasure_univ σ).trans_lt (lipschitzSimplexVolume_lt_top σ)⟩

/-- The finite measure obtained by summing simplex multiplicity measures with the absolute
integer coefficients of a chain. -/
def lipschitzSingularChainMassMeasure (c : (lipschitzSingularChainComplex Y).X n) : Measure Y :=
  (lipschitzSingularChainCoefficients c).sum fun σ a ↦
    (a.natAbs : ℝ≥0∞) • lipschitzSimplexVolumeMeasure σ

/-- The total mass measure equals the mass of the chain. -/
theorem lipschitzSingularChainMassMeasure_univ (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzSingularChainMassMeasure c univ = lipschitzSingularChainMass c := by
  rw [lipschitzSingularChainMassMeasure, lipschitzSingularChainMass_def]
  simp only [Finsupp.sum, sum_apply, smul_apply, smul_eq_mul,
    lipschitzSimplexVolumeMeasure_univ]

instance (c : (lipschitzSingularChainComplex Y).X n) :
    IsFiniteMeasure (lipschitzSingularChainMassMeasure c) :=
  ⟨(lipschitzSingularChainMassMeasure_univ c).trans_lt (lipschitzSingularChainMass_lt_top c)⟩

/-- The mass of a chain on a subset of the target. -/
def lipschitzSingularChainMassOn (c : (lipschitzSingularChainComplex Y).X n) (s : Set Y) : ℝ≥0∞ :=
  lipschitzSingularChainMassMeasure c s

/-- Integrate a real function against the multiplicity measure of a Lipschitz chain. -/
def lipschitzSingularChainIntegral (c : (lipschitzSingularChainComplex Y).X n) (φ : Y → ℝ) : ℝ :=
  ∫ y, φ y ∂lipschitzSingularChainMassMeasure c

/-- A bounded Borel weight is integrable against the mass measure. -/
theorem integrable_lipschitzSingularChainMassMeasure
    (c : (lipschitzSingularChainComplex Y).X n) {φ : Y → ℝ} (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ y, ‖φ y‖ ≤ B) : Integrable φ (lipschitzSingularChainMassMeasure c) :=
  (integrable_const B).mono' hφ.aestronglyMeasurable (Filter.Eventually.of_forall hB)

/-- The multiplicity is finite almost everywhere for normalized Hausdorff measure. -/
theorem ae_lipschitzSimplexMultiplicity_lt_top (σ : LipschitzSingularSimplex Y n) :
    ∀ᵐ y ∂μHE[n], lipschitzSimplexMultiplicity σ y < ⊤ := by
  apply ae_lt_top (measurable_lipschitzSimplexMultiplicity σ)
  have h : (∫⁻ y, lipschitzSimplexMultiplicity σ y ∂μHE[n]) = lipschitzSimplexVolume σ :=
    (lipschitzSimplexVolume_def σ).symm
  rw [h]
  exact (lipschitzSimplexVolume_lt_top σ).ne

/-- Restricted mass on a Borel set sums the restricted multiplicity integrals. -/
theorem lipschitzSingularChainMassOn_eq_sum (c : (lipschitzSingularChainComplex Y).X n)
    {s : Set Y} (hs : MeasurableSet s) :
    lipschitzSingularChainMassOn c s =
      (lipschitzSingularChainCoefficients c).sum fun σ a ↦
        (a.natAbs : ℝ≥0∞) * ∫⁻ y in s, lipschitzSimplexMultiplicity σ y ∂μHE[n] := by
  simp only [lipschitzSingularChainMassOn, lipschitzSingularChainMassMeasure, Finsupp.sum,
    sum_apply, smul_apply, smul_eq_mul, lipschitzSimplexVolumeMeasure, withDensity_apply _ hs]

/-- The weighted integral sums the signed integrals of the weight times the simplex
multiplicities, with the absolute integer chain coefficients. -/
theorem lipschitzSingularChainIntegral_eq_sum (c : (lipschitzSingularChainComplex Y).X n)
    {φ : Y → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ y, ‖φ y‖ ≤ B) :
    lipschitzSingularChainIntegral c φ =
      (lipschitzSingularChainCoefficients c).sum fun σ a ↦
        (a.natAbs : ℝ) * ∫ y, (lipschitzSimplexMultiplicity σ y).toReal * φ y ∂μHE[n] := by
  unfold lipschitzSingularChainIntegral lipschitzSingularChainMassMeasure Finsupp.sum
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [integral_smul_measure, lipschitzSimplexVolumeMeasure,
      integral_withDensity_eq_integral_toReal_smul (measurable_lipschitzSimplexMultiplicity σ)
        (ae_lipschitzSimplexMultiplicity_lt_top σ)]
    simp only [ENNReal.toReal_natCast, smul_eq_mul]
  · intro σ _
    exact ((integrable_const B).mono' hφ.aestronglyMeasurable
      (Filter.Eventually.of_forall hB)).smul_measure (ENNReal.natCast_lt_top _).ne

/-- The integral is bounded in absolute value by the weight bound times the total mass. -/
theorem norm_lipschitzSingularChainIntegral_le (c : (lipschitzSingularChainComplex Y).X n)
    {φ : Y → ℝ} {B : ℝ} (hB : ∀ y, ‖φ y‖ ≤ B) :
    ‖lipschitzSingularChainIntegral c φ‖ ≤ B * (lipschitzSingularChainMass c).toReal := by
  simpa only [lipschitzSingularChainIntegral, Measure.real,
    lipschitzSingularChainMassMeasure_univ] using
    (norm_integral_le_of_norm_le_const (μ := lipschitzSingularChainMassMeasure c)
      (Filter.Eventually.of_forall hB))

/-- Integrating a Borel indicator gives the real value of restricted mass. -/
theorem lipschitzSingularChainIntegral_indicator (c : (lipschitzSingularChainComplex Y).X n)
    {s : Set Y} (hs : MeasurableSet s) :
    lipschitzSingularChainIntegral c (s.indicator 1) =
      (lipschitzSingularChainMassOn c s).toReal := by
  rw [lipschitzSingularChainIntegral, integral_indicator hs]
  simp [lipschitzSingularChainMassOn, Measure.real]

/-- Restricted mass is bounded by total mass. -/
theorem lipschitzSingularChainMassOn_le_mass (c : (lipschitzSingularChainComplex Y).X n)
    (s : Set Y) : lipschitzSingularChainMassOn c s ≤ lipschitzSingularChainMass c :=
  (measure_mono (subset_univ s)).trans_eq (lipschitzSingularChainMassMeasure_univ c)

/-- The integral of a Borel indicator recovers the extended restricted mass after coercion. -/
theorem lipschitzSingularChainMassOn_eq_ofReal_indicator
    (c : (lipschitzSingularChainComplex Y).X n) {s : Set Y} (hs : MeasurableSet s) :
    lipschitzSingularChainMassOn c s =
      ENNReal.ofReal (lipschitzSingularChainIntegral c (s.indicator 1)) := by
  rw [lipschitzSingularChainIntegral_indicator c hs, ENNReal.ofReal_toReal]
  exact ((lipschitzSingularChainMassOn_le_mass c s).trans_lt
    (lipschitzSingularChainMass_lt_top c)).ne

@[simp]
theorem lipschitzSingularChainMassOn_univ (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzSingularChainMassOn c univ = lipschitzSingularChainMass c :=
  lipschitzSingularChainMassMeasure_univ c

@[simp]
theorem lipschitzSingularChainIntegral_one (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzSingularChainIntegral c 1 = (lipschitzSingularChainMass c).toReal := by
  simpa using lipschitzSingularChainIntegral_indicator c MeasurableSet.univ

@[simp]
theorem lipschitzSingularChainMassOn_empty (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzSingularChainMassOn c ∅ = 0 := by simp [lipschitzSingularChainMassOn]

@[simp]
theorem lipschitzSingularChainMassMeasure_zero :
    lipschitzSingularChainMassMeasure (0 : (lipschitzSingularChainComplex Y).X n) = 0 := by
  simp [lipschitzSingularChainMassMeasure]

@[simp]
theorem lipschitzSingularChainMassOn_zero (s : Set Y) :
    lipschitzSingularChainMassOn (0 : (lipschitzSingularChainComplex Y).X n) s = 0 := by
  simp [lipschitzSingularChainMassOn]

@[simp]
theorem lipschitzSingularChainIntegral_zero_chain (φ : Y → ℝ) :
    lipschitzSingularChainIntegral (0 : (lipschitzSingularChainComplex Y).X n) φ = 0 := by
  simp [lipschitzSingularChainIntegral]

@[simp]
theorem lipschitzSingularChainIntegral_zero (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzSingularChainIntegral c 0 = 0 := by simp [lipschitzSingularChainIntegral]

end TauCeti.TopCat
