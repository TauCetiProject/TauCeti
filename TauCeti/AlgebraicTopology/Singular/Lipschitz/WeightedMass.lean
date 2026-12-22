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

/-- The finite measure obtained by summing simplex multiplicity measures with the absolute
integer coefficients of a chain. -/
def lipschitzSingularChainMassMeasure (c : (lipschitzSingularChainComplex Y).X n) : Measure Y :=
  (lipschitzSingularChainCoefficients c).sum fun σ a ↦
    (a.natAbs : ℝ≥0∞) • lipschitzSimplexVolumeMeasure σ

/-- The chain mass measure is the absolute-coefficient sum of the simplex volume measures. -/
theorem lipschitzSingularChainMassMeasure_def (c : (lipschitzSingularChainComplex Y).X n) :
    lipschitzSingularChainMassMeasure c =
      (lipschitzSingularChainCoefficients c).sum fun σ a ↦
        (a.natAbs : ℝ≥0∞) • lipschitzSimplexVolumeMeasure σ := (rfl)

/-- The total mass measure equals the mass of the chain. -/
@[simp]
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

/-- Restricted mass evaluates the mass measure on the given set. -/
theorem lipschitzSingularChainMassOn_def (c : (lipschitzSingularChainComplex Y).X n)
    (s : Set Y) : lipschitzSingularChainMassOn c s = lipschitzSingularChainMassMeasure c s := (rfl)

/-- Integrate a real function against the multiplicity measure of a Lipschitz chain. -/
def lipschitzSingularChainIntegral (c : (lipschitzSingularChainComplex Y).X n) (φ : Y → ℝ) : ℝ :=
  ∫ y, φ y ∂lipschitzSingularChainMassMeasure c

/-- The weighted chain integral is the Bochner integral against the chain mass measure. -/
theorem lipschitzSingularChainIntegral_def (c : (lipschitzSingularChainComplex Y).X n)
    (φ : Y → ℝ) :
    lipschitzSingularChainIntegral c φ = ∫ y, φ y ∂lipschitzSingularChainMassMeasure c := (rfl)

/-- A bounded Borel weight is integrable against the mass measure. -/
theorem integrable_lipschitzSingularChainMassMeasure
    (c : (lipschitzSingularChainComplex Y).X n) {φ : Y → ℝ} (hφ : Measurable φ)
    {B : ℝ} (hB : ∀ y, ‖φ y‖ ≤ B) : Integrable φ (lipschitzSingularChainMassMeasure c) :=
  (integrable_const B).mono' hφ.aestronglyMeasurable (Filter.Eventually.of_forall hB)

/-- Restricted mass on a Borel set sums the restricted multiplicity integrals. -/
theorem lipschitzSingularChainMassOn_eq_sum (c : (lipschitzSingularChainComplex Y).X n)
    {s : Set Y} (hs : MeasurableSet s) :
    lipschitzSingularChainMassOn c s =
      (lipschitzSingularChainCoefficients c).sum fun σ a ↦
        (a.natAbs : ℝ≥0∞) * ∫⁻ y in s, lipschitzSimplexMultiplicity σ y ∂μHE[n] := by
  simp only [lipschitzSingularChainMassOn, lipschitzSingularChainMassMeasure, Finsupp.sum,
    sum_apply, smul_apply, smul_eq_mul, lipschitzSimplexVolumeMeasure_apply _ hs]

/-- The weighted integral sums the signed integrals of the weight times the simplex
multiplicities, with the absolute integer chain coefficients. -/
theorem lipschitzSingularChainIntegral_eq_sum (c : (lipschitzSingularChainComplex Y).X n)
    {φ : Y → ℝ} (hφ : Integrable φ (lipschitzSingularChainMassMeasure c)) :
    lipschitzSingularChainIntegral c φ =
      (lipschitzSingularChainCoefficients c).sum fun σ a ↦
        (a.natAbs : ℝ) * ∫ y, (lipschitzSimplexMultiplicity σ y).toReal * φ y ∂μHE[n] := by
  unfold lipschitzSingularChainIntegral lipschitzSingularChainMassMeasure Finsupp.sum
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hmeas : Measurable (lipschitzSimplexMultiplicity σ) :=
      (funext (lipschitzSimplexMultiplicity_def σ)).symm ▸
        measurable_lipschitzSimplex_multiplicity σ
    rw [integral_smul_measure, lipschitzSimplexVolumeMeasure_def,
      integral_withDensity_eq_integral_toReal_smul hmeas
        (ae_lipschitzSimplexMultiplicity_lt_top σ)]
    simp only [ENNReal.toReal_natCast, smul_eq_mul]
  · exact integrable_finsetSum_measure.1 hφ

/-- In particular, the simplex expansion applies to every bounded Borel weight. -/
theorem lipschitzSingularChainIntegral_eq_sum_of_bounded
    (c : (lipschitzSingularChainComplex Y).X n)
    {φ : Y → ℝ} (hφ : Measurable φ) {B : ℝ} (hB : ∀ y, ‖φ y‖ ≤ B) :
    lipschitzSingularChainIntegral c φ =
      (lipschitzSingularChainCoefficients c).sum fun σ a ↦
        (a.natAbs : ℝ) * ∫ y, (lipschitzSimplexMultiplicity σ y).toReal * φ y ∂μHE[n] :=
  lipschitzSingularChainIntegral_eq_sum c (integrable_lipschitzSingularChainMassMeasure c hφ hB)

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
