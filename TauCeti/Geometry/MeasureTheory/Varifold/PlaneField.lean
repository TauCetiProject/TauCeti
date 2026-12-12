/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Euclidean
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Euclidean varifolds from measurable plane fields

The image of a position measure under `x ↦ (x, P x)` is the varifold of an a.e. measurable
plane field. This module gives its position marginal, weight, integral, and restriction formulas,
and finiteness on compact sets when the position measure is finite on compact sets.

The plane-field and rectifiable-varifold constructions are adapted from Riccardo Brasca's
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/9345c162f51f890d33c595777a7136b9092dad5f/ForTauCeti/Geometry/MeasureTheory/Varifold/RectifiablePlane.lean).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §38.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] {k : ℕ} {W : Opens E}

/-- The varifold of an a.e. measurable plane field is the graph measure of `x ↦ (x, P x)`. -/
def planeFieldVarifold (μ : Measure W) (P : W → grassmannian ℝ E k)
    (_hP : AEMeasurable P μ) : Measure (W × grassmannian ℝ E k) := μ.map fun x ↦ (x, P x)

/-- The plane-field varifold is the pushforward along the graph map. -/
theorem planeFieldVarifold_def (μ : Measure W) (P : W → grassmannian ℝ E k)
    (hP : AEMeasurable P μ) : planeFieldVarifold μ P hP = μ.map fun x ↦ (x, P x) :=
  (rfl)

/-- A measurable set of position-plane pairs has the mass of its graph preimage. -/
theorem planeFieldVarifold_apply (μ : Measure W) {P : W → grassmannian ℝ E k}
    (hP : AEMeasurable P μ) {s : Set (W × grassmannian ℝ E k)} (hs : MeasurableSet s) :
    planeFieldVarifold μ P hP s = μ {x | (x, P x) ∈ s} :=
  Measure.map_apply_of_aemeasurable (aemeasurable_id.prodMk hP) hs

/-- Nonnegative integrals against a plane-field varifold are integrals along its graph. -/
theorem lintegral_planeFieldVarifold (μ : Measure W) {P : W → grassmannian ℝ E k}
    (hP : AEMeasurable P μ) {f : W × grassmannian ℝ E k → ℝ≥0∞}
    (hf : AEMeasurable f (planeFieldVarifold μ P hP)) :
    ∫⁻ p, f p ∂planeFieldVarifold μ P hP = ∫⁻ x, f (x, P x) ∂μ :=
  lintegral_map' hf (aemeasurable_id.prodMk hP)

/-- Vector-valued integrals against a plane-field varifold are integrals along its graph. -/
theorem integral_planeFieldVarifold {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (μ : Measure W) {P : W → grassmannian ℝ E k} (hP : AEMeasurable P μ)
    {f : W × grassmannian ℝ E k → G}
    (hf : AEStronglyMeasurable f (planeFieldVarifold μ P hP)) :
    ∫ p, f p ∂planeFieldVarifold μ P hP = ∫ x, f (x, P x) ∂μ :=
  integral_map (aemeasurable_id.prodMk hP) hf

/-- The position marginal of a plane-field varifold is its base measure. -/
@[simp]
theorem map_fst_planeFieldVarifold (μ : Measure W) {P : W → grassmannian ℝ E k}
    (hP : AEMeasurable P μ) : (planeFieldVarifold μ P hP).map Prod.fst = μ :=
  (Measure.fst_map_prodMk₀ aemeasurable_id hP).trans Measure.map_id

/-- The weight of an a.e. measurable plane field's varifold is its position measure on `E`. -/
@[simp]
theorem weight_planeFieldVarifold (μ : Measure W) {P : W → grassmannian ℝ E k}
    (hP : AEMeasurable P μ) : weight (planeFieldVarifold μ P hP) = μ.map Subtype.val := by
  rw [weight_eq_map_map_fst, map_fst_planeFieldVarifold]

/-- Plane fields that agree almost everywhere give the same graph measure. -/
theorem planeFieldVarifold_congr {μ : Measure W} {P Q : W → grassmannian ℝ E k}
    (hP : AEMeasurable P μ) (hPQ : P =ᵐ[μ] Q) :
    planeFieldVarifold μ P hP = planeFieldVarifold μ Q (hP.congr hPQ) := by
  apply Measure.map_congr
  filter_upwards [hPQ] with x hx
  simp [hx]

/-- The graph measure of the zero position measure is zero. -/
@[simp]
theorem planeFieldVarifold_zero (P : W → grassmannian ℝ E k) :
    planeFieldVarifold 0 P aemeasurable_zero_measure = 0 :=
  Measure.map_zero _

/-- Plane-field varifolds are additive in the position measure. -/
@[simp]
theorem planeFieldVarifold_add (μ ν : Measure W) {P : W → grassmannian ℝ E k}
    (hPμ : AEMeasurable P μ) (hPν : AEMeasurable P ν) :
    planeFieldVarifold (μ + ν) P (hPμ.add_measure hPν) =
      planeFieldVarifold μ P hPμ + planeFieldVarifold ν P hPν :=
  AEMeasurable.map_add₀ (aemeasurable_id.prodMk hPμ) (aemeasurable_id.prodMk hPν)

/-- Scaling the position measure scales the plane-field varifold. -/
@[simp]
theorem planeFieldVarifold_smul (c : ℝ≥0∞) (μ : Measure W)
    {P : W → grassmannian ℝ E k} (hP : AEMeasurable P μ) :
    planeFieldVarifold (c • μ) P (hP.smul_measure c) = c • planeFieldVarifold μ P hP :=
  Measure.map_smul c (aemeasurable_id.prodMk hP)

/-- Restricting a graph measure over a measurable position set restricts its position measure. -/
theorem planeFieldVarifold_restrict (μ : Measure W) {P : W → grassmannian ℝ E k}
    (hP : AEMeasurable P μ) {A : Set E} (hA : MeasurableSet A) :
    (planeFieldVarifold μ P hP).restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' A)) =
      planeFieldVarifold (μ.restrict (Subtype.val ⁻¹' A)) P hP.restrict :=
  Measure.restrict_map_of_aemeasurable (aemeasurable_id.prodMk hP)
    (hA.preimage (measurable_subtypeVal.comp measurable_fst))

/-- The graph measure of a plane field over a measure finite on compact sets is finite on
compact sets. -/
instance isFiniteMeasureOnCompacts_planeFieldVarifold (μ : Measure W)
    [IsFiniteMeasureOnCompacts μ] {P : W → grassmannian ℝ E k} (hP : AEMeasurable P μ) :
    IsFiniteMeasureOnCompacts (planeFieldVarifold μ P hP) := by
  have : IsFiniteMeasureOnCompacts ((planeFieldVarifold μ P hP).map Prod.fst) := by
    rw [map_fst_planeFieldVarifold]
    infer_instance
  exact Measure.isFiniteMeasureOnCompacts_of_map _ continuous_fst measurable_fst.aemeasurable

variable [BorelSpace E]

/-- Restricting a measurable plane field's varifold to an open subset restricts its base measure
and its plane field along the inclusion. -/
theorem restrictOpens_planeFieldVarifold {W' : Opens E} (h : W' ≤ W) (μ : Measure W)
    {P : W → grassmannian ℝ E k} (hP : Measurable P) :
    restrictOpens (planeFieldVarifold μ P hP.aemeasurable) h =
      planeFieldVarifold (μ.comap (inclusion h)) (P ∘ inclusion h)
        (hP.comp (measurable_inclusion h)).aemeasurable := by
  ext s hs
  rw [restrictOpens_apply, planeFieldVarifold_apply μ hP.aemeasurable
    ((measurableEmbedding_inclusion_prodMap h).measurableSet_image' hs),
    planeFieldVarifold_apply _ (hP.comp (measurable_inclusion h)).aemeasurable hs,
    (W'.isOpen.measurableSet.measurableEmbedding_inclusion h).comap_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨⟨y, Q⟩, hy, hx⟩
    simp only [Prod.map_apply, id_eq, Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl⟩ := hx
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(y, P (inclusion h y)), hy, rfl⟩

end Euclidean
