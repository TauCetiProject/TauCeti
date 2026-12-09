/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Measurable
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane
public import TauCeti.Geometry.MeasureTheory.Varifold.Euclidean
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Euclidean varifolds from measurable plane fields

The image of a position measure under `x ↦ (x, P x)` is the varifold of a measurable plane field.
For a rectifiable set, the plane field can be chosen to be an approximate tangent plane almost
everywhere, and the weight is the set's restricted Hausdorff measure.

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

/-- The weight of an a.e. measurable plane field's varifold is its position measure on `E`. -/
@[simp]
theorem weight_planeFieldVarifold (μ : Measure W) {P : W → grassmannian ℝ E k}
    (hP : AEMeasurable P μ) : weight (planeFieldVarifold μ P hP) = μ.map Subtype.val := by
  rw [weight_def, planeFieldVarifold_def,
    AEMeasurable.map_map_of_aemeasurable
      (f := fun x : W ↦ (x, P x)) (g := fun p ↦ (p.1 : E))
      (measurable_subtypeVal.comp measurable_fst).aemeasurable (aemeasurable_id.prodMk hP)]
  simp only [Function.comp_def]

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
theorem isFiniteMeasureOnCompacts_planeFieldVarifold (μ : Measure W)
    [IsFiniteMeasureOnCompacts μ] {P : W → grassmannian ℝ E k} (hP : AEMeasurable P μ) :
    IsFiniteMeasureOnCompacts (planeFieldVarifold μ P hP) := by
  have hfst : (planeFieldVarifold μ P hP).map Prod.fst = μ := by
    rw [planeFieldVarifold_def, AEMeasurable.map_map_of_aemeasurable
      (f := fun x : W ↦ (x, P x)) measurable_fst.aemeasurable (aemeasurable_id.prodMk hP)]
    simp [Function.comp_def]
  have : IsFiniteMeasureOnCompacts ((planeFieldVarifold μ P hP).map Prod.fst) := by
    rw [hfst]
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
    obtain rfl : inclusion h y = x := congrArg Prod.fst hx
    have hQ : Q = P (inclusion h y) := congrArg Prod.snd hx
    subst Q
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨(y, P (inclusion h y)), hy, rfl⟩

end Euclidean

namespace TauCeti.CountablyRectifiable

open Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

/-- A countably rectifiable set with locally finite Hausdorff measure has a measurable
Grassmannian-valued approximate tangent plane field. A fixed plane fills its exceptional set. -/
theorem exists_measurable_approximate_tangent_planeField {S : Set E}
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict S)] (P₀ : grassmannian ℝ E k) :
    ∃ P : E → grassmannian ℝ E k, Measurable P ∧
      ∀ᵐ x ∂μHE[k], x ∈ S → ∃ U : Submodule ℝ E,
        (P x).val = U.starProjection ∧ IsApproximateTangentPlane k S x U := by
  classical
  obtain ⟨Q, hQ, hQS⟩ := hS.exists_measurable_approximate_tangent_projection hSm
  let R (x : E) : grassmannian ℝ E k :=
    if hx : Q x ∈ grassmannian ℝ E k then ⟨Q x, hx⟩ else P₀
  have hM : MeasurableSet {x | Q x ∈ grassmannian ℝ E k} :=
    isClosed_grassmannian.measurableSet.preimage hQ
  refine ⟨R, ?_, ?_⟩
  · apply Measurable.subtype_mk (f := fun x ↦ (R x).val)
    have heq : (fun x ↦ (R x).val) = {x | Q x ∈ grassmannian ℝ E k}.piecewise Q
        (fun _ ↦ P₀.val) := by
      funext x
      by_cases hx : Q x ∈ grassmannian ℝ E k <;> simp [R, hx]
    rw [heq]
    exact hQ.piecewise hM measurable_const
  · filter_upwards [hQS, hS.ae_tendsto_euclideanHausdorffMeasure_inter_closedBall_div hSm]
      with x hx hdens hxS
    obtain ⟨U, hU, hQU, hcone⟩ := hx hxS
    have hmem : Q x ∈ grassmannian ℝ E k := hQU ▸ grassmannian.starProjection_mem hU
    exact ⟨U, by simpa [R, hmem] using hQU,
      ⟨hU, by rw [(hdens hxS).limsup_eq]; exact zero_lt_one, hcone⟩⟩

/-- A countably rectifiable set gives, on any open set, a plane-field varifold whose weight
is restricted Hausdorff measure and whose planes are approximate tangent planes a.e. -/
theorem exists_planeFieldVarifold {S : Set E} (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) [IsLocallyFiniteMeasure (μHE[k].restrict S)]
    (P₀ : grassmannian ℝ E k) (W : Opens E) :
    ∃ (P : E → grassmannian ℝ E k) (hP : Measurable P),
      weight (planeFieldVarifold ((μHE[k].restrict S).comap (Subtype.val : W → E))
        (P ∘ Subtype.val) (hP.comp measurable_subtypeVal).aemeasurable) =
          μHE[k].restrict (S ∩ W) ∧
      IsFiniteMeasureOnCompacts
        (planeFieldVarifold ((μHE[k].restrict S).comap (Subtype.val : W → E))
          (P ∘ Subtype.val) (hP.comp measurable_subtypeVal).aemeasurable) ∧
      ∀ᵐ x ∂μHE[k], x ∈ S → ∃ U : Submodule ℝ E,
        (P x).val = U.starProjection ∧ IsApproximateTangentPlane k S x U := by
  obtain ⟨P, hP, htan⟩ := hS.exists_measurable_approximate_tangent_planeField hSm P₀
  refine ⟨P, hP, ?_, isFiniteMeasureOnCompacts_planeFieldVarifold _
    (hP.comp measurable_subtypeVal).aemeasurable, htan⟩
  rw [weight_planeFieldVarifold]
  exact (map_comap_subtypeVal W.isOpen.measurableSet (μHE[k].restrict S)).trans
    (by rw [Measure.restrict_restrict W.isOpen.measurableSet, inter_comm])

end TauCeti.CountablyRectifiable
