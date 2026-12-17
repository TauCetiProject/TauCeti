/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Measurable
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane
public import TauCeti.Geometry.MeasureTheory.Varifold.PlaneField

/-!
# Rectifiable varifolds from approximate tangent planes

For a rectifiable set, a measurable plane field can be chosen to be an approximate tangent plane
almost everywhere. The varifold of that field, its `TauCeti.graphPlan` over restricted Hausdorff
measure, has weight equal to restricted Hausdorff measure.

The plane-field and rectifiable-varifold constructions are adapted from Riccardo Brasca's
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/9345c162f51f890d33c595777a7136b9092dad5f/ForTauCeti/Geometry/MeasureTheory/Varifold/RectifiablePlane.lean).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §38.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal

namespace TauCeti.CountablyRectifiable

open Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ}

/-- A countably rectifiable set with locally finite Hausdorff measure has a measurable
Grassmannian-valued approximate tangent plane field. -/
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

/-- A countably rectifiable set gives, on any open set, the varifold of a plane field whose weight
is restricted Hausdorff measure and whose planes are approximate tangent planes a.e. -/
theorem exists_weight_graphPlan_eq {S : Set E} (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) [IsLocallyFiniteMeasure (μHE[k].restrict S)]
    (P₀ : grassmannian ℝ E k) (W : Opens E) :
    ∃ P : E → grassmannian ℝ E k, Measurable P ∧
      weight (graphPlan (P ∘ Subtype.val) ((μHE[k].restrict S).comap (Subtype.val : W → E))) =
        μHE[k].restrict (S ∩ W) ∧
      ∀ᵐ x ∂μHE[k], x ∈ S → ∃ U : Submodule ℝ E,
        (P x).val = U.starProjection ∧ IsApproximateTangentPlane k S x U := by
  obtain ⟨P, hP, htan⟩ := hS.exists_measurable_approximate_tangent_planeField hSm P₀
  refine ⟨P, hP, ?_, htan⟩
  rw [weight_graphPlan (hP.comp measurable_subtypeVal).aemeasurable]
  exact (map_comap_subtypeVal W.isOpen.measurableSet (μHE[k].restrict S)).trans
    (by rw [Measure.restrict_restrict W.isOpen.measurableSet, inter_comm])

end TauCeti.CountablyRectifiable
