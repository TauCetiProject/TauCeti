/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Measurable
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.PlaneField
public import TauCeti.Geometry.MeasureTheory.Varifold.PlaneField

/-!
# Measurable tangent plane fields of rectifiable sets

For a rectifiable set with locally finite Hausdorff measure, a measurable Grassmannian-valued plane
field can be chosen to be an approximate tangent plane almost everywhere
(`TauCeti.CountablyRectifiable.exists_measurable_approximate_tangent_planeField`). Without local
finiteness, every countably `k`-rectifiable null-measurable set still has a measurable tangent plane
field in the sense of `TauCeti.IsTangentPlaneField`
(`TauCeti.CountablyRectifiable.exists_measurable_isTangentPlaneField`). These fields are the planes
of rectifiable varifolds.

The plane-field and rectifiable-varifold constructions are adapted from Riccardo Brasca's
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory/blob/9345c162f51f890d33c595777a7136b9092dad5f/ForTauCeti/Geometry/MeasureTheory/Varifold/RectifiablePlane.lean).

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §11, §15 and §38.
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

/-- Every countably `k`-rectifiable null-measurable set has a measurable tangent plane field with
values in the Grassmannian. The point `P₀` only witnesses that the Grassmannian is nonempty. -/
theorem exists_measurable_isTangentPlaneField {S : Set E}
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k])
    (P₀ : grassmannian ℝ E k) :
    ∃ P : E → grassmannian ℝ E k, Measurable P ∧
      IsTangentPlaneField k S fun x ↦ (P x : E →L[ℝ] E).range := by
  obtain ⟨C, hCm, hCU, hCd, hC⟩ := hS.exists_iUnion_finite
  have hSC (n : ℕ) : NullMeasurableSet (S ∩ C n) μHE[k] := hSm.inter (hCm n).nullMeasurableSet
  have hfin (n : ℕ) : IsFiniteMeasure (μHE[k].restrict (S ∩ C n)) :=
    isFiniteMeasure_restrict.2 (hC n)
  -- On each piece of finite measure use the approximate tangent planes of the piece.
  choose Q hQm hQ using fun n ↦
    (hS.mono inter_subset_left).exists_measurable_approximate_tangent_planeField (hSC n) P₀
  have hQt (n : ℕ) : IsTangentPlaneField k (S ∩ C n) fun x ↦ (Q n x : E →L[ℝ] E).range := by
    refine isTangentPlaneField_of_ae_isApproximateTangentPlane (hS.mono inter_subset_left) ?_
    filter_upwards [hQ n] with x hx hxS
    obtain ⟨U, hU, hUt⟩ := hx hxS
    rwa [hU, Submodule.range_starProjection]
  obtain ⟨P, hPm, hP⟩ := exists_measurable_piecewise C hCm Q hQm fun i j hij x hx ↦
    absurd hx.2 (disjoint_left.1 (hCd hij) hx.1)
  refine ⟨P, hPm, ?_⟩
  have hSU : S = ⋃ n, S ∩ C n := by rw [← inter_iUnion, hCU, inter_univ]
  rw [hSU, isTangentPlaneField_iUnion_iff (fun n ↦ hS.mono inter_subset_left) hSC]
  exact fun n ↦ (hQt n).congr (.of_forall fun x hx ↦ by simp only [hP n hx.2])

end TauCeti.CountablyRectifiable
