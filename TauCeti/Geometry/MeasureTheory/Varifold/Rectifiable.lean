/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Measurable
public import TauCeti.Geometry.MeasureTheory.Varifold.Euclidean
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Euclidean varifolds from measurable plane fields

The image of a position measure under `x ↦ (x, P x)` is the varifold of a measurable plane field.
For a rectifiable set, the plane field can be chosen to be an approximate tangent plane almost
everywhere, and the weight is the set's restricted Hausdorff measure.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §38.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti
open scoped ENNReal

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {k : ℕ} {W : Opens E}

/-- The varifold of a plane field is the graph measure of `x ↦ (x, P x)`. -/
def planeFieldVarifold (μ : Measure W) (P : W → grassmannian ℝ E k) :
    Measure (W × grassmannian ℝ E k) := μ.map fun x ↦ (x, P x)

/-- The weight of a measurable plane field's varifold is its position measure, viewed on `E`. -/
@[simp]
theorem weight_planeFieldVarifold (μ : Measure W) {P : W → grassmannian ℝ E k}
    (hP : Measurable P) : weight (planeFieldVarifold μ P) = μ.map Subtype.val := by
  have hpair : Measurable (fun x : W ↦ (x, P x)) := measurable_id.prodMk hP
  have hπ : Measurable (fun p : W × grassmannian ℝ E k ↦ (p.1 : E)) :=
    measurable_subtypeVal.comp measurable_fst
  rw [weight_def, planeFieldVarifold, Measure.map_map hπ hpair]
  rfl

/-- Plane fields that agree almost everywhere give the same graph measure. -/
theorem planeFieldVarifold_congr {μ : Measure W} {P Q : W → grassmannian ℝ E k}
    (hPQ : P =ᵐ[μ] Q) : planeFieldVarifold μ P = planeFieldVarifold μ Q := by
  apply Measure.map_congr
  filter_upwards [hPQ] with x hx
  simp [hx]

variable [BorelSpace E]

/-- The varifold of a measurable plane field over a measure finite on compact sets is finite on
compact sets. -/
theorem isFiniteMeasureOnCompacts_planeFieldVarifold (μ : Measure W)
    [IsFiniteMeasureOnCompacts μ] {P : W → grassmannian ℝ E k} (hP : Measurable P) :
    IsFiniteMeasureOnCompacts (planeFieldVarifold μ P) := by
  refine ⟨fun K hK ↦ ?_⟩
  have hpair : Measurable (fun x : W ↦ (x, P x)) := measurable_id.prodMk hP
  rw [planeFieldVarifold, Measure.map_apply hpair hK.measurableSet]
  have hsub : (fun x : W ↦ (x, P x)) ⁻¹' K ⊆ Prod.fst '' K :=
    fun x hx ↦ ⟨(x, P x), hx, rfl⟩
  exact (measure_mono hsub).trans_lt (hK.image continuous_fst).measure_lt_top

/-- A countably rectifiable set with locally finite Hausdorff measure has a measurable
Grassmannian-valued approximate tangent plane field. A fixed plane fills its exceptional set. -/
theorem exists_measurable_approximate_tangent_planeField {S : Set E}
    (hS : CountablyRectifiable k S) (hSm : NullMeasurableSet S μHE[k])
    [IsLocallyFiniteMeasure (μHE[k].restrict S)] (P₀ : grassmannian ℝ E k) :
    ∃ P : E → grassmannian ℝ E k, Measurable P ∧
      ∀ᵐ x ∂μHE[k], x ∈ S → ∃ U : Submodule ℝ E, Module.finrank ℝ U = k ∧
        (P x).val = U.starProjection ∧ DensityZeroOutsideCones k S x U := by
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
  · filter_upwards [hQS] with x hx hxS
    obtain ⟨U, hU, hQU, hcone⟩ := hx hxS
    have hmem : Q x ∈ grassmannian ℝ E k := hQU ▸ grassmannian.starProjection_mem hU
    exact ⟨U, hU, by simpa [R, hmem] using hQU, hcone⟩

/-- A countably rectifiable set has a varifold whose weight is its restricted Hausdorff measure
and whose planes agree almost everywhere with the approximate tangent planes. -/
theorem exists_rectifiableVarifold {S : Set E} (hS : CountablyRectifiable k S)
    (hSm : NullMeasurableSet S μHE[k]) [IsLocallyFiniteMeasure (μHE[k].restrict S)]
    (P₀ : grassmannian ℝ E k) :
    ∃ (P : E → grassmannian ℝ E k) (V : Measure ((⊤ : Opens E) × grassmannian ℝ E k)),
      Measurable P ∧
      V = planeFieldVarifold
        ((μHE[k].restrict S).map fun x ↦ ⟨x, Opens.mem_top x⟩) (P ∘ Subtype.val) ∧
      weight V = μHE[k].restrict S ∧ IsFiniteMeasureOnCompacts V ∧
      ∀ᵐ x ∂μHE[k], x ∈ S → ∃ U : Submodule ℝ E, Module.finrank ℝ U = k ∧
        (P x).val = U.starProjection ∧ DensityZeroOutsideCones k S x U := by
  obtain ⟨R, hR, hcone⟩ := exists_measurable_approximate_tangent_planeField hS hSm P₀
  let μ := μHE[k].restrict S
  let e : E ≃ₜ (⊤ : Opens E) := (Homeomorph.Set.univ E).symm
  let ν := μ.map e
  let P : (⊤ : Opens E) → grassmannian ℝ E k := R ∘ Subtype.val
  have hP : Measurable P := hR.comp measurable_subtypeVal
  let V := planeFieldVarifold ν P
  have hν : ν.map Subtype.val = μ := by
    change (μ.map e).map Subtype.val = μ
    rw [Measure.map_map measurable_subtypeVal e.continuous.measurable]
    exact Measure.map_id
  have : IsFiniteMeasureOnCompacts ν := Measure.IsFiniteMeasureOnCompacts.map μ e
  exact ⟨R, V, hR, rfl, (weight_planeFieldVarifold ν hP).trans hν,
    isFiniteMeasureOnCompacts_planeFieldVarifold ν hP, hcone⟩

end Euclidean
