/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.IntegerRectifiable
public import TauCeti.Analysis.Distribution.Rectifiable.Restriction
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The current of an oriented affine plane

An orthonormal frame determines the orientation of its affine span, with multiplicity one.
The mass measure is Euclidean Hausdorff measure restricted to the plane in the open domain.
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace TauCeti
open scoped Distributions ENNReal

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {k : ℕ} {n : ℕ∞}

/-- The oriented multiplicity-one affine plane current through `a` with orthonormal frame `u`.
The frame fixes both its direction and orientation. -/
def affinePlaneCurrent (Ω : Opens E) (a : E) (u : Fin k → E) :
    𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  frameCurrent ((range fun v : Submodule.span ℝ (range u) ↦ a + (v : E)).indicator 1)
    (fun _ ↦ u)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem isometry_add_coe_span_range (a : E) (u : Fin k → E) :
    Isometry (fun v : Submodule.span ℝ (range u) ↦ a + (v : E)) :=
  (isometry_add_left a).comp isometry_subtypeVal

private theorem restrict_affinePlane_eq_map {u : Fin k → E} (hu : Orthonormal ℝ u) (a : E) :
    μHE[k].restrict (range fun v : Submodule.span ℝ (range u) ↦ a + (v : E)) =
      (volume : Measure (Submodule.span ℝ (range u))).map
        (fun v : Submodule.span ℝ (range u) ↦ a + (v : E)) := by
  let U := Submodule.span ℝ (range u)
  have hdim : Module.finrank ℝ U = k := by
    simpa using finrank_span_eq_card hu.linearIndependent
  rw [← (isometry_add_coe_span_range a u).map_euclideanHausdorffMeasure]
  have hm : (μHE[k] : Measure U) = volume :=
    (congrArg (fun d ↦ (μHE[d] : Measure U)) hdim.symm).trans
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := U))
  exact congrArg (Measure.map (fun v : U ↦ a + (v : E))) hm

private theorem locallyIntegrableOn_affinePlane_indicator {u : Fin k → E}
    (hu : Orthonormal ℝ u) (a : E) :
    LocallyIntegrableOn
      ((range fun v : Submodule.span ℝ (range u) ↦ a + (v : E)).indicator (1 : E → ℝ))
      Ω μHE[k] := by
  let P := range fun v : Submodule.span ℝ (range u) ↦ a + (v : E)
  have he := (isometry_add_coe_span_range a u).isClosedEmbedding
  have hP : MeasurableSet P := he.isClosed_range.measurableSet
  have : IsFiniteMeasureOnCompacts (μHE[k].restrict P) := by
    rw [restrict_affinePlane_eq_map hu a]
    exact Measure.isFiniteMeasureOnCompacts_map_of_isProperMap _ he.isProperMap
  apply LocallyIntegrable.locallyIntegrableOn
  intro x
  obtain ⟨s, hs, hi⟩ := (locallyIntegrable_const
    (μ := μHE[k].restrict P) (1 : ℝ)) x
  refine ⟨s, hs, ?_⟩
  rw [IntegrableOn, integrable_indicator_iff hP, IntegrableOn, Measure.restrict_comm hP]
  exact hi

/-- The affine plane current with an orthonormal orienting frame is integer-rectifiable. -/
theorem isIntegerRectifiable_affinePlaneCurrent {u : Fin k → E} (hu : Orthonormal ℝ u) (a : E) :
    IsIntegerRectifiable (affinePlaneCurrent (n := n) Ω a u) := by
  let P := range fun v : Submodule.span ℝ (range u) ↦ a + (v : E)
  let θ := P.indicator (1 : E → ℤ)
  have hP : MeasurableSet P :=
    (isometry_add_coe_span_range a u).isClosedEmbedding.isClosed_range.measurableSet
  have hθreal : (fun x ↦ (θ x : ℝ)) = P.indicator 1 := by
    funext x
    by_cases hx : x ∈ P <;> simp [θ, hx]
  change IsIntegerRectifiable (frameCurrent (P.indicator 1) (fun _ ↦ u) : 𝓓^{n}(Ω,
    E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ)
  rw [← hθreal]
  refine isIntegerRectifiable_frameCurrent_of_sub_mem_span hu a
    (measurable_const.indicator hP) ?_ ?_
  · rw [hθreal]
    exact locallyIntegrableOn_affinePlane_indicator hu a
  · intro x hx
    have hxP : x ∈ P := mem_of_indicator_ne_zero hx
    obtain ⟨v, rfl⟩ := hxP
    simp

/-- The mass of a multiplicity-one affine plane current is Hausdorff measure on its plane. -/
theorem massMeasure_affinePlaneCurrent {u : Fin k → E} (hu : Orthonormal ℝ u) (a : E) :
    massMeasure (affinePlaneCurrent (n := n) Ω a u) =
      (μHE[k].restrict (range fun v : Submodule.span ℝ (range u) ↦ a + (v : E))).comap
        ((↑) : Ω → E) := by
  rw [affinePlaneCurrent, massMeasure_frameCurrent (locallyIntegrableOn_affinePlane_indicator hu a)
    measurable_const (fun _ _ ↦ hu)]
  congr 1
  let P := range fun v : Submodule.span ℝ (range u) ↦ a + (v : E)
  have hP : MeasurableSet P :=
    (isometry_add_coe_span_range a u).isClosedEmbedding.isClosed_range.measurableSet
  rw [← withDensity_indicator_one hP]
  apply congrArg (μHE[k] : Measure E).withDensity
  change (fun x ↦ ‖P.indicator (1 : E → ℝ) x‖ₑ) = P.indicator 1
  funext x
  by_cases hx : x ∈ P <;> simp [hx]

/-- The oriented affine plane current integrates a test form on its constant frame
against Hausdorff measure on the affine plane. -/
theorem affinePlaneCurrent_apply {u : Fin k → E} (hu : Orthonormal ℝ u) (a : E)
    (ω : 𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] ℝ)) :
    affinePlaneCurrent Ω a u ω =
      ∫ x in range (fun v : Submodule.span ℝ (range u) ↦ a + (v : E)), ω x u ∂μHE[k] := by
  let P := range fun v : Submodule.span ℝ (range u) ↦ a + (v : E)
  have hP : MeasurableSet P :=
    (isometry_add_coe_span_range a u).isClosedEmbedding.isClosed_range.measurableSet
  exact frameCurrent_indicator_one_apply hP (locallyIntegrableOn_affinePlane_indicator hu a)
    measurable_const (fun _ _ ↦ hu) ω

/-- The mass of a measurable set in the open domain is the volume of its preimage under the
affine parametrization, restricted to the domain. -/
theorem massMeasure_affinePlaneCurrent_preimage {u : Fin k → E} (hu : Orthonormal ℝ u)
    (a : E) {s : Set E} (hs : MeasurableSet s) :
    massMeasure (affinePlaneCurrent (n := n) Ω a u) ((fun x : Ω ↦ (x : E)) ⁻¹' s) =
      volume ((fun v : Submodule.span ℝ (range u) ↦ a + (v : E)) ⁻¹' (s ∩ Ω)) := by
  let P := range fun v : Submodule.span ℝ (range u) ↦ a + (v : E)
  let μ : Measure E := μHE[k].restrict P
  have h := (MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet).comap_preimage μ s
  rw [Subtype.range_coe] at h
  calc
    _ = μ (s ∩ Ω) := (massMeasure_affinePlaneCurrent hu a ▸ h)
    _ = _ := by
      rw [show μ = _ from restrict_affinePlane_eq_map hu a,
        Measure.map_apply (isometry_add_coe_span_range a u).continuous.measurable
          (hs.inter Ω.isOpen.measurableSet)]


end Distribution
