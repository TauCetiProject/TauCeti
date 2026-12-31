/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Rectifiable.Integer.Basic
public import TauCeti.Analysis.Distribution.Rectifiable.Restriction
import Mathlib.Topology.Algebra.AffineSubspace
import TauCeti.Analysis.InnerProductSpace.AlternatingForm
import TauCeti.Analysis.Normed.Group.Submodule
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.LinearAlgebra.LinearIndependent.Basic

/-!
# The current of an oriented affine plane

The current is carried by the plane through `a` with direction the span of the orthonormal
frame `u`. This frame orients the plane with multiplicity one. The mass measure is Euclidean
Hausdorff measure restricted to the plane in the open domain. The test form `planeCalibrationTest`
pairs a cutoff times the exterior product of `u` with the exterior product of the test vectors.
The plane attains equality in its own calibration (`affinePlaneCurrent_planeCalibrationTest`).
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace TauCeti exteriorPower
open scoped Distributions ENNReal InnerProductSpace

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {Ω : Opens E} {k : ℕ} {n : ℕ∞}

/-- The oriented multiplicity-one affine plane current through `a` with orthonormal frame `u`.
The frame fixes both its direction and orientation. -/
def affinePlaneCurrent (Ω : Opens E) (a : E) (u : Fin k → E) :
    𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
  frameCurrent ((AffineSubspace.mk' a (Submodule.span ℝ (range u)) : Set E).indicator 1)
    (fun _ ↦ u)

/-- The affine plane current with an orthonormal orienting frame is integer-rectifiable. -/
theorem isIntegerRectifiable_affinePlaneCurrent {u : Fin k → E} (hu : Orthonormal ℝ u) (a : E) :
    IsIntegerRectifiable (affinePlaneCurrent (n := n) Ω a u) := by
  let P := AffineSubspace.mk' a (Submodule.span ℝ (range u))
  let θ := (P : Set E).indicator (1 : E → ℤ)
  have hP := P.isClosed_of_finiteDimensional.measurableSet
  have hθreal : (fun x ↦ (θ x : ℝ)) = (P : Set E).indicator 1 := by
    funext x
    by_cases hx : x ∈ P <;> simp [θ, hx]
  unfold affinePlaneCurrent
  rw [← hθreal]
  refine isIntegerRectifiable_frameCurrent_of_sub_mem_span hu a
    (measurable_const.indicator hP) ?_ ?_
  · rw [hθreal]
    exact (Submodule.locallyIntegrable_indicator_mk' _ a
      hu.linearIndependent.finrank_span_range_fin).locallyIntegrableOn _
  · intro x hx
    have hxP : x ∈ P := mem_of_indicator_ne_zero hx
    exact AffineSubspace.mem_mk'.mp hxP

/-- The mass of a multiplicity-one affine plane current is Hausdorff measure on its plane. -/
theorem massMeasure_affinePlaneCurrent {u : Fin k → E} (hu : Orthonormal ℝ u) (a : E) :
    massMeasure (affinePlaneCurrent (n := n) Ω a u) =
      (μHE[k].restrict (AffineSubspace.mk' a (Submodule.span ℝ (range u)) : Set E)).comap
        ((↑) : Ω → E) := by
  have hint :=
    Submodule.locallyIntegrable_indicator_mk' _ a hu.linearIndependent.finrank_span_range_fin
  rw [affinePlaneCurrent, massMeasure_frameCurrent (hint.locallyIntegrableOn _)
    measurable_const (fun _ _ ↦ hu)]
  congr 1
  let P := AffineSubspace.mk' a (Submodule.span ℝ (range u))
  have hP := P.isClosed_of_finiteDimensional.measurableSet
  rw [← withDensity_indicator_one hP]
  apply congrArg (μHE[k] : Measure E).withDensity
  -- The local name P identifies the common carrier; no measure rewriting remains here.
  change (fun x ↦ ‖(P : Set E).indicator (1 : E → ℝ) x‖ₑ) = (P : Set E).indicator 1
  funext x
  by_cases hx : x ∈ P <;> simp [hx]

/-- The affine plane current integrates a test form on its constant frame against Hausdorff measure
on the affine plane, whether the frame is orthonormal or not. -/
theorem affinePlaneCurrent_apply (u : Fin k → E) (a : E) (ω : 𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] ℝ)) :
    affinePlaneCurrent Ω a u ω =
      ∫ x in (AffineSubspace.mk' a (Submodule.span ℝ (range u)) : Set E), ω x u ∂μHE[k] := by
  let P := AffineSubspace.mk' a (Submodule.span ℝ (range u))
  -- A dependent frame has zero exterior product, so the density is always locally integrable.
  have hd : LocallyIntegrable (frameDensity ((P : Set E).indicator 1) fun _ ↦ u) μHE[k] :=
    fun x ↦ by
      by_cases hu : LinearIndependent ℝ u
      · obtain ⟨s, hs, hi⟩ := Submodule.locallyIntegrable_indicator_mk' _ a
          hu.finrank_span_range_fin x
        exact ⟨s, hs, (Integrable.smul_const hi _).congr
          (ae_of_all _ fun y ↦ (frameDensity_apply _ _ y).symm)⟩
      · have h0 : ιMulti ℝ k u = 0 := not_ne_iff.mp (mt (ιMulti_ne_zero_iff u).mp hu)
        exact ⟨univ, Filter.univ_mem, (integrable_zero _ _ _).congr
          (ae_of_all _ fun y ↦ by simp [frameDensity_apply, h0])⟩
  rw [affinePlaneCurrent, frameCurrent_def, TestFunction.integralAgainstBilinCLM_eq_integral
    (hd.locallyIntegrableOn _),
    ← integral_indicator P.isClosed_of_finiteDimensional.measurableSet]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ P <;> simp [P, hx]

/-- The mass of a set in the open domain, measurable or not, is the volume of its preimage under
the affine parametrization, restricted to the domain. -/
theorem massMeasure_affinePlaneCurrent_preimage {u : Fin k → E} (hu : Orthonormal ℝ u)
    (a : E) (s : Set E) :
    massMeasure (affinePlaneCurrent (n := n) Ω a u) ((fun x : Ω ↦ (x : E)) ⁻¹' s) =
      volume ((fun v : Submodule.span ℝ (range u) ↦ a + (v : E)) ⁻¹' (s ∩ Ω)) := by
  let P := AffineSubspace.mk' a (Submodule.span ℝ (range u))
  let μ : Measure E := μHE[k].restrict (P : Set E)
  have h := (MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet).comap_preimage μ s
  rw [Subtype.range_coe] at h
  calc
    _ = μ (s ∩ Ω) := (massMeasure_affinePlaneCurrent hu a ▸ h)
    _ = _ := by
      have hmap := (Submodule.span ℝ (range u)).euclideanHausdorffMeasure_restrict_mk'_eq_map a
      rw [hu.linearIndependent.finrank_span_range_fin] at hmap
      dsimp only [μ, P]
      rw [hmap, ((Submodule.span ℝ
        (range u)).isometry_add_coe a).isClosedEmbedding.measurableEmbedding.map_apply]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The constant form of a plane oriented by the frame `u`, multiplied by a scalar test
function. -/
def planeCalibrationTest (u : Fin k → E) (χ : 𝓓^{n}(Ω, ℝ)) :
    𝓓^{n}(Ω, E [⋀^Fin k]→L[ℝ] ℝ) :=
  TestFunction.postcompCLM
    (ContinuousLinearMap.toSpanSingleton ℝ (alternatingFormEquiv E k (ιMulti ℝ k u))) χ

omit [MeasurableSpace E] [BorelSpace E] in
/-- The calibration evaluates a frame by its oriented exterior-product overlap. -/
@[simp]
theorem planeCalibrationTest_apply (u v : Fin k → E) (χ : 𝓓^{n}(Ω, ℝ)) (x : E) :
    planeCalibrationTest u χ x v = χ x * ⟪ιMulti ℝ k u, ιMulti ℝ k v⟫_ℝ := by
  simp [planeCalibrationTest, TestFunction.postcompCLM_apply, alternatingFormEquiv_apply]

/-- A multiplicity-one affine plane attains equality in its own calibration: evaluated on the
calibration of its orienting frame with cutoff `χ`, the plane current returns the integral of `χ`
against its mass measure. -/
theorem affinePlaneCurrent_planeCalibrationTest {u : Fin k → E} (hu : Orthonormal ℝ u)
    (a : E) (χ : 𝓓^{n}(Ω, ℝ)) :
    affinePlaneCurrent Ω a u (planeCalibrationTest u χ) =
      ∫ x : Ω, χ x ∂massMeasure (affinePlaneCurrent (n := n) Ω a u) := by
  let P := (AffineSubspace.mk' a (Submodule.span ℝ (range u)) : Set E)
  rw [massMeasure_affinePlaneCurrent hu a]
  calc
    _ = ∫ x in P, χ x ∂μHE[k] := by
      rw [affinePlaneCurrent_apply u a]
      simp [P, hu.norm_ιMulti]
    _ = ∫ x in (Ω : Set E), χ x ∂(μHE[k].restrict P) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E))
        fun _ hx ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hx (χ.tsupport_subset h))).symm
    _ = _ := (integral_subtype_comap Ω.isOpen.measurableSet χ).symm

end Distribution
