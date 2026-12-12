/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Basic
public import TauCeti.Geometry.Manifold.Current.ChartPullback
public import TauCeti.Geometry.Manifold.Current.Measure

/-!
# Riemannian mass in a current chart

The coordinate current is obtained by pulling back Euclidean tests through a preferred
extended chart and extending them by zero. The dual mass with the comass of the
pulled-back Riemannian metric agrees with the native current mass on the chart source.
For locally finite mass, the coordinate measure is characterized by those dual masses on open
sets.

## References

* H. Federer, *Geometric Measure Theory*, §§4.1.5, 4.1.7.
* G. de Rham, *Variétés différentiables*, Chapter III.
-/

public noncomputable section

open Bundle MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ}

local notation "A" => (E [⋀^Fin k]→L[ℝ] ℝ)

namespace Current

variable [T2Space M] (x : M)

variable [RiemannianBundle (fun y : M ↦ TangentSpace I y)]

omit [T2Space M] [I.Boundaryless] in
/-- Comass in chart coordinates for the pulled-back Riemannian metric. At a point of the chart
target the coordinate covector is pulled back by the derivative of the chart to the original
tangent fibre, where its operator norm is computed with the Riemannian tangent norm. -/
def chartComass (z : E) : Seminorm ℝ A :=
  let y := (extChartAt I x).symm z
  (normSeminorm ℝ (TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)).comp
    (ContinuousAlternatingMap.compContinuousLinearMapCLM
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y)).toLinearMap

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless] in
/-- The coordinate comass is computed using the native Riemannian norm on the tangent fibre. -/
theorem chartComass_apply (z : E) (α : A) :
    chartComass (I := I) x z α =
      ‖α.compContinuousLinearMap
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) ((extChartAt I x).symm z))‖ := by
  rfl

/-- The chart comass of a Euclidean test is the native comass of its pullback. -/
theorem chartComass_apply_test (φ : 𝓓(currentChartTarget I x, A))
    {z : E} (hz : z ∈ currentChartTarget I x) :
    chartComass (I := I) x z (φ z) =
      ‖TestForm.formEquiv (TestForm.chartExtendCLM x φ) ((extChartAt I x).symm z)‖ := by
  have hz' : z ∈ (extChartAt I x).target := by
    simpa only [← SetLike.mem_coe, coe_currentChartTarget] using hz
  rw [chartComass_apply,
    TestForm.formEquiv_chartExtendCLM_apply_of_mem x φ ((extChartAt I x).map_target hz'),
    (extChartAt I x).right_inv hz']

/-- The dual local mass computed with the pulled-back metric agrees with native local mass
on the corresponding set in the chart source. -/
theorem localMassWithComass_toChart (T : Current I M k) {U : Set E}
    (hU : U ⊆ currentChartTarget I x) :
    Distribution.localMassWithComass (chartComass (I := I) x) (toChart x T) U =
      T.localMass ((extChartAt I x).symm '' U) := by
  apply le_antisymm
  · refine Distribution.localMassWithComass_le_iff.2 fun φ hφ hn ↦ ?_
    rw [toChart_apply]
    apply eNorm_apply_le_localMass
    · rw [TestForm.tsupport_chartExtendCLM]
      exact image_mono hφ
    · intro y
      by_cases hy : y ∈ (extChartAt I x).source
      · have hz : extChartAt I x y ∈ currentChartTarget I x := by
          simpa only [← SetLike.mem_coe, coe_currentChartTarget] using
            (extChartAt I x).map_source hy
        rw [← (extChartAt I x).left_inv hy, ← chartComass_apply_test x φ hz]
        by_cases hu : extChartAt I x y ∈ U
        · exact hn _ hu
        · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hu (hφ h)), map_zero]
          exact zero_le_one
      · have hzero := TestForm.formEquiv_chartExtendCLM_apply_of_notMem x φ hy
        exact (congrArg norm hzero).trans_le
          ((norm_zero (E := TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)).le.trans zero_le_one)
  · refine localMass_le_iff.2 fun s hs hn ↦ ?_
    have hsrc : (extChartAt I x).symm '' U ⊆ (extChartAt I x).source :=
      image_subset_iff.2 fun _ hz ↦ (extChartAt I x).map_target
        (by simpa only [← SetLike.mem_coe, coe_currentChartTarget] using hU hz)
    obtain ⟨φ, rfl⟩ := TestForm.exists_chartExtendCLM_eq x (hs.trans hsrc)
    rw [TestForm.tsupport_chartExtendCLM] at hs
    rw [← toChart_apply x T]
    apply Distribution.enorm_le_localMassWithComass
    · intro z hz
      obtain ⟨w, hw, he⟩ := hs ⟨z, hz, rfl⟩
      have hw' : w ∈ (extChartAt I x).target := by
        simpa only [← SetLike.mem_coe, coe_currentChartTarget] using hU hw
      have hz' : z ∈ (extChartAt I x).target := by
        simpa only [← SetLike.mem_coe, coe_currentChartTarget] using φ.tsupport_subset hz
      exact ((extChartAt I x).symm.injOn hw' hz' he) ▸ hw
    · intro z hz
      rw [chartComass_apply_test x φ (hU hz)]
      exact hn _

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The native mass measure read on the target of the preferred chart. -/
def chartMassMeasure (T : Current I M k) : Measure (currentChartTarget I x) :=
  T.massMeasure.comap (fun z : currentChartTarget I x ↦ (extChartAt I x).symm z)

instance (T : Current I M k) : (chartMassMeasure x T).Regular :=
  Measure.Regular.comap' T.massMeasure (isOpenEmbedding_currentChartSymm x)

/-- The mass measure in coordinates evaluates a set by measuring its inverse-chart image. -/
theorem chartMassMeasure_apply (T : Current I M k) (U : Set (currentChartTarget I x)) :
    chartMassMeasure x T U = T.massMeasure ((extChartAt I x).symm '' (Subtype.val '' U)) := by
  rw [chartMassMeasure, (isOpenEmbedding_currentChartSymm x).measurableEmbedding.comap_apply,
    image_image]

/-- On open sets the native mass measure in coordinates agrees with the dual local mass
of the coordinate current for the pulled-back metric. -/
theorem chartMassMeasure_apply_of_isOpen (T : Current I M k) (hT : T.HasLocallyFiniteMass)
    {U : Set (currentChartTarget I x)} (hU : IsOpen U) :
    chartMassMeasure x T U = Distribution.localMassWithComass (chartComass (I := I) x)
      (toChart x T) (Subtype.val '' U) := by
  have he := isOpenEmbedding_currentChartSymm (I := I) x
  have hopen : IsOpen ((extChartAt I x).symm '' (Subtype.val '' U)) := by
    rw [image_image]
    exact he.isOpenMap _ hU
  rw [chartMassMeasure_apply, T.massMeasure_apply_of_isOpen hT hopen]
  exact (localMassWithComass_toChart x T (U := Subtype.val '' U)
    (Subtype.coe_image_subset _ _)).symm

/-- The dual masses of the coordinate current for the pulled-back metric determine its
Riemannian mass measure in coordinates. -/
theorem eq_chartMassMeasure_of_isOpen (T : Current I M k) (hT : T.HasLocallyFiniteMass)
    (ν : Measure (currentChartTarget I x))
    (hν : ∀ U : Set (currentChartTarget I x), IsOpen U →
      ν U = Distribution.localMassWithComass (chartComass (I := I) x)
        (toChart x T) (Subtype.val '' U)) :
    ν = chartMassMeasure x T := by
  have heq (U : Set (currentChartTarget I x)) (hU : IsOpen U) : ν U = chartMassMeasure x T U :=
    (hν U hU).trans (chartMassMeasure_apply_of_isOpen x T hT hU).symm
  have : LocallyCompactSpace (currentChartTarget I x) :=
    (currentChartTarget I x).isOpen.locallyCompactSpace
  have : IsLocallyFiniteMeasure ν :=
    ⟨fun z ↦ by
      obtain ⟨U, hz, hU, hfin⟩ := (chartMassMeasure x T).exists_isOpen_measure_lt_top z
      exact ⟨U, hU.mem_nhds hz, (heq U hU).trans_lt hfin⟩⟩
  exact Measure.OuterRegular.ext_isOpen heq

end Current

end TauCeti
