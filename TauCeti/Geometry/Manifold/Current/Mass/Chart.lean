/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.Mass.Basic
public import TauCeti.Geometry.Manifold.Current.ChartPullback
public import TauCeti.Geometry.Manifold.Current.Measure
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity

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
local notation "V" => (fun y : M ↦ TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ)
local notation "frame" => trivializationAt A V

private def currentChart (x : M) : OpenPartialHomeomorph M E where
  toPartialEquiv := extChartAt I x
  continuousOn_toFun := continuousOn_extChartAt x
  continuousOn_invFun := continuousOn_extChartAt_symm x
  open_source := isOpen_extChartAt_source x
  open_target := isOpen_extChartAt_target x

omit [FiniteDimensional ℝ E] in
private theorem contMDiffOn_currentChart (x : M) :
    ContMDiffOn I 𝓘(ℝ, E) ∞ (currentChart (I := I) x) (currentChart (I := I) x).source := by
  change ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I x) (extChartAt I x).source
  rw [extChartAt_source]
  exact contMDiffOn_extChartAt

/-- The open target of the preferred extended chart at a point of a boundaryless manifold. -/
def currentChartTarget (I : ModelWithCorners ℝ E H) [I.Boundaryless] (x : M) : Opens E :=
  ⟨(extChartAt I x).target, isOpen_extChartAt_target x⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The open chart target has the same underlying set as the preferred extended chart. -/
@[simp] theorem coe_currentChartTarget (x : M) :
    (currentChartTarget I x : Set E) = (extChartAt I x).target := by
  rfl

namespace TestForm

variable [T2Space M] (x : M)

omit [FiniteDimensional ℝ E] [T2Space M] in
private theorem currentChart_source_subset_frame (x : M) :
    (currentChart (I := I) x).source ⊆ (frame x).baseSet := by
  change (extChartAt I x).source ⊆ (frame x).baseSet
  rw [extChartAt_source, FiberBundle.trivializationAt_continuousAlternatingMap_baseSet,
    TangentBundle.trivializationAt_baseSet]
  simp

private def chartExtendFormCLM :
    𝓓(currentChartTarget I x, A) →L[ℝ] BundleTest I A V :=
  (frame x).chartTestCLM (currentChart x)
    (contMDiffOn_currentChart x)
    (currentChart_source_subset_frame x)

/-- Pull back a Euclidean test form on the chart target and extend by zero. -/
def chartExtendCLM : 𝓓(currentChartTarget I x, A) →L[ℝ] TestForm I M k :=
  formEquiv.symm.toContinuousLinearMap.comp (chartExtendFormCLM x)

private theorem formEquiv_chartExtendCLM (φ : 𝓓(currentChartTarget I x, A)) :
    formEquiv (chartExtendCLM x φ) = chartExtendFormCLM x φ :=
  ContinuousLinearEquiv.apply_symm_apply _ _

/-- On the chart source, the extended form is the usual derivative pullback. -/
theorem formEquiv_chartExtendCLM_apply_of_mem (φ : 𝓓(currentChartTarget I x, A))
    {y : M} (hy : y ∈ (extChartAt I x).source) :
    formEquiv (chartExtendCLM x φ) y =
      (φ (extChartAt I x y)).compContinuousLinearMap
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) y) := by
  have hy' : y ∈ (currentChart (I := I) x).source := hy
  have hyf := currentChart_source_subset_frame (k := k) x hy'
  rw [formEquiv_chartExtendCLM]
  refine ((frame x).chartTestCLM_apply_of_mem (currentChart x) (contMDiffOn_currentChart x)
    (currentChart_source_subset_frame x) φ hy').trans ?_
  rw [Trivialization.symmL_apply (R := ℝ) _ hyf]
  change (frame x).symm y (φ (extChartAt I x y)) = _
  rw [FiberBundle.trivializationAt_continuousAlternatingMap]
  have hb : y ∈ (trivializationAt E (TangentSpace I : M → Type _) x).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  change (Pretrivialization.continuousAlternatingMap ℝ (Fin k)
    (trivializationAt E (TangentSpace I : M → Type _) x)
    (trivializationAt ℝ (fun _ : M ↦ ℝ) x)).symm y (φ (extChartAt I x y)) = _
  rw [Pretrivialization.continuousAlternatingMap_symm_apply' ⟨hb, by simp⟩,
    TangentBundle.continuousLinearMapAt_trivializationAt
      (by simpa only [extChartAt_source] using hy)]
  simp [Trivial.fiberBundle_trivializationAt']

/-- The extension is zero off the chart source. -/
theorem formEquiv_chartExtendCLM_apply_of_notMem (φ : 𝓓(currentChartTarget I x, A))
    {y : M} (hy : y ∉ (extChartAt I x).source) : formEquiv (chartExtendCLM x φ) y = 0 := by
  rw [formEquiv_chartExtendCLM]
  exact (frame x).chartTestCLM_apply_of_notMem (currentChart x) (contMDiffOn_currentChart x)
    (currentChart_source_subset_frame x) φ hy

/-- Closed support of a chart test extends exactly through the inverse chart. -/
theorem tsupport_chartExtendCLM (φ : 𝓓(currentChartTarget I x, A)) :
    closure {y | chartExtendCLM x φ y ≠ 0} = (extChartAt I x).symm '' tsupport φ := by
  calc
    _ = closure {y | formEquiv (chartExtendCLM x φ) y ≠ 0} := by
      exact congrArg closure (Set.ext fun _ ↦ not_congr formEquiv_apply_eq_zero_iff.symm)
    _ = (extChartAt I x).symm '' tsupport φ := by
      rw [formEquiv_chartExtendCLM, ← ContMDiffSection.tsupport_def]
      have hv := (frame x).val_symm_chartTestCLM (currentChart x) (contMDiffOn_currentChart x)
        (currentChart_source_subset_frame x) φ
      change ((BundleTest.ofCompactlySupported I A V).symm (chartExtendFormCLM x φ)).val = _ at hv
      have ht := (frame x).tsupport_chartTestSection (n := ⊤) (currentChart x)
        (contMDiffOn_currentChart x) (currentChart_source_subset_frame x) φ
      exact (congrArg ContMDiffSection.tsupport hv).trans ht

/-- Every manifold test supported in the chart source is the extension of a Euclidean test. -/
theorem exists_chartExtendCLM_eq {s : TestForm I M k}
    (hs : closure {y | s y ≠ 0} ⊆ (extChartAt I x).source) :
    ∃ φ : 𝓓(currentChartTarget I x, A), chartExtendCLM x φ = s := by
  have hsf : closure {y | formEquiv s y ≠ 0} ⊆ (currentChart (I := I) x).source := by
    rw [show {y | formEquiv s y ≠ 0} = {y | s y ≠ 0} from
      Set.ext fun _ ↦ not_congr formEquiv_apply_eq_zero_iff]
    exact hs
  obtain ⟨φ, hφ⟩ := (frame x).exists_chartTestCLM_eq_of_tsupport_subset
    (c := currentChart x)
    (contMDiffOn_currentChart x)
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x) (currentChart_source_subset_frame x) hsf
  exact ⟨φ, formEquiv.injective ((formEquiv_chartExtendCLM x φ).trans hφ)⟩

/-- Reading an extended Euclidean test back in the same chart multiplies it by the cutoff. -/
theorem chartPullbackCLM_chartExtendCLM_apply_of_mem
    (ψ : C^∞⟮I, M; ℝ⟯) (L : Compacts E)
    (hL : (L : Set E) ⊆ (extChartAt I x).target)
    (hψ : MapsTo (extChartAt I x) (tsupport ψ) L)
    (φ : 𝓓(currentChartTarget I x, A)) {z : E} (hz : z ∈ (extChartAt I x).target) :
    chartPullbackCLM x ψ L hL hψ (chartExtendCLM x φ) z =
      ψ ((extChartAt I x).symm z) • φ z := by
  rw [chartPullbackCLM_apply_of_mem _ _ _ _ _ _ hz,
    RoughForm.inChartAt_eq_trivializationAt _ _ hz]
  simp only [formEquiv_chartExtendCLM]
  have hy : (extChartAt I x).symm z ∈ (currentChart (I := I) x).source :=
    (extChartAt I x).map_target hz
  have hyf := currentChart_source_subset_frame (k := k) x hy
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := ℝ) _ hyf]
  have h := (frame x).chartTestCLM_apply_of_mem (currentChart x) (contMDiffOn_currentChart x)
    (currentChart_source_subset_frame x) φ hy
  change chartExtendFormCLM x φ ((extChartAt I x).symm z) =
    (frame x).symmL ℝ _ (φ (extChartAt I x ((extChartAt I x).symm z))) at h
  rw [h, Trivialization.continuousLinearMapAt_symmL _ hyf, (extChartAt I x).right_inv hz]

end TestForm

namespace Current

variable [T2Space M] (x : M)

/-- The distributional current in the coordinates of the preferred extended chart. -/
def toChart (T : Current I M k) : 𝓓(currentChartTarget I x, A) →L[ℝ] ℝ :=
  (T : TestForm I M k →L[ℝ] ℝ).comp (TestForm.chartExtendCLM x)

/-- The coordinate current acts on a test by evaluating its pullback extended by zero. -/
@[simp] theorem toChart_apply (T : Current I M k) (φ : 𝓓(currentChartTarget I x, A)) :
    toChart x T φ = T (TestForm.chartExtendCLM x φ) := by
  rw [toChart]
  rfl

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
  rw [chartComass_apply,
    TestForm.formEquiv_chartExtendCLM_apply_of_mem x φ ((extChartAt I x).map_target hz),
    (extChartAt I x).right_inv hz]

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
      · have hz := (extChartAt I x).map_source hy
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
      image_subset_iff.2 fun _ hz ↦ (extChartAt I x).map_target (hU hz)
    obtain ⟨φ, rfl⟩ := TestForm.exists_chartExtendCLM_eq x (hs.trans hsrc)
    rw [TestForm.tsupport_chartExtendCLM] at hs
    rw [← toChart_apply x T]
    apply Distribution.enorm_le_localMassWithComass
    · intro z hz
      obtain ⟨w, hw, he⟩ := hs ⟨z, hz, rfl⟩
      exact ((extChartAt I x).symm.injOn (hU hw) (φ.tsupport_subset hz) he) ▸ hw
    · intro z hz
      rw [chartComass_apply_test x φ (hU hz)]
      exact hn _

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
  [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
private theorem isOpenEmbedding_currentChartSymm :
    Topology.IsOpenEmbedding (fun z : currentChartTarget I x ↦ (extChartAt I x).symm z) :=
  (currentChart (I := I) x).symm.isOpenEmbedding_restrict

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
