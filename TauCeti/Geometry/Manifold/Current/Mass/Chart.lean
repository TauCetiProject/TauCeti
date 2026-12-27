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
The chart metrics are locally comparable with the norm of the model space, so a current whose
expressions in all preferred charts have locally finite mass for that norm has locally finite mass
(`TauCeti.Current.hasLocallyFiniteMass_of_forall_toChart`).
For locally finite mass, the coordinate measure is characterized by those dual masses on open
sets.

## References

* H. Federer, *Geometric Measure Theory*, §§4.1.5, 4.1.7.
* G. de Rham, *Variétés différentiables*, Chapter III.
-/

public noncomputable section

open Bundle Filter MeasureTheory Set TopologicalSpace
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
theorem chartComass_apply_test (φ : 𝓓(extChartTargetOpens I x, A))
    {z : E} (hz : z ∈ extChartTargetOpens I x) :
    chartComass (I := I) x z (φ z) =
      ‖TestForm.formEquiv (TestForm.chartExtendCLM x φ) ((extChartAt I x).symm z)‖ := by
  have hz' := mem_extChartTargetOpens.1 hz
  rw [chartComass_apply,
    TestForm.formEquiv_chartExtendCLM_apply_of_mem x φ ((extChartAt I x).map_target hz'),
    (extChartAt I x).right_inv hz']

/-- The dual local mass computed with the pulled-back metric agrees with native local mass
on the corresponding set in the chart source. -/
theorem localMassWithComass_toChart (T : Current I M k) {U : Set E}
    (hU : U ⊆ extChartTargetOpens I x) :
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
      · have hz := mem_extChartTargetOpens.2 ((extChartAt I x).map_source hy)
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
        (mem_extChartTargetOpens.1 (hU hz))
    obtain ⟨φ, rfl⟩ := TestForm.exists_chartExtendCLM_eq x (hs.trans hsrc)
    rw [TestForm.tsupport_chartExtendCLM] at hs
    rw [← toChart_apply x T]
    apply Distribution.enorm_le_localMassWithComass
    · intro z hz
      obtain ⟨w, hw, he⟩ := hs ⟨z, hz, rfl⟩
      have hw' := mem_extChartTargetOpens.1 (hU hw)
      have hz' := mem_extChartTargetOpens.1 (φ.tsupport_subset hz)
      exact ((extChartAt I x).symm.injOn hw' hz' he) ▸ hw
    · intro z hz
      rw [chartComass_apply_test x φ (hU hz)]
      exact hn _

/-- If the expression of a current in every preferred chart has locally finite mass for the norm of
the model space, the current has locally finite mass for any continuous Riemannian metric. -/
theorem hasLocallyFiniteMass_of_forall_toChart
    [IsContinuousRiemannianBundle E (fun y : M ↦ TangentSpace I y)] {T : Current I M k}
    (hT : ∀ x : M, Distribution.HasLocallyFiniteMass (Current.toChart x T)) :
    HasLocallyFiniteMass T := by
  -- It suffices to find near every point an open set of finite local mass.
  suffices hloc : ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ localMass T U ≠ ⊤ by
    refine hasLocallyFiniteMass_iff_localMass_ne_top.2 fun K hK ↦ ?_
    obtain ⟨U, -, hKU, hU⟩ : ∃ U : Set M, IsOpen U ∧ K ⊆ U ∧ localMass T U ≠ ⊤ := by
      refine hK.induction_on ⟨∅, isOpen_empty, Subset.rfl, by simp⟩ ?_ ?_ fun p _ ↦ ?_
      · exact fun s t hst ⟨U, hUo, htU, hU⟩ ↦ ⟨U, hUo, hst.trans htU, hU⟩
      · rintro s t ⟨U, hUo, hsU, hU⟩ ⟨V, hVo, htV, hV⟩
        exact ⟨U ∪ V, hUo.union hVo, union_subset_union hsU htV,
          ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hU, hV⟩) (localMass_union_le hUo hVo)⟩
      · obtain ⟨U, hUo, hpU, hU⟩ := hloc p
        exact ⟨U, mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hpU), U, hUo, Subset.rfl, hU⟩
    exact ne_top_of_le_ne_top hU (localMass_mono hKU)
  intro p
  obtain ⟨C, hC0, hC⟩ :=
    eventually_norm_symmL_trivializationAt_lt E (fun x : M ↦ TangentSpace I x) p
  -- `W` is a relatively compact neighbourhood of `p` in the chart on which the inverse
  -- trivialization of the tangent bundle is bounded by `C`.
  obtain ⟨O, hO, hOo, hpO⟩ := mem_nhds_iff.1 hC
  have hWo : IsOpen ((extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' O) :=
    (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hOo
  have hpW : extChartAt I p p ∈ (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' O :=
    ⟨mem_extChartAt_target p, by rwa [mem_preimage, extChartAt_to_inv]⟩
  obtain ⟨W, hW, hpW', hWO, hWc⟩ := exists_open_between_and_isCompact_closure
    (isCompact_singleton (x := extChartAt I p p)) hWo (singleton_subset_iff.2 hpW)
  have hWt : W ⊆ (extChartAt I p).target := fun z hz ↦ (hWO (subset_closure hz)).1
  refine ⟨(extChartAt I p).symm '' W, ?_, ⟨_, singleton_subset_iff.1 hpW', extChartAt_to_inv p⟩,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ((Distribution.hasLocallyFiniteMass_iff_localMass_ne_top
      (Current.toChart p T)).1 (hT p) _ hWc fun z hz ↦ mem_extChartTargetOpens.2 (hWO hz).1)
      (ENNReal.ofReal_ne_top (r := C ^ k))) (localMass_le_iff.2 fun s hs hn ↦ ?_)⟩
  · rw [(extChartAt I p).symm_image_eq_source_inter_preimage hWt]
    exact (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) hW
  obtain ⟨φ, rfl⟩ := TestForm.exists_chartExtendCLM_eq p
    (hs.trans (image_subset_iff.2 fun z hz ↦ (extChartAt I p).map_target (hWt hz)))
  have hφW : tsupport φ ⊆ W := fun z hz ↦ by
    rw [TestForm.tsupport_chartExtendCLM] at hs
    obtain ⟨w, hw, hwz⟩ := hs (mem_image_of_mem _ hz)
    rwa [← (extChartAt I p).symm.injOn (hWt hw)
      (mem_extChartTargetOpens.1 (φ.tsupport_subset hz)) hwz]
  rw [← toChart_apply]
  refine Distribution.enorm_apply_le_localMass_mul_of_forall_enorm_le _
    (hφW.trans subset_closure) fun z ↦ ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases hz : z ∈ W
  · -- The value of `φ` is the value of the test form composed with the inverse trivialization.
    have hq := (extChartAt I p).map_target (hWt hz)
    have hqc := hq
    rw [extChartAt_source] at hqc
    let q := (extChartAt I p).symm z
    let D : E →L[ℝ] TangentSpace I q :=
      (trivializationAt E (TangentSpace I : M → Type _) p).symmL ℝ q
    have hq' : ‖D‖ < C := hO (hWO (subset_closure hz)).2
    have hD (v : E) : ‖D v‖ ≤ C * ‖v‖ := D.le_of_opNorm_le hq'.le v
    have hval (v : Fin k → E) : φ z v = TestForm.formEquiv (TestForm.chartExtendCLM p φ) q
        fun i ↦ D (v i) := by
      rw [TestForm.formEquiv_chartExtendCLM_apply_of_mem p φ hq]
      have hz' : extChartAt I p q = z := (extChartAt I p).right_inv (hWt hz)
      refine (congrArg (fun w ↦ φ w v) hz').symm.trans (congrArg (φ (extChartAt I p q))
        (funext fun i ↦ ?_))
      rw [← TangentBundle.continuousLinearMapAt_trivializationAt hqc]
      exact (Trivialization.continuousLinearMapAt_symmL _
        (by rwa [TangentBundle.trivializationAt_baseSet]) (v i)).symm
    refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [hval]
    refine (ContinuousAlternatingMap.le_opNorm _ _).trans ?_
    calc ‖TestForm.formEquiv (TestForm.chartExtendCLM p φ) q‖ * ∏ i, ‖D (v i)‖
        ≤ 1 * ∏ i, (C * ‖v i‖) := by
          gcongr
          · exact hn q
          · exact hD _
      _ = C ^ k * ∏ i, ‖v i‖ := by simp [Finset.prod_mul_distrib]
  · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (hφW h), norm_zero]
    positivity

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The native mass measure read on the target of the preferred chart. -/
def chartMassMeasure (T : Current I M k) : Measure (extChartTargetOpens I x) :=
  T.massMeasure.comap (fun z : extChartTargetOpens I x ↦ (extChartAt I x).symm z)

instance (T : Current I M k) : (chartMassMeasure x T).Regular :=
  Measure.Regular.comap' T.massMeasure (isOpenEmbedding_extChartAt_symm x)

/-- The mass measure in coordinates evaluates a set by measuring its inverse-chart image. -/
theorem chartMassMeasure_apply (T : Current I M k) (U : Set (extChartTargetOpens I x)) :
    chartMassMeasure x T U = T.massMeasure ((extChartAt I x).symm '' (Subtype.val '' U)) := by
  rw [chartMassMeasure, (isOpenEmbedding_extChartAt_symm x).measurableEmbedding.comap_apply,
    image_image]

/-- On open sets the native mass measure in coordinates agrees with the dual local mass
of the coordinate current for the pulled-back metric. -/
theorem chartMassMeasure_apply_of_isOpen (T : Current I M k) (hT : T.HasLocallyFiniteMass)
    {U : Set (extChartTargetOpens I x)} (hU : IsOpen U) :
    chartMassMeasure x T U = Distribution.localMassWithComass (chartComass (I := I) x)
      (toChart x T) (Subtype.val '' U) := by
  have he := isOpenEmbedding_extChartAt_symm (I := I) x
  have hopen : IsOpen ((extChartAt I x).symm '' (Subtype.val '' U)) := by
    rw [image_image]
    exact he.isOpenMap _ hU
  rw [chartMassMeasure_apply, T.massMeasure_apply_of_isOpen hT hopen]
  exact (localMassWithComass_toChart x T (U := Subtype.val '' U)
    (Subtype.coe_image_subset _ _)).symm

/-- The dual masses of the coordinate current for the pulled-back metric determine its
Riemannian mass measure in coordinates. -/
theorem eq_chartMassMeasure_of_isOpen (T : Current I M k) (hT : T.HasLocallyFiniteMass)
    (ν : Measure (extChartTargetOpens I x))
    (hν : ∀ U : Set (extChartTargetOpens I x), IsOpen U →
      ν U = Distribution.localMassWithComass (chartComass (I := I) x)
        (toChart x T) (Subtype.val '' U)) :
    ν = chartMassMeasure x T := by
  have heq (U : Set (extChartTargetOpens I x)) (hU : IsOpen U) : ν U = chartMassMeasure x T U :=
    (hν U hU).trans (chartMassMeasure_apply_of_isOpen x T hT hU).symm
  have : LocallyCompactSpace (extChartTargetOpens I x) :=
    (extChartTargetOpens I x).isOpen.locallyCompactSpace
  have : IsLocallyFiniteMeasure ν :=
    ⟨fun z ↦ by
      obtain ⟨U, hz, hU, hfin⟩ := (chartMassMeasure x T).exists_isOpen_measure_lt_top z
      exact ⟨U, hU.mem_nhds hz, (heq U hU).trans_lt hfin⟩⟩
  exact Measure.OuterRegular.ext_isOpen heq

end Current

end TauCeti
