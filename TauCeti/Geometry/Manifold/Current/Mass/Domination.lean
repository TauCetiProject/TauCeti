/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Current.Measure
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.Current.SmulLeft
import TauCeti.MeasureTheory.Measure.LevelSetCover

/-!
# Domination of a current by its mass measure

Let `T` be a current of locally finite mass on a σ-compact Hausdorff manifold with a continuous
Riemannian metric, and let `‖T‖` be its mass measure (`TauCeti.Current.massMeasure`). Then
`|T s| ≤ ∫ ‖s x‖ d‖T‖(x)` for every test form `s`, where `‖s x‖` is the comass of the form of `s`
at `x`. So `T` is bounded for the `L¹(‖T‖)` seminorm of the comass, which is what makes its polar
density exist.

The comass of `s` is continuous since the metric is. The support of `s` is covered by finitely many
open sets on which the comass is at most a constant, the sum of these constants times the measures
of the sets being close to the integral, and `T` is evaluated along a subordinate partition of
unity. For a discontinuous metric the inequality can fail.

## Main results

* `TauCeti.TestForm.integrable_norm_formEquiv`: the comass of a test form is integrable for every
  measure which is finite on compact sets.
* `TauCeti.Current.eNorm_apply_le_sum_localMass_mul`: a test form whose support is covered by
  finitely many open sets `V j`, with comass at most `c j` on `V j`, satisfies
  `|T s| ≤ ∑ j, localMass T (V j) * c j`.
* `TauCeti.Current.eNorm_apply_le_lintegral_massMeasure`: the domination
  `|T s| ≤ ∫ ‖s x‖ d‖T‖(x)`.
* `TauCeti.Current.abs_apply_le_integral_massMeasure`: the same inequality with a Bochner integral.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7.
-/

public section

open Bundle MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {k : ℕ}

namespace TestForm

variable [MeasurableSpace M] [BorelSpace M]

/-- The extended comass of a test form is measurable. -/
theorem measurable_eNorm_formEquiv (s : TestForm I M k) : Measurable fun x ↦ ‖formEquiv s x‖ₑ := by
  have h : (fun x ↦ ‖formEquiv s x‖ₑ) = fun x ↦ ENNReal.ofReal ‖formEquiv s x‖ :=
    funext fun x ↦ (ofReal_norm (formEquiv s x)).symm
  rw [h]
  exact s.continuous_norm_formEquiv.measurable.ennreal_ofReal

/-- The comass of a test form is integrable with respect to every measure which is finite on compact
sets. -/
theorem integrable_norm_formEquiv [R1Space M] (s : TestForm I M k) (μ : Measure M)
    [IsFiniteMeasureOnCompacts μ] : Integrable (fun x ↦ ‖formEquiv s x‖) μ :=
  s.continuous_norm_formEquiv.integrable_of_hasCompactSupport s.hasCompactSupport_norm_formEquiv

end TestForm

namespace Current

variable [T2Space M] [SigmaCompactSpace M] {T : Current I M k}

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **Localization of the mass bound.** If the support of a test form `s` is covered by finitely
many open sets `V j` on which its comass is at most `c j`, then
`|T s| ≤ ∑ j, localMass T (V j) * c j`. The local masses may be infinite, and the metric need not be
continuous. This is the counterpart for currents on a manifold of
`Distribution.enorm_apply_le_sum_localMass_mul`. -/
theorem eNorm_apply_le_sum_localMass_mul (s : TestForm I M k) {ι : Type*} [Fintype ι]
    {V : ι → Set M} {c : ι → ℝ≥0} (hV : ∀ j, IsOpen (V j)) (hsV : closure {x | s x ≠ 0} ⊆ ⋃ j, V j)
    (hc : ∀ j, ∀ x ∈ V j, ‖TestForm.formEquiv s x‖ ≤ c j) :
    ‖T s‖ₑ ≤ ∑ j, T.localMass (V j) * c j := by
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_closure V hV hsV
  have hsum : ∑ j, BundleTest.smulLeftCLM (χ j) s = s :=
    BundleTest.sum_smulLeftCLM_eq_self _ fun x hx ↦ by
      rw [← finsum_eq_sum_of_fintype]
      exact χ.sum_eq_one hx
  calc ‖T s‖ₑ = ‖∑ j, T (BundleTest.smulLeftCLM (χ j) s)‖ₑ := by rw [← map_sum, hsum]
    _ ≤ ∑ j, ‖T (BundleTest.smulLeftCLM (χ j) s)‖ₑ := eNorm_sum_le _ _
    _ ≤ ∑ j, T.localMass (V j) * c j := Finset.sum_le_sum fun j _ ↦ by
        refine eNorm_apply_le_localMass_mul ((BundleTest.tsupport_smulLeftCLM_subset _ _).trans
          (inter_subset_left.trans (hχ j))) fun x ↦ ?_
        rw [TestForm.norm_formEquiv_smulLeftCLM, abs_of_nonneg (χ.nonneg j x)]
        by_cases hx : x ∈ V j
        · exact (mul_le_of_le_one_left (norm_nonneg (TestForm.formEquiv s x))
            (χ.le_one j x)).trans (hc j x hx)
        · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχ j h), zero_mul]
          exact (c j).coe_nonneg

variable [MeasurableSpace M] [BorelSpace M]

/-- **Domination by the mass measure.** For a current `T` of locally finite mass on a σ-compact
Hausdorff manifold with a continuous Riemannian metric, `|T s| ≤ ∫ ‖s x‖ d‖T‖(x)` for
every test form `s`. -/
theorem eNorm_apply_le_lintegral_massMeasure (hT : T.HasLocallyFiniteMass) (s : TestForm I M k) :
    ‖T s‖ₑ ≤ ∫⁻ x, ‖TestForm.formEquiv s x‖ₑ ∂T.massMeasure := by
  have hg : Continuous fun x ↦ ‖TestForm.formEquiv s x‖₊ :=
    NNReal.isEmbedding_coe.continuous_iff.2 s.continuous_norm_formEquiv
  simp only [eNorm_eq_nnNorm (TestForm.formEquiv s _)]
  refine (T.massMeasure.le_setLIntegral_of_forall_isOpen_cover hg s.isCompact_tsupport
    fun N V c hV hsV hc ↦ ?_).trans (setLIntegral_le_lintegral _ _)
  simp only [T.massMeasure_apply_of_isOpen hT (hV _)]
  exact eNorm_apply_le_sum_localMass_mul s hV hsV fun j x hx ↦ NNReal.coe_le_coe.2 (hc j x hx)

/-- **Domination by the mass measure**, with a Bochner integral. -/
theorem abs_apply_le_integral_massMeasure (hT : T.HasLocallyFiniteMass) (s : TestForm I M k) :
    |T s| ≤ ∫ x, ‖TestForm.formEquiv s x‖ ∂T.massMeasure := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (.of_forall fun x ↦ norm_nonneg (TestForm.formEquiv s x))
    s.continuous_norm_formEquiv.aestronglyMeasurable, ← Real.norm_eq_abs, ← toReal_eNorm]
  have hfin := (s.integrable_norm_formEquiv T.massMeasure).lintegral_lt_top
  refine ENNReal.toReal_mono hfin.ne ((eNorm_apply_le_lintegral_massMeasure hT s).trans_eq ?_)
  exact lintegral_congr fun x ↦ (ofReal_norm (TestForm.formEquiv s x)).symm

end Current

end TauCeti
