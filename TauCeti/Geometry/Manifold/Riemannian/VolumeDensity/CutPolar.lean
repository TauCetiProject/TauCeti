/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MinimizingDomain
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Image.Bound
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Integration on a metric ball via nonterminal minimizing vectors

The exponential map takes the nonterminal minimizing vectors onto a full-measure subset
of the metric ball whenever it is defined on the tangent ball of the same radius. Applying
change of variables on this measurable, injective carrier gives a cut-truncated polar
integration formula, without assuming normality of the whole tangent ball.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Theorem 10.34.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Filter Manifold Metric Set MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  {p : M} {R : ℝ}
  [MeasurableSpace (TangentSpace I p)] [BorelSpace (TangentSpace I p)]

/-- The image of the nonterminal minimizing vectors agrees with the metric ball up to
Riemannian volume zero. -/
theorem ae_image_nonterminalMinimizingVectors_eq_ball
    (hR : ball (0 : TangentSpace I p) R ⊆ expDomain I M p)
    (μ : Measure (TangentSpace I p)) [μ.IsAddHaarMeasure] :
    riemannianExp I M p '' nonterminalMinimizingVectors (I := I) p R
      =ᵐ[riemannianVolume I M] ball p R := by
  rw [← image_minimizingVectors hR]
  have hsub := nonterminalMinimizingVectors_subset (I := I) (p := p) (R := R)
  have hnull := measure_minimizingVectors_sdiff_nonterminal (R := R) μ
  have hdiff : MDifferentiableOn 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
      (minimizingVectors (I := I) p R) :=
    ((contMDiffOn_riemannianExp p).mdifferentiableOn (by simp)).mono
      minimizingVectors_subset_expDomain
  apply (hdiff.hasLusinN (le_refl (Module.finrank ℝ E)) μ).image_ae_eq_image_of_subset hsub
  exact ae_eq_set.mpr ⟨measure_mono_null (sdiff_eq_empty.mpr hsub).subset (measure_empty), hnull⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ℝ (TangentSpace I p))

omit [MeasurableSpace M] [BorelSpace M] [LindelofSpace M] [MeasurableSpace (TangentSpace I p)]
  [BorelSpace (TangentSpace I p)] in
private theorem mdifferentiableAt_riemannianExp_of_mem_nonterminalMinimizingVectors
    {v : TangentSpace I p}
    (hv : v ∈ nonterminalMinimizingVectors (I := I) p R) :
    MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v :=
  ((contMDiffOn_riemannianExp p).contMDiffAt ((isOpen_expDomain p).mem_nhds
    (minimizingVectors_subset_expDomain
      (nonterminalMinimizingVectors_subset hv)))).mdifferentiableAt
    (by simp)

/-- The Jacobian-weighted measure on the nonterminal minimizing vectors pushes forward to
Riemannian volume restricted to the ball. -/
theorem map_withDensity_riemannianJacobian_nonterminalMinimizingVectors
    (hR : ball (0 : TangentSpace I p) R ⊆ expDomain I M p) :
    Measure.map (riemannianExp I M p)
      ((b.addHaar.restrict (nonterminalMinimizingVectors (I := I) p R)).withDensity
        (fun v ↦ ENNReal.ofReal (riemannianJacobian (I := I) b (riemannianExp I M p) v))) =
      (riemannianVolume I M).restrict (ball p R) := by
  rw [b.map_withDensity_riemannianJacobian_of_injOn (I := I) rfl
    measurableSet_nonterminalMinimizingVectors injOn_riemannianExp_nonterminalMinimizingVectors
    (fun _ ↦ mdifferentiableAt_riemannianExp_of_mem_nonterminalMinimizingVectors)]
  exact Measure.restrict_congr_set (ae_image_nonterminalMinimizingVectors_eq_ball hR b.addHaar)

/-- Change of variables on a ball in terms of its nonterminal minimizing tangent vectors,
for nonnegative weights. -/
theorem setLIntegral_ball_eq_nonterminalMinimizingVectors
    (hR : ball (0 : TangentSpace I p) R ⊆ expDomain I M p) (φ : M → ℝ≥0∞) :
    ∫⁻ y in ball p R, φ y ∂riemannianVolume I M =
      ∫⁻ v in nonterminalMinimizingVectors (I := I) p R,
        ENNReal.ofReal (riemannianJacobian (I := I) b (riemannianExp I M p) v) *
          φ (riemannianExp I M p v) ∂b.addHaar := by
  rw [← setLIntegral_congr (ae_image_nonterminalMinimizingVectors_eq_ball hR b.addHaar)]
  exact b.setLIntegral_riemannianVolume_image_of_injOn (I := I) rfl
    measurableSet_nonterminalMinimizingVectors injOn_riemannianExp_nonterminalMinimizingVectors
    (fun _ ↦ mdifferentiableAt_riemannianExp_of_mem_nonterminalMinimizingVectors) φ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Change of variables on a ball for normed-space valued weights. -/
theorem setIntegral_ball_eq_nonterminalMinimizingVectors
    (hR : ball (0 : TangentSpace I p) R ⊆ expDomain I M p) (φ : M → F) :
    ∫ y in ball p R, φ y ∂riemannianVolume I M =
      ∫ v in nonterminalMinimizingVectors (I := I) p R,
        riemannianJacobian (I := I) b (riemannianExp I M p) v •
          φ (riemannianExp I M p v) ∂b.addHaar := by
  rw [← Measure.restrict_congr_set (ae_image_nonterminalMinimizingVectors_eq_ball hR b.addHaar)]
  exact b.setIntegral_riemannianVolume_image_of_injOn (I := I) rfl
    measurableSet_nonterminalMinimizingVectors injOn_riemannianExp_nonterminalMinimizingVectors
    (fun _ ↦ mdifferentiableAt_riemannianExp_of_mem_nonterminalMinimizingVectors) φ

/-- Integrability on the ball is equivalent to integrability of the Jacobian-weighted pullback
on the nonterminal minimizing vectors. -/
theorem integrableOn_ball_iff_nonterminalMinimizingVectors
    (hR : ball (0 : TangentSpace I p) R ⊆ expDomain I M p) (φ : M → F) :
    IntegrableOn φ (ball p R) (riemannianVolume I M) ↔
      IntegrableOn (fun v ↦ riemannianJacobian (I := I) b (riemannianExp I M p) v •
        φ (riemannianExp I M p v)) (nonterminalMinimizingVectors (I := I) p R) b.addHaar := by
  rw [IntegrableOn, ← Measure.restrict_congr_set
    (ae_image_nonterminalMinimizingVectors_eq_ball hR b.addHaar)]
  exact b.integrableOn_riemannianVolume_image_iff_of_injOn (I := I) rfl
    measurableSet_nonterminalMinimizingVectors injOn_riemannianExp_nonterminalMinimizingVectors
    (fun _ ↦ mdifferentiableAt_riemannianExp_of_mem_nonterminalMinimizingVectors) φ

variable [Nontrivial (TangentSpace I p)]

/-- Polar integration over the capped cut times of the radial geodesics, for nonnegative
measurable weights, including those with infinite integral. -/
theorem setLIntegral_ball_eq_lintegral_toSphere_lintegral_Ioo_rayCutTime
    (hR : ball (0 : TangentSpace I p) R ⊆ expDomain I M p) {φ : M → ℝ≥0∞}
    (hφ : Measurable φ) :
    ∫⁻ y in ball p R, φ y ∂riemannianVolume I M =
      ∫⁻ u : sphere (0 : TangentSpace I p) 1,
        (∫⁻ r in Ioo 0 (rayCutTime (maximalGeodesic I M p (u : TangentSpace I p)) {p}
          (geodesicInterval I M p (u : TangentSpace I p)) R),
          ENNReal.ofReal (r ^ (Module.finrank ℝ (TangentSpace I p) - 1)) *
            (ENNReal.ofReal (riemannianJacobian (I := I) b (riemannianExp I M p)
              (r • (u : TangentSpace I p))) * φ (riemannianExp I M p (r • (u : TangentSpace I p)))))
          ∂b.addHaar.toSphere := by
  let S := nonterminalMinimizingVectors (I := I) p R
  let f (v : TangentSpace I p) :=
    ENNReal.ofReal (riemannianJacobian (I := I) b (riemannianExp I M p) v) *
      φ (riemannianExp I M p v)
  have hS : MeasurableSet S := measurableSet_nonterminalMinimizingVectors
  have hc (v) (hv : v ∈ S) : ContinuousAt (riemannianExp I M p) v :=
    (mdifferentiableAt_riemannianExp_of_mem_nonterminalMinimizingVectors hv).continuousAt
  have hf : Measurable (S.indicator f) := by
    apply measurable_of_restrict_of_restrict_compl hS
    · have hj := b.measurable_restrict_riemannianJacobian (I := I) hc
      have hφ' := hφ.comp ((show ContinuousOn (riemannianExp I M p) S from
        fun v hv ↦ (hc v hv).continuousWithinAt).domRestrict.measurable)
      have hm : Measurable (fun x : S ↦ f x) := hj.ennreal_ofReal.mul hφ'
      have he : S.domRestrict (S.indicator f) = fun x : S ↦ f x := by
        funext x
        exact indicator_of_mem x.property f
      rwa [he]
    · have he : (Sᶜ : Set (TangentSpace I p)).domRestrict (S.indicator f) =
          fun _ ↦ 0 := by
        funext x
        exact indicator_of_notMem x.property f
      rw [he]
      exact measurable_const
  rw [setLIntegral_ball_eq_nonterminalMinimizingVectors b hR φ, ← lintegral_indicator hS,
    lintegral_eq_lintegral_toSphere_lintegral_Ioi hf]
  apply lintegral_congr
  intro u
  let τ := rayCutTime (maximalGeodesic I M p (u : TangentSpace I p)) {p}
    (geodesicInterval I M p (u : TangentSpace I p)) R
  rw [← show Ioo 0 τ ∩ Ioi 0 = Ioo 0 τ from inter_eq_left.mpr fun _ h ↦ h.1,
    ← setLIntegral_indicator measurableSet_Ioo]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have he : r • (u : TangentSpace I p) ∈ S ↔ r ∈ Ioo 0 τ :=
    (smul_mem_nonterminalMinimizingVectors_iff_lt_rayCutTime (norm_eq_of_mem_sphere u) hr).trans
      ⟨fun h ↦ ⟨hr, h⟩, And.right⟩
  by_cases h : r ∈ Ioo 0 τ
  · simp [indicator_of_mem h, indicator_of_mem (he.mpr h), f]
  · simp [indicator_of_notMem h, indicator_of_notMem (he.not.mpr h)]

/-- Polar integration over the capped cut times of the radial geodesics, for integrable
normed-space valued functions on a metric ball. -/
theorem setIntegral_ball_eq_integral_toSphere_integral_Ioo_rayCutTime
    (hR : ball (0 : TangentSpace I p) R ⊆ expDomain I M p) {φ : M → F}
    (hφ : IntegrableOn φ (ball p R) (riemannianVolume I M)) :
    ∫ y in ball p R, φ y ∂riemannianVolume I M =
      ∫ u : sphere (0 : TangentSpace I p) 1,
        (∫ r in Ioo 0 (rayCutTime (maximalGeodesic I M p (u : TangentSpace I p)) {p}
          (geodesicInterval I M p (u : TangentSpace I p)) R),
          r ^ (Module.finrank ℝ (TangentSpace I p) - 1) •
            (riemannianJacobian (I := I) b (riemannianExp I M p) (r • (u : TangentSpace I p)) •
              φ (riemannianExp I M p (r • (u : TangentSpace I p))))) ∂b.addHaar.toSphere := by
  let S := nonterminalMinimizingVectors (I := I) p R
  let f (v : TangentSpace I p) :=
    riemannianJacobian (I := I) b (riemannianExp I M p) v • φ (riemannianExp I M p v)
  have hS : MeasurableSet S := measurableSet_nonterminalMinimizingVectors
  have hf : Integrable (S.indicator f) b.addHaar := (integrable_indicator_iff hS).mpr
    ((integrableOn_ball_iff_nonterminalMinimizingVectors b hR φ).mp hφ)
  rw [setIntegral_ball_eq_nonterminalMinimizingVectors b hR φ, ← integral_indicator hS,
    integral_eq_integral_toSphere_integral_Ioi _ hf]
  apply integral_congr_ae
  filter_upwards [] with u
  let τ := rayCutTime (maximalGeodesic I M p (u : TangentSpace I p)) {p}
    (geodesicInterval I M p (u : TangentSpace I p)) R
  rw [← show Ioi 0 ∩ Ioo 0 τ = Ioo 0 τ from inter_eq_right.mpr fun _ h ↦ h.1,
    ← setIntegral_indicator measurableSet_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have he : r • (u : TangentSpace I p) ∈ S ↔ r ∈ Ioo 0 τ :=
    (smul_mem_nonterminalMinimizingVectors_iff_lt_rayCutTime (norm_eq_of_mem_sphere u) hr).trans
      ⟨fun h ↦ ⟨hr, h⟩, And.right⟩
  by_cases h : r ∈ Ioo 0 τ
  · simp [indicator_of_mem h, indicator_of_mem (he.mpr h), f]
  · simp [indicator_of_notMem h, indicator_of_notMem (he.not.mpr h)]

end TauCeti.Manifold
