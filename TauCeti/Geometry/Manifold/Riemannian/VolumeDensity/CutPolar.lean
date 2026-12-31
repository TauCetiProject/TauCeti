/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Domain
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Image.Bound
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Integration on a metric ball via nonterminal minimizing vectors

The exponential map takes the nonterminal minimizing vectors onto a full-measure subset
of the metric ball whenever each point admits a distance-realizing exponential vector. Applying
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

/-- The image of the nonterminal minimizing vectors agrees with the metric ball up to
Riemannian volume zero. -/
theorem image_riemannianExp_nonterminalMinimizingVectors_ae_eq_ball
    (hcover : ∀ q ∈ ball p R, ∃ v : TangentSpace I p,
      riemannianExp I M p v = q ∧ ‖v‖ = dist p q) :
    riemannianExp I M p '' nonterminalMinimizingVectors (I := I) p R
      =ᵐ[riemannianVolume I M] ball p R := by
  borelize (TangentSpace I p)
  let μ := (Module.finBasis ℝ (TangentSpace I p)).addHaar
  rw [← image_riemannianExp_minimizingVectors hcover]
  have hsub := nonterminalMinimizingVectors_subset_minimizingVectors (I := I) (p := p) (R := R)
  have hnull := μ.measure_minimizingVectors_sdiff_nonterminalMinimizingVectors_eq_zero (R := R)
  have hdiff : MDifferentiableOn 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p)
      (minimizingVectors (I := I) p R) :=
    ((contMDiffOn_riemannianExp p).mdifferentiableOn (by simp)).mono
      minimizingVectors_subset_expDomain
  exact (hdiff.hasLusinN (TauCeti.finrank_tangentSpace (I := I) p).le μ).image_ae_eq_image_of_subset
    hsub (ae_eq_set.mpr ⟨measure_mono_null (sdiff_eq_empty.mpr hsub).subset (measure_empty), hnull⟩)

variable [MeasurableSpace (TangentSpace I p)] [BorelSpace (TangentSpace I p)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι ℝ (TangentSpace I p))

/-- The Jacobian-weighted measure on the nonterminal minimizing vectors pushes forward to
Riemannian volume restricted to the ball. -/
theorem _root_.Module.Basis.map_withDensity_riemannianJacobian_nonterminalMinimizingVectors
    (hcover : ∀ q ∈ ball p R, ∃ v : TangentSpace I p,
      riemannianExp I M p v = q ∧ ‖v‖ = dist p q) :
    Measure.map (riemannianExp I M p)
      ((b.addHaar.restrict (nonterminalMinimizingVectors (I := I) p R)).withDensity
        (fun v ↦ ENNReal.ofReal (riemannianJacobian (I := I) b (riemannianExp I M p) v))) =
      (riemannianVolume I M).restrict (ball p R) := by
  rw [b.map_withDensity_riemannianJacobian_of_injOn (I := I)
    (TauCeti.finrank_tangentSpace (I := I) p)
    measurableSet_nonterminalMinimizingVectors injOn_riemannianExp_nonterminalMinimizingVectors
    (fun _ ↦ mdifferentiableAt_riemannianExp_of_mem_nonterminalMinimizingVectors)]
  exact Measure.restrict_congr_set
    (image_riemannianExp_nonterminalMinimizingVectors_ae_eq_ball hcover)

/-- Change of variables on a ball in terms of its nonterminal minimizing tangent vectors,
for nonnegative weights. -/
theorem _root_.Module.Basis.setLIntegral_ball_eq_setLIntegral_nonterminalMinimizingVectors
    (hcover : ∀ q ∈ ball p R, ∃ v : TangentSpace I p,
      riemannianExp I M p v = q ∧ ‖v‖ = dist p q) (φ : M → ℝ≥0∞) :
    ∫⁻ y in ball p R, φ y ∂riemannianVolume I M =
      ∫⁻ v in nonterminalMinimizingVectors (I := I) p R,
        ENNReal.ofReal (riemannianJacobian (I := I) b (riemannianExp I M p) v) *
          φ (riemannianExp I M p v) ∂b.addHaar := by
  rw [← setLIntegral_congr (image_riemannianExp_nonterminalMinimizingVectors_ae_eq_ball hcover)]
  exact b.setLIntegral_riemannianVolume_image_of_injOn (I := I)
    (TauCeti.finrank_tangentSpace (I := I) p)
    measurableSet_nonterminalMinimizingVectors injOn_riemannianExp_nonterminalMinimizingVectors
    (fun _ ↦ mdifferentiableAt_riemannianExp_of_mem_nonterminalMinimizingVectors) φ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Change of variables on a ball for normed-space valued weights. -/
theorem _root_.Module.Basis.setIntegral_ball_eq_setIntegral_nonterminalMinimizingVectors
    (hcover : ∀ q ∈ ball p R, ∃ v : TangentSpace I p,
      riemannianExp I M p v = q ∧ ‖v‖ = dist p q) (φ : M → F) :
    ∫ y in ball p R, φ y ∂riemannianVolume I M =
      ∫ v in nonterminalMinimizingVectors (I := I) p R,
        riemannianJacobian (I := I) b (riemannianExp I M p) v •
          φ (riemannianExp I M p v) ∂b.addHaar := by
  rw [← Measure.restrict_congr_set
    (image_riemannianExp_nonterminalMinimizingVectors_ae_eq_ball hcover)]
  exact b.setIntegral_riemannianVolume_image_of_injOn (I := I)
    (TauCeti.finrank_tangentSpace (I := I) p)
    measurableSet_nonterminalMinimizingVectors injOn_riemannianExp_nonterminalMinimizingVectors
    (fun _ ↦ mdifferentiableAt_riemannianExp_of_mem_nonterminalMinimizingVectors) φ

/-- Integrability on the ball is equivalent to integrability of the Jacobian-weighted pullback
on the nonterminal minimizing vectors. -/
theorem _root_.Module.Basis.integrableOn_ball_iff_integrableOn_nonterminalMinimizingVectors
    (hcover : ∀ q ∈ ball p R, ∃ v : TangentSpace I p,
      riemannianExp I M p v = q ∧ ‖v‖ = dist p q) (φ : M → F) :
    IntegrableOn φ (ball p R) (riemannianVolume I M) ↔
      IntegrableOn (fun v ↦ riemannianJacobian (I := I) b (riemannianExp I M p) v •
        φ (riemannianExp I M p v)) (nonterminalMinimizingVectors (I := I) p R) b.addHaar := by
  rw [IntegrableOn, ← Measure.restrict_congr_set
    (image_riemannianExp_nonterminalMinimizingVectors_ae_eq_ball hcover)]
  exact b.integrableOn_riemannianVolume_image_iff_of_injOn (I := I)
    (TauCeti.finrank_tangentSpace (I := I) p)
    measurableSet_nonterminalMinimizingVectors injOn_riemannianExp_nonterminalMinimizingVectors
    (fun _ ↦ mdifferentiableAt_riemannianExp_of_mem_nonterminalMinimizingVectors) φ

variable [Nontrivial (TangentSpace I p)]

/-- Polar integration over the capped cut times of the radial geodesics, for nonnegative
measurable weights, including those with infinite integral. -/
theorem _root_.Module.Basis.setLIntegral_ball_eq_lintegral_toSphere_lintegral_Ioo_rayCutTime
    (hcover : ∀ q ∈ ball p R, ∃ v : TangentSpace I p,
      riemannianExp I M p v = q ∧ ‖v‖ = dist p q) {φ : M → ℝ≥0∞}
    (hφ : Measurable ((ball p R).domRestrict φ)) :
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
    classical
    rw [← Set.piecewise_eq_indicator]
    apply measurable_of_restrict_of_restrict_compl hS
    · have hj := b.measurable_restrict_riemannianJacobian (I := I) hc
      have hcS : ContinuousOn (riemannianExp I M p) S :=
        fun v hv ↦ (hc v hv).continuousWithinAt
      have hmapped := hcS.domRestrict.measurable
      have hφ' := hφ.comp (hmapped.codRestrict fun x ↦
        mapsTo_riemannianExp_minimizingVectors
          (nonterminalMinimizingVectors_subset_minimizingVectors x.property))
      rw [domRestrict_piecewise]
      exact hj.ennreal_ofReal.mul hφ'
    · rw [domRestrict_piecewise_compl]
      exact measurable_const.comp measurable_subtypeVal
  rw [b.setLIntegral_ball_eq_setLIntegral_nonterminalMinimizingVectors hcover φ]
  exact setLIntegral_eq_lintegral_toSphere_lintegral_Ioo hS.nullMeasurableSet
    (fun u _ hr ↦ smul_mem_nonterminalMinimizingVectors_iff_lt_rayCutTime
      (norm_eq_of_mem_sphere u) hr) ((aemeasurable_indicator_iff hS).1 hf.aemeasurable)

/-- Polar integration over the capped cut times of the radial geodesics, for integrable
normed-space valued functions on a metric ball. -/
theorem _root_.Module.Basis.setIntegral_ball_eq_integral_toSphere_integral_Ioo_rayCutTime
    (hcover : ∀ q ∈ ball p R, ∃ v : TangentSpace I p,
      riemannianExp I M p v = q ∧ ‖v‖ = dist p q) {φ : M → F}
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
  have hf : IntegrableOn f S b.addHaar :=
    (b.integrableOn_ball_iff_integrableOn_nonterminalMinimizingVectors hcover φ).mp hφ
  rw [b.setIntegral_ball_eq_setIntegral_nonterminalMinimizingVectors hcover φ]
  exact setIntegral_eq_integral_toSphere_integral_Ioo hS
    (fun u _ hr ↦ smul_mem_nonterminalMinimizingVectors_iff_lt_rayCutTime
      (norm_eq_of_mem_sphere u) hr) hf

end TauCeti.Manifold
