/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Einstein
public import TauCeti.Geometry.RicciFlow.ShrinkingCylinder.Einstein
import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.Cylinder
import TauCeti.Geometry.RicciFlow.ReducedGeometry.Volume.TimeTranslation
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar.Family
import TauCeti.Geometry.Sphere.Connected

/-!
# Reduced volume of the shrinking round cylinder

The round cylinder's spherical metric is the round Einstein flow with translated
time. Its normalized reduced volume equals the normalized reduced volume of the
spherical factor at the translated terminal time. The backward limit is the
round sphere's normalized Einstein volume, independent of the basepoint and the
regular terminal time.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)] {T τ : ℝ}

local notation "gRound" => ContMDiffRiemannianMetric.ofLE (m := ∞)
  (sphereRoundMetric (E := E) (n := n)) le_top
local notation "c" => ((n : ℝ) - 1)

private theorem roundEinstein_pos (hn : 2 ≤ n) : 0 < (n : ℝ) - 1 := by
  have h : (1 : ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn
  exact sub_pos.mpr h

variable [FiniteDimensional ℝ E]

private theorem reducedVolume_roundEinsteinCylinder (hn : 2 ≤ n)
    (p : sphere (0 : E) 1) (x : ℝ) :
    reducedVolume ((𝓡 n).prod 𝓘(ℝ)) (fun t ↦ ((gRound).einsteinFlow c t).cylinder)
        {t | 2 * c * t < 1} T (p, x) τ =
      reducedVolume (𝓡 n) ((gRound).einsteinFlow c) {t | 2 * c * t < 1} T p τ := by
  by_cases hT : 2 * c * T < 1
  swap
  · by_cases hτ : 0 < τ
    · have hs : ¬ Icc (T - τ) T ⊆ {t | 2 * c * t < 1} :=
        fun hs ↦ hT (hs ⟨sub_le_self _ hτ.le, le_rfl⟩)
      rw [reducedVolume_eq_zero_of_not_subset hs, reducedVolume_eq_zero_of_not_subset hs]
    · rw [reducedVolume_eq_zero_of_nonpos (le_of_not_gt hτ),
        reducedVolume_eq_zero_of_nonpos (le_of_not_gt hτ)]
  let _ : EMetricSpace (sphere (0 : E) 1) := .ofRiemannianMetric (𝓡 n) _
  have hc := roundEinstein_pos hn
  have hslab : Icc (T - τ) T ⊆ {t | 2 * c * t < 1} := fun _ ht ↦
    (mul_le_mul_of_nonneg_left ht.2 (by positivity)).trans_lt hT
  have hs := isRicciFlowOn_einsteinFlow_sphereRoundMetric (F := E) (n := n)
  have hs' := hs.isSmoothMetricFamilyOn.mono hslab
  have href (q : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) q) :
      (gRound).inner q v v = ‖v‖ ^ 2 := by
    rw [ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner_self]
  have hm := measurable_exp_neg_reducedDistance_einsteinFlow (p := p) (τ := τ)
    href ricciTensor_sphereRoundMetric_ofLE hc hT
  have hm' : Measurable (fun q : WithMetric ((gRound).einsteinFlow c (T - τ)) ↦
      EReal.exp (-reducedDistance (𝓡 n) ((gRound).einsteinFlow c) {t | 2 * c * t < 1}
        T p q.ofWithMetric τ)) := by
    have he : Measurable (fun q : WithMetric ((gRound).einsteinFlow c (T - τ)) ↦
        WithMetric.toWithMetric gRound q.ofWithMetric) :=
      (WithMetric.continuous_toWithMetric.comp WithMetric.continuous_ofWithMetric).measurable
    simpa only [Function.comp_def, WithMetric.ofWithMetric_toWithMetric] using
      hm.comp he
  simp_rw [ContMDiffRiemannianMetric.cylinder_eq_prodTangentSpace]
  refine reducedVolume_prodTangentSpace_euclidean (R := 0) x
    hs'.isContinuousMetricFamilyOn (continuousOn_scalarCurvature_Icc _ hs') ?_ hm'.aemeasurable
  intro t ht q
  rw [scalarCurvature_einsteinFlow_sphereRoundMetric (hslab ht) q]
  exact div_nonneg (mul_nonneg (by positivity) hc.le) (sub_nonneg.mpr (hslab ht).le)

/-- The shrinking cylinder and its spherical factor have the same normalized reduced volume
at terminal times `T` and `T + ((2 * c)⁻¹ - 1)`, respectively, where `c = n - 1`. -/
theorem reducedVolume_shrinkingCylinderMetric (hn : 2 ≤ n)
    (p : sphere (0 : E) 1 × ℝ) :
    reducedVolume ((𝓡 n).prod 𝓘(ℝ)) (shrinkingCylinderMetric (E := E) hn) (Iio 1) T p τ =
      reducedVolume (𝓡 n) ((gRound).einsteinFlow c) {t | 2 * c * t < 1}
        (T + ((2 * c)⁻¹ - 1)) p.1 τ := by
  obtain ⟨x, y⟩ := p
  have hc := roundEinstein_pos hn
  have hdomain : (fun t : ℝ ↦ t + ((2 * c)⁻¹ - 1)) ⁻¹' {t | 2 * c * t < 1} = Iio 1 :=
    Set.ext (einsteinFlow_shiftedTime_lt_one_iff hc)
  rw [reducedVolume_congr (h := fun t ↦ ((gRound).einsteinFlow c
    (t + ((2 * c)⁻¹ - 1))).cylinder) (fun t _ ↦
      shrinkingCylinderMetric_eq_einsteinFlow_cylinder hn t), ← hdomain,
    reducedVolume_comp_add_const_preimage (g := fun t ↦ ((gRound).einsteinFlow c t).cylinder)]
  exact reducedVolume_roundEinsteinCylinder hn x y

/-- Before extinction, the backward limit of normalized reduced volume is independent of the
basepoint and terminal time. It equals the unit sphere volume multiplied by
`(c / (2πe))^(n/2)`, where `c = n - 1`. -/
theorem tendsto_reducedVolume_shrinkingCylinderMetric_atTop (hn : 2 ≤ n) (hT : T < 1)
    (p : sphere (0 : E) 1 × ℝ) :
    Tendsto (fun τ ↦ reducedVolume ((𝓡 n).prod 𝓘(ℝ)) (shrinkingCylinderMetric (E := E) hn)
      (Iio 1) T p τ) atTop
      (𝓝 (ENNReal.ofReal ((c / (2 * Real.pi * Real.exp 1)) ^ ((n : ℝ) / 2)) *
        riemannianVolume (𝓡 n) (WithMetric gRound) univ)) := by
  let _ : EMetricSpace (sphere (0 : E) 1) := .ofRiemannianMetric (𝓡 n) _
  have hone : 1 ≤ n := by omega
  let _ : PreconnectedSpace (sphere (0 : E) 1) :=
    Subtype.preconnectedSpace (isConnected_sphere_of_one_le (E := E) hone).isPreconnected
  have hc := roundEinstein_pos hn
  have href (q : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) q) :
      (gRound).inner q v v = ‖v‖ ^ 2 := by
    rw [ContMDiffRiemannianMetric.ofLE_inner, sphereRoundMetric_inner_self]
  have hlim := tendsto_reducedVolume_einsteinFlow_atTop_of_preconnectedSpace (p := p.1)
    href ricciTensor_sphereRoundMetric_ofLE hc
    ((einsteinFlow_shiftedTime_lt_one_iff hc T).2 hT)
  simp only [finrank_euclideanSpace_fin] at hlim
  exact hlim.congr (fun τ ↦ (reducedVolume_shrinkingCylinderMetric (τ := τ) hn p).symm)

end TauCeti
