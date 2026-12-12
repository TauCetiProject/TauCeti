/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator
public import TauCeti.Geometry.RicciFlow.Einstein
public import TauCeti.Geometry.RicciFlow.Noncollapsing.Homothetic
import TauCeti.Geometry.Manifold.Riemannian.Curvature.Operator.Rescale

/-!
# The round shrinking sphere is noncollapsed

The round unit sphere in dimension at least two has a positive uniform full curvature norm.
Its shrinking Einstein family therefore has a uniform all-scale noncollapse constant on the
whole regular time interval. Restricting the flow to nonpositive times gives the ancient model.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 8–9.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle CovariantDerivative Metric Module Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti

open ContMDiffRiemannianMetric

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ}
  [Fact (finrank ℝ F = n + 1)]

local notation "gRound" => ContMDiffRiemannianMetric.ofLE (m := ∞)
  (sphereRoundMetric (E := F) (n := n)) le_top
local notation "gShrink" => ContMDiffRiemannianMetric.einsteinFlow gRound ((n : ℝ) - 1)

/-- The round shrinking sphere solves the native Ricci-flow equation throughout its entire
positive-scale time interval. -/
theorem isRicciFlowOn_einsteinFlow_sphereRoundMetric :
    IsRicciFlowOn gShrink {t | 2 * ((n : ℝ) - 1) * t < 1} :=
  ContMDiffRiemannianMetric.isRicciFlowOn_einsteinFlow
    (g₀ := gRound) ricciTensor_sphereRoundMetric_ofLE

variable [FiniteDimensional ℝ F]

/-- The round shrinking sphere in dimension at least two has one positive finite noncollapse
constant for every admissible radius over its positive-scale interval. -/
theorem exists_pos_isKappaNoncollapsedOn_einsteinFlow_sphereRoundMetric (hn : 2 ≤ n) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ < ⊤ ∧
      Manifold.IsKappaNoncollapsedOn gShrink {t | 2 * ((n : ℝ) - 1) * t < 1} κ ⊤ := by
  apply ContMDiffRiemannianMetric.exists_pos_isKappaNoncollapsedOn_of_rescale_const gRound
    (a := fun t ↦ 1 - 2 * ((n : ℝ) - 1) * t)
    (fun _ ht ↦ sub_pos.2 ht) (fun _ ht ↦
      ContMDiffRiemannianMetric.einsteinFlow_of_lt (g₀ := gRound) ht) zero_lt_one
  intro x
  simpa only [abs_one] using
    ContMDiffRiemannianMetric.abs_le_riemannCurvatureNorm_of_isConstantCurvatureTensor
      (g := gRound)
      isConstantCurvatureTensor_sphereRoundMetric_ofLE
      (by rwa [finrank_euclideanSpace_fin]) x

/-- The ancient round shrinking family on nonpositive times is a smooth Ricci flow
and is uniformly noncollapsed on every admissible scale. -/
theorem exists_pos_isRicciFlowOn_and_isKappaNoncollapsedOn_einsteinFlow_sphereRoundMetric_Iic
    (hn : 2 ≤ n) :
    ∃ κ : ℝ≥0∞, 0 < κ ∧ κ < ⊤ ∧ IsRicciFlowOn gShrink (Iic 0) ∧
      Manifold.IsKappaNoncollapsedOn gShrink (Iic 0) κ ⊤ := by
  have hc : 0 ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hsub : Iic (0 : ℝ) ⊆ {t | 2 * ((n : ℝ) - 1) * t < 1} :=
    fun _ ht ↦ (mul_nonpos_of_nonneg_of_nonpos (by positivity) ht).trans_lt zero_lt_one
  obtain ⟨κ, hκ, htop, hnoncollapse⟩ :=
    exists_pos_isKappaNoncollapsedOn_einsteinFlow_sphereRoundMetric (F := F) hn
  exact ⟨κ, hκ, htop, isRicciFlowOn_einsteinFlow_sphereRoundMetric.mono hsub,
    hnoncollapse.mono_domain hsub⟩

omit [FiniteDimensional ℝ F] in
/-- The round shrinking sphere has nonnegative curvature operator on every regular slice. -/
theorem hasNonnegativeCurvatureOperatorAt_einsteinFlow_sphereRoundMetric {t : ℝ}
    (ht : 2 * ((n : ℝ) - 1) * t < 1) (x : sphere (0 : F) 1) :
    (gShrink t).HasNonnegativeCurvatureOperatorAt x := by
  have hs := sub_pos.2 ht
  rw [ContMDiffRiemannianMetric.einsteinFlow_of_lt (g₀ := gRound) ht,
    ContMDiffRiemannianMetric.hasNonnegativeCurvatureOperatorAt_iff_curvatureOperatorForm]
  intro z
  have hround := curvatureOperatorForm_eq_smul_bivectorInner_of_isConstantCurvatureTensor
    (g := gRound) isConstantCurvatureTensor_sphereRoundMetric_ofLE x
  rw [ContMDiffRiemannianMetric.curvatureOperatorForm_rescale_const gRound hs,
    hround,
    one_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul]
  exact mul_nonneg hs.le (ContMDiffRiemannianMetric.bivectorInner_self_nonneg gRound x z)

/-- At every regular terminal time the round shrinking family has a uniform full
curvature bound for all earlier slices. -/
theorem exists_pos_riemannCurvatureNorm_le_einsteinFlow_sphereRoundMetric {T : ℝ}
    (hn : 1 ≤ n) (hT : 2 * ((n : ℝ) - 1) * T < 1) :
    ∃ C > 0, ∀ t ≤ T, ∀ x : sphere (0 : F) 1, (gShrink t).riemannCurvatureNorm x ≤ C := by
  have hnonneg : 0 ≤ (n : ℝ) - 1 := sub_nonneg.2 (by exact_mod_cast hn)
  exact ContMDiffRiemannianMetric.exists_pos_riemannCurvatureNorm_le_einsteinFlow
    gRound hnonneg hT

end TauCeti
