/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Lipschitz
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import TauCeti.Topology.MetricSpace.RayCutTime

/-!
# The distance gradient at an actual minimizing endpoint

At an interior differentiability point of actual native distance to a set, every unit-speed
minimizing terminal velocity is the native gradient. The minimizing identity at the final
point implies the full prefix identity through the actual unit-Lipschitz curve. A one-sided
chain rule and uniqueness of the interval derivative give the terminal pairing with the
gradient, and the intrinsic Lipschitz gradient bound gives equality of the vectors.

The main statement uses the native within-interval terminal velocity, so values of a metric
segment outside its actual parameter interval remain irrelevant.
-/

public section

open Bundle Filter Set
open scoped ContDiff NNReal Manifold Topology
namespace TauCeti.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {S : Set M} {b : ℝ}
/-- At a differentiability point of native distance to a set, its gradient equals the actual
unit minimizing terminal velocity within the curve's closed parameter interval. -/
theorem mgradient_infDist_eq_curveVelocityWithin_of_minimizing (hb : 0 < b)
    (hLip : LipschitzOnWith 1 γ (Icc 0 b)) (h0 : γ 0 ∈ S)
    (hmin : Metric.infDist (γ b) S = b)
    (hγ : ContMDiffWithinAt 𝓘(ℝ) I 1 γ (Icc 0 b) b)
    (hunit : ‖curveVelocityWithin I γ (Icc 0 b) b‖ = 1)
    (hd : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ Metric.infDist x S) (γ b)) :
    mgradient I (fun x ↦ Metric.infDist x S) (γ b) = curveVelocityWithin I γ (Icc 0 b) b := by
  let d : M → ℝ := fun x ↦ Metric.infDist x S
  have hprefix (t : ℝ) (ht : t ∈ Icc 0 b) : d (γ t) = t :=
    LipschitzOnWith.infDist_ray_eq_of_le hLip h0 ht ⟨hb.le, le_refl _⟩ ht.2 hmin
  have hdg : HasDerivWithinAt (d ∘ γ)
      (mvfderiv I d (γ b) (curveVelocityWithin I γ (Icc 0 b) b)) (Icc 0 b) b :=
    hasDerivWithinAt_comp_curve hd
      (hasMFDerivWithinAt_curveVelocityWithin (hγ.mdifferentiableWithinAt one_ne_zero))
  have hid : HasDerivWithinAt (d ∘ γ) 1 (Icc 0 b) b :=
    (hasDerivAt_id b).hasDerivWithinAt.congr hprefix hmin
  have hcoef : mvfderiv I d (γ b) (curveVelocityWithin I γ (Icc 0 b) b) = 1 :=
    (hdg.derivWithin
      ((uniqueDiffOn_Icc hb) b (right_mem_Icc.mpr hb.le))).symm.trans
        (hid.derivWithin ((uniqueDiffOn_Icc hb) b (right_mem_Icc.mpr hb.le)))
  have hnorm : ‖mgradient I d (γ b)‖ ≤ 1 :=
    (Metric.lipschitz_infDist_pt S).norm_mgradient_le _
  have hinner : inner ℝ (mgradient I d (γ b)) (curveVelocityWithin I γ (Icc 0 b) b) = 1 := by
    rw [inner_mgradient, hcoef]
  have hcauchy := real_inner_le_norm (mgradient I d (γ b)) (curveVelocityWithin I γ (Icc 0 b) b)
  rw [hinner, hunit, mul_one] at hcauchy
  exact (inner_eq_one_iff_of_norm_eq_one (le_antisymm hnorm hcauchy) hunit).1 hinner

/-- The unrestricted terminal-velocity form for an actual curve smooth near its endpoint. -/
theorem mgradient_infDist_eq_curveVelocity_of_minimizing (hb : 0 < b)
    (hLip : LipschitzOnWith 1 γ (Icc 0 b)) (h0 : γ 0 ∈ S)
    (hmin : Metric.infDist (γ b) S = b)
    (hγ : ContMDiffAt 𝓘(ℝ) I 1 γ b)
    (hunit : ‖curveVelocity I γ b‖ = 1)
    (hd : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ Metric.infDist x S) (γ b)) :
    mgradient I (fun x ↦ Metric.infDist x S) (γ b) = curveVelocity I γ b := by
  have hVel : curveVelocityWithin I γ (Icc 0 b) b = curveVelocity I γ b :=
    curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (hasMFDerivAt_curveVelocity (hγ.mdifferentiableAt one_ne_zero)).hasMFDerivWithinAt
      ((uniqueDiffOn_Icc hb) b (right_mem_Icc.mpr hb.le))
  exact (mgradient_infDist_eq_curveVelocityWithin_of_minimizing hb hLip h0 hmin
    hγ.contMDiffWithinAt (by rwa [hVel]) hd).trans hVel

end TauCeti.Manifold
