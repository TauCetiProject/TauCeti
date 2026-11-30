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
# The gradient of distance to a set at a minimizing endpoint

On a boundaryless Riemannian manifold, let `γ` be a `1`-Lipschitz curve on `[0, b]`, with
`b > 0`, `γ 0 ∈ S`, and `Metric.infDist (γ b) S = b`. If `γ` is differentiable within this
interval at `b` with unit terminal velocity, and distance to `S` is differentiable at `γ b`,
then its gradient equals that terminal velocity.

This identity identifies the terminal directions of minimizing curves at differentiability
points of set distance. It supplies the gradient identification used in cut-time and normal
coverage arguments, and gives the unit-gradient identity needed for coarea applications.

* `mgradient_infDist_eq_curveVelocityWithin_of_minimizing` uses the velocity within `[0, b]`.
* `mgradient_infDist_eq_curveVelocity_of_minimizing` uses the ordinary velocity when `γ` is
  differentiable at `b`.
-/

public section

open Bundle Filter Set
open scoped ContDiff NNReal Manifold Topology
namespace TauCeti.Manifold
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {S : Set M} {b : ℝ}
/-- Let `γ` be `1`-Lipschitz on `[0, b]`, with `b > 0`, `γ 0 ∈ S`, and
`Metric.infDist (γ b) S = b`. If `γ` is differentiable within `[0, b]` at `b` with unit terminal
velocity, and distance to `S` is differentiable at `γ b`, then its gradient equals
`curveVelocityWithin I γ (Icc 0 b) b`. -/
theorem mgradient_infDist_eq_curveVelocityWithin_of_minimizing (hb : 0 < b)
    (hLip : LipschitzOnWith 1 γ (Icc 0 b)) (h0 : γ 0 ∈ S)
    (hmin : Metric.infDist (γ b) S = b)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ (Icc 0 b) b)
    (hunit : ‖curveVelocityWithin I γ (Icc 0 b) b‖ = 1)
    (hd : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ Metric.infDist x S) (γ b)) :
    mgradient I (fun x ↦ Metric.infDist x S) (γ b) = curveVelocityWithin I γ (Icc 0 b) b := by
  let d : M → ℝ := fun x ↦ Metric.infDist x S
  have hprefix (t : ℝ) (ht : t ∈ Icc 0 b) : d (γ t) = t :=
    LipschitzOnWith.infDist_ray_eq_of_le hLip h0 ht ⟨hb.le, le_refl _⟩ ht.2 hmin
  have hdg : HasDerivWithinAt (d ∘ γ)
      (mvfderiv I d (γ b) (curveVelocityWithin I γ (Icc 0 b) b)) (Icc 0 b) b :=
    hasDerivWithinAt_comp_curve hd
      (hasMFDerivWithinAt_curveVelocityWithin hγ)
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

/-- Let `γ` be `1`-Lipschitz on `[0, b]`, with `b > 0`, `γ 0 ∈ S`, and
`Metric.infDist (γ b) S = b`. If `γ` is differentiable at `b` with unit velocity, and distance
to `S` is differentiable at `γ b`, then its gradient equals `curveVelocity I γ b`. -/
theorem mgradient_infDist_eq_curveVelocity_of_minimizing (hb : 0 < b)
    (hLip : LipschitzOnWith 1 γ (Icc 0 b)) (h0 : γ 0 ∈ S)
    (hmin : Metric.infDist (γ b) S = b)
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ b)
    (hunit : ‖curveVelocity I γ b‖ = 1)
    (hd : MDifferentiableAt I 𝓘(ℝ) (fun x ↦ Metric.infDist x S) (γ b)) :
    mgradient I (fun x ↦ Metric.infDist x S) (γ b) = curveVelocity I γ b := by
  have hVel : curveVelocityWithin I γ (Icc 0 b) b = curveVelocity I γ b :=
    curveVelocityWithin_eq_of_hasMFDerivWithinAt
      (hasMFDerivAt_curveVelocity hγ).hasMFDerivWithinAt
      ((uniqueDiffOn_Icc hb) b (right_mem_Icc.mpr hb.le))
  exact (mgradient_infDist_eq_curveVelocityWithin_of_minimizing hb hLip h0 hmin
    hγ.mdifferentiableWithinAt (by rwa [hVel]) hd).trans hVel

end TauCeti.Manifold
