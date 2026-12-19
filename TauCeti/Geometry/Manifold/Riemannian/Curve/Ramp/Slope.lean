/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.Ramp.Length
import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Geometry.Manifold.Riemannian.ArcLength

/-!
# Positive slope of degree-one ramp graphs

The slope of a ramp is the radius divided by its speed in the ramp metric. At a
differentiability point of the loop, this equals the circle speed divided by the product speed.
For the canonical graph of a `C¹` loop, the slope is positive and continuous. Its angular
periodicity gives a positive lower bound on the whole real line.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Definition 19.12
  and Lemma 19.17.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {M E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω}
  {γ : Circle → M} {r t : ℝ}

/-- The radius divided by the speed of the canonical graph in the ramp metric.
At a differentiability point of the loop, this equals the circle speed divided by the product
speed. -/
def circleRampSlope
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hr : 0 < r) (γ : Circle → M) (t : ℝ) : ℝ :=
  letI := circleRampBundle g hr
  r / ‖curveVelocity ((𝓡 1).prod I) (circleRampCurve γ) t‖

/-- The slope of the graph is the radius divided by its speed in the ramp metric. -/
theorem circleRampSlope_def
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hr : 0 < r) (γ : Circle → M) (t : ℝ) :
    circleRampSlope g hr γ t =
      (letI := circleRampBundle g hr
       r / ‖curveVelocity ((𝓡 1).prod I) (circleRampCurve γ) t‖) := (rfl)

/-- At a differentiability point, the slope is the radius divided by the product speed. -/
theorem circleRampSlope_eq
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hr : 0 < r) (hγ : MDifferentiableAt (𝓡 1) I γ (Circle.exp t)) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    circleRampSlope g hr γ t = r / √(r ^ 2 + ‖curveVelocity I (γ ∘ Circle.exp) t‖ ^ 2) := by
  rw [circleRampSlope_def, norm_curveVelocity_circleRampCurve g hr hγ]

/-- At a differentiability point of the loop, the slope is positive and at most one. -/
theorem circleRampSlope_pos_le_one
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hr : 0 < r) (hγ : MDifferentiableAt (𝓡 1) I γ (Circle.exp t)) :
    0 < circleRampSlope g hr γ t ∧ circleRampSlope g hr γ t ≤ 1 := by
  let _ := circleRampBundle g hr
  have h := (norm_curveVelocity_circleRampCurve_bounds g hr hγ).2.1
  have hpos := lt_of_lt_of_le hr h
  rw [circleRampSlope_def]
  exact ⟨div_pos hr hpos, (div_le_one hpos).2 h⟩

/-- The slope of a `C¹` ramp graph is continuous. -/
theorem continuous_circleRampSlope
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hr : 0 < r) (hγ : ContMDiff (𝓡 1) I 1 γ) :
    Continuous (circleRampSlope g hr γ) := by
  let _ := circleRampBundle g hr
  let : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 1) × E)
      (TangentSpace ((𝓡 1).prod I) : Circle × M → Type _) :=
    instIsContinuousRiemannianBundle (circleRampMetric g hr).toContinuousRiemannianMetric
  rw [funext (circleRampSlope_def g hr γ)]
  exact continuous_const.div
    (continuous_iff_continuousAt.mpr fun t ↦
      ((contMDiff_circleRampCurve hγ) t).continuousAt_norm_curveVelocity)
    (fun t ↦ (lt_of_lt_of_le hr
      (norm_curveVelocity_circleRampCurve_bounds g hr (hγ.mdifferentiable one_ne_zero _)).2.1).ne')

/-- The normalized circle speed is periodic in the angular parameter. -/
theorem periodic_circleRampSlope
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hr : 0 < r) (γ : Circle → M) :
    Function.Periodic (circleRampSlope g hr γ) (2 * Real.pi) := by
  let _ := circleRampBundle g hr
  intro t
  simp only [circleRampSlope_def]
  have h := periodic_circleRampCurve γ
  exact congrArg (fun v ↦ r / v) (norm_tangentSpace_congr (I := (𝓡 1).prod I)
    (h t) h.curveVelocity_add)

/-- The slope of the ramp graph of a `C¹` loop has a uniform positive lower bound. -/
theorem exists_pos_le_circleRampSlope
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hr : 0 < r) (hγ : ContMDiff (𝓡 1) I 1 γ) :
    ∃ m > 0, ∀ t, m ≤ circleRampSlope g hr γ t := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hcompact := (periodic_circleRampSlope g hr γ).compact_of_continuous hp.ne'
    (continuous_circleRampSlope g hr hγ)
  obtain ⟨_, ⟨t₀, rfl⟩, hmin⟩ := hcompact.exists_isLeast (range_nonempty _)
  exact ⟨_, (circleRampSlope_pos_le_one g hr (hγ.mdifferentiable one_ne_zero _)).1,
    fun t ↦ hmin ⟨t, rfl⟩⟩

end TauCeti.Manifold
