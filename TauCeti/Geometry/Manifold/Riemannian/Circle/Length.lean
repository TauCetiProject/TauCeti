/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Circle.Basic
public import TauCeti.Topology.Circle.Lift
public import Mathlib.Geometry.Manifold.Riemannian.PathELength
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Winding and length in the round circle

In a round circle of radius `r`, the length of a continuously differentiable loop is at least
`2πr` times the absolute value of its degree. A real angle lift measures the total
change of angle, and the differential of the circle exponential stretches by `r`.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Section 19.7.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Manifold Set TauCeti.Manifold
open scoped ContDiff ENNReal Manifold TauCeti.RoundCircle

namespace TauCeti

/-- In the round metric of radius `r`, the circle exponential scales tangent norms by `r`. -/
theorem norm_mfderiv_circleExp_of_radius {r : ℝ} (hr : 0 < r) (t v : ℝ) :
    letI : RiemannianBundle (TangentSpace (𝓡 1) : Circle → Type _) :=
      ⟨(sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).toRiemannianMetric⟩
    ‖mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp t v‖ = r * ‖v‖ := by
  let : RiemannianBundle (TangentSpace (𝓡 1) : Circle → Type _) :=
    ⟨(sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).toRiemannianMetric⟩
  have hnorm : ‖curveVelocity (𝓡 1) Circle.exp t‖ = r := by
    have h := (sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).norm_sq
      (Circle.exp t) (curveVelocity (𝓡 1) Circle.exp t)
    rw [sphereRoundMetricOfRadius_inner_curveVelocity_circleExp] at h
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp h
  let D : ℝ →L[ℝ] TangentSpace (𝓡 1) (Circle.exp t) :=
    mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp t
  have hD : ‖D (1 : ℝ)‖ = r := by
    rw [curveVelocity_apply] at hnorm
    exact hnorm
  calc
    ‖mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp t v‖ = ‖D v‖ := rfl
    _ = ‖D (v • (1 : ℝ))‖ := by rw [smul_eq_mul, mul_one]
    _ = r * ‖v‖ := by rw [map_smul, norm_smul, hD, mul_comm]

/-- The length of one circuit, in the round metric of radius `r`, is at least the
circumference times the absolute degree of the circle map. -/
theorem ofReal_mul_abs_circleDegree_le_pathELength {r : ℝ} (hr : 0 < r)
    (f : C(Circle, Circle)) (hf : ContMDiff (𝓡 1) (𝓡 1) 1 f) (a : ℝ) :
    letI : RiemannianBundle (TangentSpace (𝓡 1) : Circle → Type _) :=
      ⟨(sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).toRiemannianMetric⟩
    ENNReal.ofReal (2 * Real.pi * r * |(f.circleDegree : ℝ)|) ≤
      pathELength (𝓡 1) (f ∘ Circle.exp) a (a + 2 * Real.pi) := by
  let : RiemannianBundle (TangentSpace (𝓡 1) : Circle → Type _) :=
    ⟨(sphereRoundMetricOfRadius (E := ℂ) (n := 1) r hr).toRiemannianMetric⟩
  obtain ⟨F, hF, hFf⟩ := Circle.exists_lift_continuousMap f
  have hEq : Circle.exp ∘ F = f ∘ Circle.exp := funext hFf
  have hExp : IsLocalDiffeomorph 𝓘(ℝ) (𝓡 1) 1 Circle.exp :=
    fun t ↦ isLocalDiffeomorphAt_circleExp t
  have hComp : ContMDiff 𝓘(ℝ) (𝓡 1) 1 (Circle.exp ∘ F) := by
    rw [hEq]
    exact hf.comp (contMDiff_circleExp (m := 1))
  have hF1 : ContDiff ℝ 1 F := contMDiff_iff_contDiff.mp <|
    (hExp.comp_contMDiff_iff hF).mp hComp
  have hLen := Manifold.ofReal_mul_eNorm_sub_le_pathELength_comp
    (c := r) (a := a) (b := a + 2 * Real.pi)
    (le_add_of_nonneg_right Real.two_pi_pos.le) hF1.contDiffOn
    (fun t _ ↦ hExp.contMDiff.mdifferentiableAt one_ne_zero)
    (fun t _ v ↦ (norm_mfderiv_circleExp_of_radius hr (F t) v).ge)
  have hdisp : F (a + 2 * Real.pi) - F a = (f.circleDegree : ℝ) * (2 * Real.pi) := by
    rw [Circle.lift_add_two_pi hF hFf, add_sub_cancel_left]
  have hscaled : r * ‖F (a + 2 * Real.pi) - F a‖ = 2 * Real.pi * r * |(f.circleDegree : ℝ)| := by
    rw [hdisp, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
    ring
  rw [hEq, ← ofReal_norm, ← ENNReal.ofReal_mul hr.le, hscaled] at hLen
  exact hLen

end TauCeti
