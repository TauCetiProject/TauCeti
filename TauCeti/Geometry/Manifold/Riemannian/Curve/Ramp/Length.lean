/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Curve.Ramp.Graph
public import Mathlib.Geometry.Manifold.Riemannian.PathELength

/-!
# Length of degree-one ramp graphs

Where the loop is differentiable, the ramp speed in a product with a circle of radius `r` lies
between the spatial speed and the spatial speed plus `r`. For a differentiable loop, integrating
gives the corresponding path length bounds. The length of one angular period is at least the
circumference of the circle.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Lemma 19.17.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace TauCeti.Manifold

variable {M E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold I 1 M] {n : ℕ∞ω}
  {γ : Circle → M} {r t : ℝ}

/-- The ramp speed is at least each factor speed and at most their sum. -/
theorem norm_curveVelocity_circleRampCurve_bounds
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hr : 0 < r) (hγ : MDifferentiableAt (𝓡 1) I γ (Circle.exp t)) :
    letI := circleRampBundle g hr
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let s := ‖curveVelocity I (γ ∘ Circle.exp) t‖
    let q := ‖curveVelocity ((𝓡 1).prod I) (circleRampCurve γ) t‖
    s ≤ q ∧ r ≤ q ∧ q ≤ s + r := by
  let _ := circleRampBundle g hr
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let s := ‖curveVelocity I (γ ∘ Circle.exp) t‖
  -- Read the local speed abbreviations with the same installed metrics as the statement.
  change s ≤ _ ∧ r ≤ _ ∧ _ ≤ s + r
  rw [norm_curveVelocity_circleRampCurve g hr hγ]
  have hs : 0 ≤ s := norm_nonneg _
  have hsq := Real.sq_sqrt (show 0 ≤ r ^ 2 + s ^ 2 by positivity)
  have hq := Real.sqrt_nonneg (r ^ 2 + s ^ 2)
  exact ⟨by nlinarith, by nlinarith, by nlinarith [mul_nonneg hs hr.le]⟩

private theorem enorm_mfderiv_circleRampCurve_bounds
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hr : 0 < r) (hγ : MDifferentiableAt (𝓡 1) I γ (Circle.exp t)) :
    letI := circleRampBundle g hr
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let s := ‖mfderiv 𝓘(ℝ) I (γ ∘ Circle.exp) t 1‖ₑ
    let q := ‖mfderiv 𝓘(ℝ) ((𝓡 1).prod I) (circleRampCurve γ) t 1‖ₑ
    s ≤ q ∧ ENNReal.ofReal r ≤ q ∧ q ≤ s + ENNReal.ofReal r := by
  let _ := circleRampBundle g hr
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  obtain ⟨hs, hrad, hsum⟩ := norm_curveVelocity_circleRampCurve_bounds g hr hγ
  simp only [curveVelocity_apply] at hs hrad hsum
  simp only [← ofReal_norm]
  exact ⟨ENNReal.ofReal_le_ofReal hs, ENNReal.ofReal_le_ofReal hrad,
    (ENNReal.ofReal_le_ofReal hsum).trans_eq (ENNReal.ofReal_add (norm_nonneg _) hr.le)⟩

/-- The length of the angular lift is at least the spatial length and the angular length,
and is bounded above by their sum. -/
theorem pathELength_circleRampCurve_bounds
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hr : 0 < r) (hγ : MDifferentiable (𝓡 1) I γ) (a b : ℝ) :
    letI := circleRampBundle g hr
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let L := _root_.Manifold.pathELength I (γ ∘ Circle.exp) a b
    let R := _root_.Manifold.pathELength ((𝓡 1).prod I) (circleRampCurve γ) a b
    let A := ENNReal.ofReal r * ENNReal.ofReal (b - a)
    L ≤ R ∧ A ≤ R ∧ R ≤ L + A := by
  let _ := circleRampBundle g hr
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  simp only [_root_.Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  have hA : (∫⁻ _ in Icc a b, ENNReal.ofReal r) =
      ENNReal.ofReal r * ENNReal.ofReal (b - a) := by
    rw [setLIntegral_const, Real.volume_Icc]
  rw [← hA, ← lintegral_add_right _ measurable_const]
  have h (t : ℝ) := enorm_mfderiv_circleRampCurve_bounds g hr (hγ (Circle.exp t))
  exact ⟨lintegral_mono fun t ↦ (h t).1, lintegral_mono fun t ↦ (h t).2.1,
    lintegral_mono fun t ↦ (h t).2.2⟩

/-- The length of a full turn of an angular ramp is at least the circle's circumference. -/
theorem ofReal_circumference_le_pathELength_circleRampCurve
    (g : ContMDiffRiemannianMetric I n E (TangentSpace I : M → Type _))
    (hr : 0 < r) (hγ : MDifferentiable (𝓡 1) I γ) (a : ℝ) :
    letI := circleRampBundle g hr
    ENNReal.ofReal (2 * Real.pi * r) ≤
      _root_.Manifold.pathELength ((𝓡 1).prod I) (circleRampCurve γ) a (a + 2 * Real.pi) := by
  have h := (pathELength_circleRampCurve_bounds g hr hγ a (a + 2 * Real.pi)).2.1
  rw [add_sub_cancel_left, ← ENNReal.ofReal_mul hr.le, mul_comm] at h
  exact h

end TauCeti.Manifold
