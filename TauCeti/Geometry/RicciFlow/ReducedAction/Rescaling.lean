/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedAction.Basic
public import TauCeti.Geometry.RicciFlow.ParabolicRescale
import TauCeti.Geometry.Manifold.ContMDiff.AddSmul
import TauCeti.Geometry.Manifold.Riemannian.Curve.Reparametrization

/-!
# Parabolic rescaling of the reduced action

For a positive factor `Q`, the metric family `g_Q(s) = Q g(t₀ + s / Q)` scales backward
time by `Q` and square time by `√Q`. Both path actions scale by `√Q`, so division by
`2 √τ` at backward time `τ` gives the same normalized action on the rescaled path.
For square-time curves with fixed endpoints, the sets of normalized action values coincide.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* The Ricci-flow formalizations in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}

variable [FiniteDimensional ℝ E] [T2Space M]

/-- At matching backward times, parabolic rescaling divides the weighted action density
by the square root of the scale. -/
@[simp]
theorem backwardReducedActionDensity_parabolicRescale
    (t₀ T : ℝ) {Q : ℝ} (hQ : 0 < Q) (γ : ℝ → M) (s : ℝ) :
    backwardReducedActionDensity (parabolicRescale g t₀ hQ) (Q * (T - t₀))
      (fun u ↦ γ (u / Q)) (Q * s) =
    (Real.sqrt Q / Q) * backwardReducedActionDensity g T γ s := by
  have htime : t₀ + (Q * (T - t₀) - Q * s) / Q = T - s := by
    field_simp [hQ.ne']
    ring
  have hparameter : Q * s / Q = s := mul_div_cancel_left₀ s hQ.ne'
  have hpair := (g (T - s)).toRiemannianMetric.inner_curveVelocity_comp_div γ Q (Q * s)
  simp only [ContMDiffRiemannianMetric.toRiemannianMetric_inner] at hpair
  simp only [backwardReducedActionDensity_def, parabolicRescale_inner,
    scalarCurvature_parabolicRescale, htime, hpair, Real.sqrt_mul hQ.le]
  rw [hparameter]
  field_simp [hQ.ne']

/-- Parabolic rescaling multiplies the backward action by `√Q`. -/
theorem backwardReducedAction_parabolicRescale (t₀ T : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (γ : ℝ → M) (a b : ℝ) :
    backwardReducedAction I (parabolicRescale g t₀ hQ) (Q * (T - t₀))
      (fun s ↦ γ (s / Q)) (Q * a) (Q * b) =
    Real.sqrt Q * backwardReducedAction I g T γ a b := by
  rw [backwardReducedAction_def, ← intervalIntegral.smul_integral_comp_mul_left,
    smul_eq_mul, backwardReducedAction_def]
  simp_rw [backwardReducedActionDensity_parabolicRescale t₀ T hQ γ]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_div_cancel₀ _ hQ.ne']

/-- Parabolic rescaling preserves interval integrability of the backward action density. -/
theorem _root_.IntervalIntegrable.backwardReducedActionDensity_parabolicRescale
    {T a b : ℝ} {γ : ℝ → M}
    (hγ : IntervalIntegrable (backwardReducedActionDensity g T γ) volume a b)
    (t₀ : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    IntervalIntegrable (backwardReducedActionDensity (parabolicRescale g t₀ hQ) (Q * (T - t₀))
      (fun u ↦ γ (u / Q))) volume (Q * a) (Q * b) := by
  have hscaled := (hγ.comp_mul_right (c := Q⁻¹)).const_mul (Real.sqrt Q / Q)
  rw [div_inv_eq_mul, div_inv_eq_mul, mul_comm a, mul_comm b] at hscaled
  apply hscaled.congr
  intro u _
  have h := TauCeti.Manifold.backwardReducedActionDensity_parabolicRescale
    (g := g) t₀ T hQ γ (u / Q)
  rw [mul_div_cancel₀ _ hQ.ne'] at h
  simpa only [div_eq_mul_inv] using h.symm

/-- The square-time density is unchanged after reparametrizing the rescaled curve. -/
theorem regularizedReducedActionDensity_parabolicRescale (t₀ T : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (α : ℝ → M) (s : ℝ) :
    regularizedReducedActionDensity (parabolicRescale g t₀ hQ) (Q * (T - t₀))
      (fun r ↦ α (r / Real.sqrt Q)) (Real.sqrt Q * s) =
    regularizedReducedActionDensity g T α s := by
  have hroot := Real.sqrt_pos.2 hQ
  have hroot_sq := Real.sq_sqrt hQ.le
  have htime (s : ℝ) : t₀ + (Q * (T - t₀) - (Real.sqrt Q * s) ^ 2) / Q =
      T - s ^ 2 := by
    rw [mul_pow, hroot_sq]
    field_simp [hQ.ne']
    ring
  have hpair := (g (T - s ^ 2)).toRiemannianMetric.inner_curveVelocity_comp_div
    α (Real.sqrt Q) (Real.sqrt Q * s)
  simp only [ContMDiffRiemannianMetric.toRiemannianMetric_inner] at hpair
  simp only [regularizedReducedActionDensity_def, parabolicRescale_inner,
    scalarCurvature_parabolicRescale, htime,
    hpair]
  have hparameter := mul_div_cancel_left₀ s hroot.ne'
  rw [hparameter]
  simp only [mul_pow, hroot_sq]
  rw [inv_pow, hroot_sq]
  field_simp [hQ.ne']

/-- A positive parabolic scaling preserves interval integrability of the square-time density
on a dilated interval. -/
theorem intervalIntegrable_regularizedReducedActionDensity_parabolicRescale_iff
    (t₀ T : ℝ) {Q : ℝ} (hQ : 0 < Q) (α : ℝ → M) (a b : ℝ) :
    IntervalIntegrable (regularizedReducedActionDensity (parabolicRescale g t₀ hQ)
      (Q * (T - t₀)) (fun s ↦ α (s / Real.sqrt Q)))
      volume (Real.sqrt Q * a) (Real.sqrt Q * b) ↔
    IntervalIntegrable (regularizedReducedActionDensity g T α) volume a b := by
  have hc := (Real.sqrt_pos.2 hQ).ne'
  simpa only [mul_div_cancel_left₀ _ hc, regularizedReducedActionDensity_parabolicRescale] using
    (IntervalIntegrable.comp_mul_left_iff
      (f := regularizedReducedActionDensity (parabolicRescale g t₀ hQ)
        (Q * (T - t₀)) (fun s ↦ α (s / Real.sqrt Q)))
      (a := Real.sqrt Q * a) (b := Real.sqrt Q * b) hc).symm

/-- Parabolic rescaling multiplies the square-time action by `√Q`. -/
theorem regularizedReducedAction_parabolicRescale (t₀ T : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (α : ℝ → M) (a b : ℝ) :
    regularizedReducedAction I (parabolicRescale g t₀ hQ) (Q * (T - t₀))
      (fun s ↦ α (s / Real.sqrt Q)) (Real.sqrt Q * a) (Real.sqrt Q * b) =
    Real.sqrt Q * regularizedReducedAction I g T α a b := by
  rw [regularizedReducedAction_def, ← intervalIntegral.smul_integral_comp_mul_left,
    smul_eq_mul, regularizedReducedAction_def]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact regularizedReducedActionDensity_parabolicRescale t₀ T hQ α s

/-- A backward path's action divided by twice the square root of its terminal backward
time is invariant under parabolic rescaling. -/
theorem backwardReducedAction_parabolicRescale_div (t₀ T : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (γ : ℝ → M) (τ : ℝ) :
    backwardReducedAction I (parabolicRescale g t₀ hQ) (Q * (T - t₀))
      (fun s ↦ γ (s / Q)) 0 (Q * τ) / (2 * Real.sqrt (Q * τ)) =
    backwardReducedAction I g T γ 0 τ / (2 * Real.sqrt τ) := by
  have haction := backwardReducedAction_parabolicRescale (g := g) t₀ T hQ γ 0 τ
  rw [mul_zero] at haction
  rw [haction, Real.sqrt_mul hQ.le, mul_left_comm (2 : ℝ),
    mul_div_mul_left _ _ (Real.sqrt_pos.2 hQ).ne']

/-- The normalized square-time action is invariant under parabolic rescaling. -/
theorem regularizedReducedAction_parabolicRescale_div (t₀ T : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (α : ℝ → M) (b : ℝ) :
    regularizedReducedAction I (parabolicRescale g t₀ hQ) (Q * (T - t₀))
      (fun s ↦ α (s / Real.sqrt Q)) 0 (Real.sqrt Q * b) / (2 * (Real.sqrt Q * b)) =
    regularizedReducedAction I g T α 0 b / (2 * b) := by
  have haction := regularizedReducedAction_parabolicRescale (g := g) t₀ T hQ α 0 b
  rw [mul_zero] at haction
  rw [haction, mul_left_comm (2 : ℝ), mul_div_mul_left _ _ (Real.sqrt_pos.2 hQ).ne']

/-- Parabolic rescaling preserves the set of normalized square-time action values between
fixed endpoints in every smoothness class, and hence its infimum. -/
theorem setOf_exists_regularizedReducedAction_div_parabolicRescale (t₀ T : ℝ) {Q : ℝ}
    (hQ : 0 < Q) (n : ℕ∞ω) (p q : M) (b : ℝ) :
    {r | ∃ α : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I n α (uIcc 0 (Real.sqrt Q * b)) ∧
      α 0 = p ∧ α (Real.sqrt Q * b) = q ∧
      r = regularizedReducedAction I (parabolicRescale g t₀ hQ) (Q * (T - t₀)) α
        0 (Real.sqrt Q * b) / (2 * (Real.sqrt Q * b))} =
    {r | ∃ α : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I n α (uIcc 0 b) ∧
      α 0 = p ∧ α b = q ∧ r = regularizedReducedAction I g T α 0 b / (2 * b)} := by
  have hroot := (Real.sqrt_pos.2 hQ).ne'
  ext r
  constructor
  · rintro ⟨α, hα, hp, hq, rfl⟩
    have hα' := ContMDiffOn.comp_const_mul_uIcc (a := 0) (b := b) (c := Real.sqrt Q)
      (by simpa only [mul_zero] using hα)
    refine ⟨fun s ↦ α (Real.sqrt Q * s), hα', by simpa only [mul_zero] using hp, hq, ?_⟩
    simpa only [mul_div_cancel₀ _ hroot] using
      (regularizedReducedAction_parabolicRescale_div (g := g) t₀ T hQ
        (fun s ↦ α (Real.sqrt Q * s)) b)
  · rintro ⟨α, hα, hp, hq, rfl⟩
    have hα' := ContMDiffOn.comp_const_mul_uIcc (a := 0) (b := Real.sqrt Q * b)
      (c := (Real.sqrt Q)⁻¹) (by simpa only [mul_zero, inv_mul_cancel_left₀ hroot] using hα)
    refine ⟨fun s ↦ α (s / Real.sqrt Q), ?_, ?_, ?_, ?_⟩
    · simpa only [div_eq_mul_inv, mul_comm (Real.sqrt Q)⁻¹] using hα'
    · simpa only [zero_div] using hp
    · simpa only [mul_div_cancel_left₀ _ hroot] using hq
    · exact (regularizedReducedAction_parabolicRescale_div (g := g) t₀ T hQ α b).symm

end TauCeti.Manifold
