/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.LeviForm.Laplacian
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Basic

/-!
# Ball sub-mean inequality for holomorphic maps

On a finite-dimensional complex inner product space `E`, viewed as a real inner product space
through `Re ⟪·, ·⟫`, the squared norm of a holomorphic map has nonnegative Laplacian. Its integral
over a ball therefore bounds the value at the centre for any additive Haar measure, also when the
map takes values in another complex inner product space.
-/

public section

open MeasureTheory Metric Set
open scoped InnerProductSpace

attribute [local instance] InnerProductSpace.complexToReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- **Ball sub-mean inequality for the squared norm of a holomorphic map.** Let `g` take values in
a complex inner product space, be holomorphic on `B(x, r)`, and continuous on its closure. Then
`μ (B(x, r)) ‖g x‖² ≤ ∫_{B(x, r)} ‖g‖² dμ` for any additive Haar measure `μ`. -/
theorem mul_norm_sq_le_setIntegral_ball {x : E} {r : ℝ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {g : E → V} (hg : DifferentiableOn ℂ g (ball x r))
    (hgc : ContinuousOn g (closedBall x r)) :
    μ.real (ball x r) * ‖g x‖ ^ 2 ≤ ∫ u in ball x r, ‖g u‖ ^ 2 ∂μ := by
  by_cases hx : g x = 0
  · have hnonneg : 0 ≤ ∫ u in ball x r, ‖g u‖ ^ 2 ∂μ :=
      setIntegral_nonneg_of_ae_restrict (μ := μ) (s := ball x r)
        (Filter.Eventually.of_forall fun u ↦ sq_nonneg (‖g u‖))
    simpa [hx] using hnonneg
  let c : ℂ := ‖g x‖
  let ψ (u : E) := c⁻¹ * innerSL ℂ (g x) (g u)
  have hψ : DifferentiableOn ℂ ψ (ball x r) := by
    exact ((innerSL ℂ (g x)).differentiable.comp_differentiableOn hg).const_mul c⁻¹
  have hψc : ContinuousOn ψ (closedBall x r) := by
    exact ((innerSL ℂ (g x)).continuous.comp_continuousOn hgc).const_mul c⁻¹
  have hψ₂ : ContDiffOn ℂ 2 ψ (ball x r) := hψ.contDiffOn_of_finiteDimensional isOpen_ball
  have hψs : ContDiffOn ℝ 2 (fun u ↦ ‖ψ u‖ ^ 2) (ball x r) :=
    (hψ₂.restrict_scalars ℝ).norm_sq ℝ
  have hψcont : ContinuousOn (fun u ↦ ‖ψ u‖ ^ 2) (closedBall x r) := by fun_prop
  have hmean : μ.real (ball x r) * ‖ψ x‖ ^ 2 ≤ ∫ u in ball x r, ‖ψ u‖ ^ 2 ∂μ :=
    mul_le_setIntegral_ball_of_laplacian_nonneg (μ := μ) (x₀ := x) (R := r) hψs hψcont
      fun u hu ↦ laplacian_norm_sq_nonneg
        ((hψ₂ u hu).contDiffAt (isOpen_ball.mem_nhds hu))
  have hψx : ‖ψ x‖ = ‖g x‖ := by
    have hc : 0 < ‖g x‖ := norm_pos_iff.mpr hx
    have hval : ψ x = (‖g x‖ : ℂ) := by
      dsimp [ψ, c]
      rw [inner_self_eq_norm_sq_to_K]
      field_simp [hc.ne']
      norm_cast
    rw [hval]
    simp
  have hψ_le (u : E) : ‖ψ u‖ ≤ ‖g u‖ := by
    have hc : 0 < ‖g x‖ := norm_pos_iff.mpr hx
    have hinner := norm_inner_le_norm (𝕜 := ℂ) (g x) (g u)
    calc
      ‖ψ u‖ = ‖g x‖⁻¹ * ‖⟪g x, g u⟫_ℂ‖ := by
        simp [ψ, c, innerSL_apply_apply, norm_inv]
      _ ≤ ‖g u‖ := calc
        _ ≤ ‖g x‖⁻¹ * (‖g x‖ * ‖g u‖) :=
          mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hc.le)
        _ = ‖g u‖ := by field_simp [hc.ne']
  have hint {φ : E → ℝ} (hφ : ContinuousOn φ (closedBall x r)) :
      IntegrableOn φ (ball x r) μ :=
    (hφ.integrableOn_compact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hcompare : (∫ u in ball x r, ‖ψ u‖ ^ 2 ∂μ) ≤
      ∫ u in ball x r, ‖g u‖ ^ 2 ∂μ := by
    have hgcont : ContinuousOn (fun u ↦ ‖g u‖ ^ 2) (closedBall x r) := by fun_prop
    apply setIntegral_mono_on (hint hψcont) (hint hgcont) measurableSet_ball
    intro u _
    exact pow_le_pow_left₀ (norm_nonneg _) (hψ_le u) 2
  rw [hψx] at hmean
  exact hmean.trans hcompare

end TauCeti
