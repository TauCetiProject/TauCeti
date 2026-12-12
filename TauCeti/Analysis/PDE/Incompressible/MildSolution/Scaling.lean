/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.MildSolution.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Scaling
public import TauCeti.Analysis.PDE.Incompressible.OseenKernel.Scaling

/-!
# Parabolic scaling of the Navier–Stokes velocity

The spatial action on velocity is `f(x) ↦ λ f(λ x)`. This action is isometric at the
critical Lebesgue exponent and acts on time-dependent fields with time change `t ↦ λ² t`.
-/

public section

noncomputable section

namespace TauCeti

open Filter MeasureTheory Set
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p r : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ r)]
  {l : ℝ}

variable [ENNReal.HolderTriple r r p]

/-- The scaled quadratic velocity tensor has spatial weight two. -/
theorem coeFn_tensorLpL_parabolicDilation (hl : 0 < l)
    (u v : Lp E r (volume : Measure E)) :
    ⇑(tensorLpL p (parabolicDilation E r E hl u) (parabolicDilation E r E hl v))
      =ᵐ[volume] fun x ↦ l ^ 2 • tensorLpL p u v (l • x) := by
  have h := (Measure.quasiMeasurePreserving_smul (volume : Measure E) hl.ne').ae_eq_comp
    (coeFn_tensorLpL (p := p) u v)
  filter_upwards [coeFn_tensorLpL (p := p) (parabolicDilation E r E hl u)
    (parabolicDilation E r E hl v),
    coeFn_parabolicDilation_of_ae_eq hl (EventuallyEq.refl _ (u : E → E)),
    coeFn_parabolicDilation_of_ae_eq hl (EventuallyEq.refl _ (v : E → E)),
    h] with x hx hu hv huv
  simp only [Function.comp_apply] at huv
  rw [hx, hu, hv, huv]
  simp [map_smul, smul_apply, smul_smul, sq]

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- Scaling a quadratic forcing term contributes the square of the time-change factor's
spatial scale in addition to the velocity scaling. -/
private theorem oseenConvolutionL_tensorLpL_velocityDilation (hpq : p ≤ q) (hl : 0 < l)
    (s : ℝ) (u v : Lp E r (volume : Measure E)) :
    oseenConvolutionL hpq s
      (tensorLpL p (parabolicDilation E r E hl u)
        (parabolicDilation E r E hl v)) =
      l ^ 2 • parabolicDilation E q E hl
        (oseenConvolutionL hpq (l ^ 2 * s) (tensorLpL p u v)) := by
  let F := oseenConvolutionL hpq (l ^ 2 * s) (tensorLpL p u v)
  have h := coeFn_oseenConvolutionL_of_ae_eq_comp_smul (t := s) hpq hl
    (coeFn_tensorLpL_parabolicDilation hl u v)
  apply Lp.ext
  filter_upwards [h, Lp.coeFn_smul (l ^ 2) (parabolicDilation E q E hl F),
    coeFn_parabolicDilation_of_ae_eq hl (EventuallyEq.refl _ (F : E → E))]
    with x hx hy hz
  rw [hx, hy, Pi.smul_apply, hz, smul_smul]

/-- The quadratic Duhamel term transforms as a velocity when both input paths are
rescaled in space and time. -/
theorem oseenDuhamel_parabolicDilation (hpq : p ≤ q) (hl : 0 < l) (ν t : ℝ)
    (u v : ℝ → Lp E r (volume : Measure E)) :
    oseenDuhamel hpq ν (fun s ↦ parabolicDilation E r E hl (u (l ^ 2 * s)))
        (fun s ↦ parabolicDilation E r E hl (v (l ^ 2 * s))) t =
      parabolicDilation E q E hl (oseenDuhamel hpq ν u v (l ^ 2 * t)) := by
  let F := fun s ↦ oseenConvolutionL hpq (ν * (l ^ 2 * t - s)) (tensorLpL p (u s) (v s))
  simp only [oseenDuhamel_def, oseenConvolutionL_tensorLpL_velocityDilation]
  have htime (s : ℝ) : l ^ 2 * (ν * (t - s)) = ν * (l ^ 2 * t - l ^ 2 * s) := by ring
  simp only [htime]
  -- Fold the rescaled integrand to use the same function on both sides of interval substitution.
  change (∫ s in 0..t, l ^ 2 • parabolicDilation E q E hl (F (l ^ 2 * s))) =
    parabolicDilation E q E hl (∫ s in 0..l ^ 2 * t, F s)
  rw [intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_left
      (fun s ↦ parabolicDilation E q E hl (F s)),
    mul_zero, intervalIntegral_parabolicDilation]

/-- Parabolic dilation of a mild solution, with scaled initial velocity and final time. -/
theorem IsNavierStokesMildSolution.velocityDilation {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)] {hp₀ : p₀ ≠ ∞}
    {ν T : ℝ} {a : Lp E p₀ (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hp₀ ν T a u) (hl : 0 < l) :
    IsNavierStokesMildSolution p hp₀ ν (T / l ^ 2) (parabolicDilation E p₀ E hl a)
      (fun t ↦ parabolicDilation E r E hl (u (l ^ 2 * t))) := by
  rw [isNavierStokesMildSolution_iff hp₀] at hu ⊢
  intro t ht
  have ht' : l ^ 2 * t ∈ Ioc 0 T := ⟨mul_pos (sq_pos_of_pos hl) ht.1,
    by simpa only [mul_comm] using (le_div_iff₀ (sq_pos_of_pos hl)).mp ht.2⟩
  rw [oseenDuhamel_parabolicDilation,
    heatSemigroup_realOperator_parabolicDilation,
    show l ^ 2 * (ν * t) = ν * (l ^ 2 * t) by ring]
  let H := (heatSemigroup hp₀).realOperator (ν * (l ^ 2 * t)) a
  let B := oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u (l ^ 2 * t)
  filter_upwards [coeFn_parabolicDilation_of_ae_eq hl (hu _ ht'),
    coeFn_parabolicDilation_of_ae_eq hl (EventuallyEq.refl _ (H : E → E)),
    coeFn_parabolicDilation_of_ae_eq hl (EventuallyEq.refl _ (B : E → E))]
    with x hx hH hB
  rw [Pi.sub_apply]
  rw [hH, hB, ← smul_sub]
  exact hx

end TauCeti
