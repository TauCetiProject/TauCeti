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

variable (E p) in
/-- Spatial scaling of a velocity field, represented almost everywhere by `x ↦ l • f (l • x)`. -/
def navierStokesVelocityDilation (hl : 0 < l) :
    Lp E p (volume : Measure E) →L[ℝ] Lp E p (volume : Measure E) :=
  l ^ (1 - (Module.finrank ℝ E : ℝ) / p.toReal) •
    (volume.dilateLp (F := E) ℝ p l⁻¹ (inv_pos.mpr hl)).toLinearIsometry.toContinuousLinearMap

/-- The velocity dilation is the normalized spatial isometry times its amplitude factor. -/
theorem navierStokesVelocityDilation_apply (hl : 0 < l) (f : Lp E p (volume : Measure E)) :
    navierStokesVelocityDilation E p hl f = l ^ (1 - (Module.finrank ℝ E : ℝ) / p.toReal) •
      volume.dilateLp ℝ p l⁻¹ (inv_pos.mpr hl) f := by
  rw [navierStokesVelocityDilation, smul_apply]
  rfl

/-- The spatial scaling formula also holds with any representative of the velocity. -/
theorem coeFn_navierStokesVelocityDilation_of_ae_eq (hl : 0 < l)
    {f : Lp E p (volume : Measure E)} {g : E → E} (hf : f =ᵐ[volume] g) :
    ⇑(navierStokesVelocityDilation E p hl f) =ᵐ[volume] fun x ↦ l • g (l • x) := by
  let d := (Module.finrank ℝ E : ℝ) / p.toReal
  have hfac : l ^ (1 - d) * (l⁻¹) ^ (-d) = l := by
    rw [Real.inv_rpow hl.le, ← Real.rpow_neg hl.le, neg_neg, ← Real.rpow_add hl,
      sub_add_cancel, Real.rpow_one]
  have h := Measure.coeFn_dilateLp_of_ae_eq (𝕜 := ℝ) (inv_pos.mpr hl) hf
  filter_upwards [Lp.coeFn_smul (l ^ (1 - d)) (volume.dilateLp ℝ p l⁻¹ (inv_pos.mpr hl) f),
    h] with x hx hy
  rw [navierStokesVelocityDilation_apply]
  rw [hx, Pi.smul_apply, hy, smul_smul, inv_inv, hfac]

/-- At the critical exponent, scaling preserves the norm of the initial datum. -/
theorem norm_navierStokesVelocityDilation (hd : (Module.finrank ℝ E : ℝ≥0∞) = p)
    (hl : 0 < l) (f : Lp E p (volume : Measure E)) :
    ‖navierStokesVelocityDilation E p hl f‖ = ‖f‖ := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hn : (Module.finrank ℝ E : ℝ) ≠ 0 := by
    intro h
    have h' : Module.finrank ℝ E = 0 := by exact_mod_cast h
    simp [← hd, h'] at hp
  have hreal : p.toReal = (Module.finrank ℝ E : ℝ) := by simp [← hd]
  simp [navierStokesVelocityDilation, hreal, div_self hn]

/-- The auxiliary path with time weight `(1 - d/r)/2` transforms by an isometry. -/
theorem rpow_smul_navierStokesVelocityDilation (hl : 0 < l) {t : ℝ} (ht : 0 ≤ t)
    (f : Lp E r (volume : Measure E)) :
    t ^ ((1 - (Module.finrank ℝ E : ℝ) / r.toReal) / 2) • navierStokesVelocityDilation E r hl f =
      volume.dilateLp ℝ r l⁻¹ (inv_pos.mpr hl)
        ((l ^ 2 * t) ^ ((1 - (Module.finrank ℝ E : ℝ) / r.toReal) / 2) • f) := by
  let a := 1 - (Module.finrank ℝ E : ℝ) / r.toReal
  have hpow : (l ^ 2) ^ (a / 2) = l ^ a := by
    rw [← Real.rpow_natCast l 2, ← Real.rpow_mul hl.le]
    congr 1
    push_cast
    ring
  rw [navierStokesVelocityDilation_apply]
  rw [map_smul, smul_smul, Real.mul_rpow (sq_nonneg l) ht, hpow, mul_comm]

/-- Continuity of the scale-invariant weighted path transfers to the rescaled time interval. -/
theorem continuousOn_rpow_smul_navierStokesVelocityDilation (hl : 0 < l) {T : ℝ}
    {u : ℝ → Lp E r (volume : Measure E)} :
    ContinuousOn (fun t ↦ t ^ ((1 - (Module.finrank ℝ E : ℝ) / r.toReal) / 2) • u t) (Icc 0 T) →
    ContinuousOn (fun t ↦ t ^ ((1 - (Module.finrank ℝ E : ℝ) / r.toReal) / 2) •
      navierStokesVelocityDilation E r hl (u (l ^ 2 * t)))
      (Icc 0 (T / l ^ 2)) := by
  intro hu
  have hmap : MapsTo (fun t : ℝ ↦ l ^ 2 * t) (Icc 0 (T / l ^ 2)) (Icc 0 T) := fun t ht ↦
    ⟨mul_nonneg (sq_nonneg l) ht.1, by
      simpa only [mul_comm] using (le_div_iff₀ (sq_pos_of_pos hl)).mp ht.2⟩
  exact (((volume.dilateLp (F := E) ℝ r l⁻¹ (inv_pos.mpr hl)).continuous.comp_continuousOn
    (hu.comp (by fun_prop) hmap))).congr fun t ht ↦
      rpow_smul_navierStokesVelocityDilation hl ht.1 _

/-- Velocity dilation commutes with the interval integral, including when the totalized
integral is zero because the integrand is nonintegrable. -/
private theorem intervalIntegral_navierStokesVelocityDilation (hl : 0 < l) (a b : ℝ)
    (f : ℝ → Lp E r (volume : Measure E)) :
    (∫ s in a..b, navierStokesVelocityDilation E r hl (f s)) =
      navierStokesVelocityDilation E r hl (∫ s in a..b, f s) := by
  let D := ((volume : Measure E).dilateLp (F := E) ℝ r l⁻¹ (inv_pos.mpr hl)).toLinearIsometry
  simp only [navierStokesVelocityDilation_apply]
  rw [intervalIntegral.integral_smul]
  congr 1
  exact D.intervalIntegral_comp_comm f

variable [ENNReal.HolderTriple r r p]

/-- The scaled quadratic velocity tensor has spatial weight two. -/
theorem coeFn_tensorLpL_navierStokesVelocityDilation (hl : 0 < l)
    (u v : Lp E r (volume : Measure E)) :
    ⇑(tensorLpL p (navierStokesVelocityDilation E r hl u) (navierStokesVelocityDilation E r hl v))
      =ᵐ[volume] fun x ↦ l ^ 2 • tensorLpL p u v (l • x) := by
  have h := (Measure.quasiMeasurePreserving_smul (volume : Measure E) hl.ne').ae_eq_comp
    (coeFn_tensorLpL (p := p) u v)
  filter_upwards [coeFn_tensorLpL (p := p) (navierStokesVelocityDilation E r hl u)
    (navierStokesVelocityDilation E r hl v),
    coeFn_navierStokesVelocityDilation_of_ae_eq hl (EventuallyEq.refl _ (u : E → E)),
    coeFn_navierStokesVelocityDilation_of_ae_eq hl (EventuallyEq.refl _ (v : E → E)),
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
      (tensorLpL p (navierStokesVelocityDilation E r hl u)
        (navierStokesVelocityDilation E r hl v)) =
      l ^ 2 • navierStokesVelocityDilation E q hl
        (oseenConvolutionL hpq (l ^ 2 * s) (tensorLpL p u v)) := by
  let F := oseenConvolutionL hpq (l ^ 2 * s) (tensorLpL p u v)
  have h := coeFn_oseenConvolutionL_of_ae_eq_comp_smul (t := s) hpq hl
    (coeFn_tensorLpL_navierStokesVelocityDilation hl u v)
  apply Lp.ext
  filter_upwards [h, Lp.coeFn_smul (l ^ 2) (navierStokesVelocityDilation E q hl F),
    coeFn_navierStokesVelocityDilation_of_ae_eq hl (EventuallyEq.refl _ (F : E → E))]
    with x hx hy hz
  rw [hx, hy, Pi.smul_apply, hz, smul_smul]

/-- The quadratic Duhamel term transforms as a velocity when both input paths are
rescaled in space and time. -/
theorem oseenDuhamel_navierStokesVelocityDilation (hpq : p ≤ q) (hl : 0 < l) (ν t : ℝ)
    (u v : ℝ → Lp E r (volume : Measure E)) :
    oseenDuhamel hpq ν (fun s ↦ navierStokesVelocityDilation E r hl (u (l ^ 2 * s)))
        (fun s ↦ navierStokesVelocityDilation E r hl (v (l ^ 2 * s))) t =
      navierStokesVelocityDilation E q hl (oseenDuhamel hpq ν u v (l ^ 2 * t)) := by
  let F := fun s ↦ oseenConvolutionL hpq (ν * (l ^ 2 * t - s)) (tensorLpL p (u s) (v s))
  simp only [oseenDuhamel_def, oseenConvolutionL_tensorLpL_velocityDilation]
  have htime (s : ℝ) : l ^ 2 * (ν * (t - s)) = ν * (l ^ 2 * t - l ^ 2 * s) := by ring
  simp only [htime]
  -- Fold the rescaled integrand to use the same function on both sides of interval substitution.
  change (∫ s in 0..t, l ^ 2 • navierStokesVelocityDilation E q hl (F (l ^ 2 * s))) =
    navierStokesVelocityDilation E q hl (∫ s in 0..l ^ 2 * t, F s)
  rw [intervalIntegral.integral_smul,
    intervalIntegral.smul_integral_comp_mul_left
      (fun s ↦ navierStokesVelocityDilation E q hl (F s)),
    mul_zero, intervalIntegral_navierStokesVelocityDilation]

omit [ENNReal.HolderTriple r r p] in
/-- Heat evolution commutes with velocity dilation after rescaling its time by the square. -/
theorem heatSemigroup_realOperator_navierStokesVelocityDilation (hp : p ≠ ∞) (hl : 0 < l)
    (s : ℝ) (a : Lp E p (volume : Measure E)) :
    (heatSemigroup hp).realOperator s (navierStokesVelocityDilation E p hl a) =
      navierStokesVelocityDilation E p hl ((heatSemigroup hp).realOperator (l ^ 2 * s) a) := by
  by_cases hs : 0 < s
  · apply Lp.ext
    have h := coeFn_heatConvolutionL_of_ae_eq_comp_smul (t := s) (le_refl p) hl
      (coeFn_navierStokesVelocityDilation_of_ae_eq hl (EventuallyEq.refl _ (a : E → E)))
    have hscaled := heatConvolutionL_ae_eq_realOperator hp (le_refl p)
      (mul_pos (sq_pos_of_pos hl) hs) a
    exact (heatConvolutionL_ae_eq_realOperator hp (le_refl p) hs _).symm.trans <| h.trans
      (coeFn_navierStokesVelocityDilation_of_ae_eq hl hscaled.symm).symm
  · rw [(heatSemigroup hp).realOperator_of_nonpos_apply (le_of_not_gt hs),
      (heatSemigroup hp).realOperator_of_nonpos_apply
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) (le_of_not_gt hs))]

/-- Parabolic dilation of a mild solution, with scaled initial velocity and final time. -/
theorem IsNavierStokesMildSolution.velocityDilation {p₀ : ℝ≥0∞} [Fact (1 ≤ p₀)] {hp₀ : p₀ ≠ ∞}
    {ν T : ℝ} {a : Lp E p₀ (volume : Measure E)} {u : ℝ → Lp E r (volume : Measure E)}
    (hu : IsNavierStokesMildSolution p hp₀ ν T a u) (hl : 0 < l) :
    IsNavierStokesMildSolution p hp₀ ν (T / l ^ 2) (navierStokesVelocityDilation E p₀ hl a)
      (fun t ↦ navierStokesVelocityDilation E r hl (u (l ^ 2 * t))) := by
  rw [isNavierStokesMildSolution_iff hp₀] at hu ⊢
  intro t ht
  have ht' : l ^ 2 * t ∈ Ioc 0 T := ⟨mul_pos (sq_pos_of_pos hl) ht.1,
    by simpa only [mul_comm] using (le_div_iff₀ (sq_pos_of_pos hl)).mp ht.2⟩
  rw [oseenDuhamel_navierStokesVelocityDilation,
    heatSemigroup_realOperator_navierStokesVelocityDilation,
    show l ^ 2 * (ν * t) = ν * (l ^ 2 * t) by ring]
  let H := (heatSemigroup hp₀).realOperator (ν * (l ^ 2 * t)) a
  let B := oseenDuhamel (ENNReal.HolderTriple.le r r p) ν u u (l ^ 2 * t)
  filter_upwards [coeFn_navierStokesVelocityDilation_of_ae_eq hl (hu _ ht'),
    coeFn_navierStokesVelocityDilation_of_ae_eq hl (EventuallyEq.refl _ (H : E → E)),
    coeFn_navierStokesVelocityDilation_of_ae_eq hl (EventuallyEq.refl _ (B : E → E))]
    with x hx hH hB
  rw [Pi.sub_apply]
  rw [hH, hB, ← smul_sub]
  exact hx

end TauCeti
