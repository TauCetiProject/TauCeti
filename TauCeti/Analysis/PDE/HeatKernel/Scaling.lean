/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.OffDiagonal
public import TauCeti.Analysis.Convolution.Dilation
public import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Spatial dilation of the heat convolution
-/

public section

namespace TauCeti

open MeasureTheory ContinuousLinearMap Filter
open scoped Convolution ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  {r t c : ℝ}

/-- A spatial dilation of the data by `r` replaces heat time `t` by `r²t` in the
representative of the output. -/
theorem coeFn_heatConvolutionL_of_ae_eq_comp_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hpq : p ≤ q) (hr : 0 < r)
    {f g : Lp F p (volume : Measure E)} (hg : g =ᵐ[volume] fun x ↦ c • f (r • x)) :
    heatConvolutionL hpq t g =ᵐ[volume] fun x ↦ c • heatConvolutionL hpq (r ^ 2 * t) f (r • x) := by
  by_cases ht : 0 < t
  swap
  · rw [heatConvolutionL_of_nonpos hpq (le_of_not_gt ht),
      heatConvolutionL_of_nonpos hpq
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (le_of_not_gt ht))]
    exact Lp.coeFn_zero_ae_eq_comp_smul hr.ne' c
  have hk (z : E) : heatKernel t z = r ^ Module.finrank ℝ E • heatKernel (r ^ 2 * t) (r • z) := by
    rw [heatKernel_mul_eq_mul_heatKernel_smul (sq_nonneg r), Real.sqrt_sq hr.le,
      inv_smul_smul₀ hr.ne', smul_eq_mul, inv_pow]
    field_simp
  filter_upwards [coeFn_heatConvolutionL hpq ht g,
    (Measure.quasiMeasurePreserving_smul volume hr.ne').ae_eq_comp
      (coeFn_heatConvolutionL hpq (mul_pos (sq_pos_of_pos hr) ht) f)] with x hx hy
  rw [hx, convolution_comp_dilation (lsmul ℝ ℝ) hr _ c hk hg x]
  dsimp only [Function.comp_apply] at hy
  rw [hy]
  congr 1
  field_simp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {l : ℝ}

variable (E F p) in
/-- Spatial scaling of an `Lᵖ` field, represented almost everywhere by `x ↦ l • f (l • x)`. -/
noncomputable def parabolicDilation (hl : 0 < l) :
    Lp F p (volume : Measure E) →L[ℝ] Lp F p (volume : Measure E) :=
  l ^ (1 - (Module.finrank ℝ E : ℝ) / p.toReal) •
    (volume.dilateLp (F := F) ℝ p l⁻¹ (inv_pos.mpr hl)).toLinearIsometry.toContinuousLinearMap

/-- The parabolic dilation is the normalized spatial isometry times its amplitude factor. -/
theorem parabolicDilation_apply (hl : 0 < l) (f : Lp F p (volume : Measure E)) :
    parabolicDilation E p F hl f = l ^ (1 - (Module.finrank ℝ E : ℝ) / p.toReal) •
      volume.dilateLp ℝ p l⁻¹ (inv_pos.mpr hl) f := by
  simp only [parabolicDilation, smul_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry]

/-- The spatial scaling formula also holds with any representative of the field. -/
theorem coeFn_parabolicDilation_of_ae_eq (hl : 0 < l)
    {f : Lp F p (volume : Measure E)} {g : E → F} (hf : f =ᵐ[volume] g) :
    ⇑(parabolicDilation E p F hl f) =ᵐ[volume] fun x ↦ l • g (l • x) := by
  let d := (Module.finrank ℝ E : ℝ) / p.toReal
  have hfac : l ^ (1 - d) * (l⁻¹) ^ (-d) = l := by
    simp [Real.inv_rpow hl.le, ← Real.rpow_neg hl.le, ← Real.rpow_add hl]
  have h := Measure.coeFn_dilateLp_of_ae_eq (𝕜 := ℝ) (inv_pos.mpr hl) hf
  filter_upwards [Lp.coeFn_smul (l ^ (1 - d)) (volume.dilateLp ℝ p l⁻¹ (inv_pos.mpr hl) f),
    h] with x hx hy
  rw [parabolicDilation_apply]
  rw [hx, Pi.smul_apply, hy, smul_smul, inv_inv, hfac]

/-- The norm scales by the amplitude factor of parabolic dilation. -/
theorem norm_parabolicDilation (hl : 0 < l) (f : Lp F p (volume : Measure E)) :
    ‖parabolicDilation E p F hl f‖ = l ^ (1 - (Module.finrank ℝ E : ℝ) / p.toReal) * ‖f‖ := by
  simp [parabolicDilation_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hl.le _)]

variable [CompleteSpace F]

/-- Heat evolution commutes with parabolic dilation after rescaling its time by the square. -/
theorem heatSemigroup_realOperator_parabolicDilation (hp : p ≠ ∞) (hl : 0 < l)
    (s : ℝ) (a : Lp F p (volume : Measure E)) :
    (heatSemigroup hp).realOperator s (parabolicDilation E p F hl a) =
      parabolicDilation E p F hl ((heatSemigroup hp).realOperator (l ^ 2 * s) a) := by
  by_cases hs : 0 < s
  · apply Lp.ext
    have h := coeFn_heatConvolutionL_of_ae_eq_comp_smul (t := s) (le_refl p) hl
      (coeFn_parabolicDilation_of_ae_eq hl (EventuallyEq.refl _ (a : E → F)))
    have hscaled := heatConvolutionL_ae_eq_realOperator hp (le_refl p)
      (mul_pos (sq_pos_of_pos hl) hs) a
    exact (heatConvolutionL_ae_eq_realOperator hp (le_refl p) hs _).symm.trans <| h.trans
      (coeFn_parabolicDilation_of_ae_eq hl hscaled.symm).symm
  · rw [(heatSemigroup hp).realOperator_of_nonpos_apply (le_of_not_gt hs),
      (heatSemigroup hp).realOperator_of_nonpos_apply
        (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) (le_of_not_gt hs))]

end TauCeti
