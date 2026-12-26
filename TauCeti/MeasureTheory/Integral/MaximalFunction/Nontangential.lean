/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.MeasureTheory.Integral.MaximalFunction
-- Proof-only: `TauCeti.lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction`.
import TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel
-- Proof-only: additive Haar measures on finite-dimensional real spaces are negation-invariant.
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Nontangential bounds for radially decreasing kernels

Let `μ` be an additive Haar measure on a finite-dimensional real normed space `E` of dimension
`n`, and let `k : E → G` be a kernel dominated almost everywhere by a radially nonincreasing
profile `ρ : ℝ → ℝ≥0∞` on `[0, ∞)`, meaning `‖k z‖ₑ ≤ ρ ‖z‖` almost everywhere. For the dilated
kernel `k_ε z = (ε ^ n)⁻¹ • k (ε⁻¹ • z)` (`ε > 0`), any function `f : E → F` such that
`z ↦ ‖f z‖ₑ` is `μ`-a.e. measurable, and any aperture `α : ℝ`, this file extends the radial
maximal bound of `TauCeti.MeasureTheory.Integral.MaximalFunction.RadialKernel` to the
nontangential cone `dist y x ≤ α * ε`:

`∫⁻ z, ‖k_ε z‖ₑ * ‖f (y - z)‖ₑ ∂μ ≤ (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * M f x`

(`TauCeti.lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction_of_dist_le`),
where `M f` is the centred maximal function `TauCeti.maximalFunction`.

For a continuous bilinear map `L`, the convolution `k_ε ⋆[L, μ] f` satisfies the corresponding bound

`‖(k_ε ⋆[L, μ] f) y‖ₑ ≤ ‖L‖ₑ * ((∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * M f x)`

(`TauCeti.eNorm_convolution_dilation_le_eNorm_mul_lintegral_mul_maximalFunction_of_dist_le`).
Here `‖k ·‖ₑ` is assumed `μ`-a.e. measurable, while `f` is arbitrary.

When `ρ 0 ≠ ∞` and `∫⁻ z, ρ ‖z‖ ∂μ ≠ ∞`, finiteness of
the shifted-profile constant `∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ` is established in
`TauCeti.MeasureTheory.Integral.Radial.Shift`.

## Main declarations

* `TauCeti.lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction_of_dist_le`:
  nontangential `lintegral` bound for dilated kernels in the cone `dist y x ≤ α * ε`.
* `TauCeti.eNorm_convolution_dilation_le_eNorm_mul_lintegral_mul_maximalFunction_of_dist_le`:
  the same bound for the convolution of a dilated kernel with an arbitrary function.

## References

* E. M. Stein, *Harmonic Analysis: Real-Variable Methods, Orthogonality, and Oscillatory
  Integrals*, Princeton University Press, 1993, Chapter II, §2.1 and Chapter III, §1.1.
-/

public section

open MeasureTheory Metric Set Module
open scoped Convolution ENNReal

namespace TauCeti

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {ρ : ℝ → ℝ≥0∞}
  [ENorm F] [ENorm G] [SMul ℝ G] [ENormSMulClass ℝ G] {f : E → F} {k : E → G}

/-- **Nontangential bound for dilated kernels with a radially decreasing majorant.** If `ρ` is
nonincreasing on `[0, ∞)`, `‖k z‖ₑ ≤ ρ ‖z‖` almost everywhere, and `z ↦ ‖f z‖ₑ` is `μ`-a.e.
measurable, then for every `ε > 0`, every `α : ℝ`, and every `y` with `dist y x ≤ α * ε`,

`∫⁻ z, ‖(ε ^ n)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ ∂μ ≤ (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * M f x`,

where `n = finrank ℝ E`. -/
theorem lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction_of_dist_le
    (hρ : AntitoneOn ρ (Ici 0)) (hk : ∀ᵐ z ∂μ, ‖k z‖ₑ ≤ ρ ‖z‖)
    (hf : AEMeasurable (fun z => ‖f z‖ₑ) μ)
    {x y : E} {α ε : ℝ} (hε : 0 < ε) (hdist : dist y x ≤ α * ε) :
    ∫⁻ z, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ ∂μ ≤
      (∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * maximalFunction μ f x := by
  -- Handle the infinite-mass case first so the translated kernel is a.e. finite.
  by_cases hmass : ∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ = ∞
  · rw [hmass]
    by_cases hM : maximalFunction μ f x = 0
    · have hf0' : ∀ᵐ z ∂μ, ‖f (y - z)‖ₑ = 0 :=
        (Measure.measurePreserving_sub_left μ y).quasiMeasurePreserving.ae
          (TauCeti.ae_enorm_eq_zero_of_maximalFunction_eq_zero hf hM)
      rw [lintegral_congr_ae (g := fun _ => 0) (hf0'.mono fun _ hz => by simp [hz]), lintegral_zero]
      exact zero_le
    · rw [ENNReal.top_mul hM]; exact le_top
  have hρ'_anti : Antitone (fun s => ρ (max (s - α) 0)) := fun _ _ hab =>
    hρ (le_max_right _ _) (le_max_right _ _) (by gcongr)
  have hk' : ∀ᵐ u ∂μ, ‖k (ε⁻¹ • (y - x) + u)‖ₑ ≤ ρ (max (‖u‖ - α) 0) := by
    filter_upwards [(measurePreserving_add_left μ (ε⁻¹ • (y - x))).quasiMeasurePreserving.ae hk]
      with u hu
    refine hu.trans (hρ (le_max_right _ _) (norm_nonneg _) (max_le ?_ (norm_nonneg _)))
    have h1 : ‖ε⁻¹ • (y - x)‖ ≤ α := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le), inv_mul_le_iff₀ hε, ← dist_eq_norm]
      linarith
    linarith [norm_le_add_norm_add' (ε⁻¹ • (y - x)) u]
  have hfin : ∀ᵐ u ∂μ, ‖k (ε⁻¹ • (y - x) + u)‖ₑ ≠ ∞ := by
    filter_upwards [hk', ae_lt_top (hρ'_anti.measurable.comp measurable_norm) hmass] with u hu hlt
    exact (hu.trans_lt hlt).ne
  -- Reduce to a real-valued translated kernel and apply the radial dilation bound.
  set k₀ : E → ℝ := fun u => ‖k (ε⁻¹ • (y - x) + u)‖ₑ.toReal
  have hk₀ : ∀ᵐ u ∂μ, ‖k₀ u‖ₑ ≤ ρ (max (‖u‖ - α) 0) := by
    filter_upwards [hk'] with u hu
    rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le.trans hu
  have hshift : ∫⁻ z, ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ ∂μ =
      ∫⁻ w, ‖(ε ^ finrank ℝ E)⁻¹ • k₀ (ε⁻¹ • w)‖ₑ * ‖f (x - w)‖ₑ ∂μ := by
    rw [← lintegral_add_left_eq_self
      (fun z => ‖(ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)‖ₑ * ‖f (y - z)‖ₑ) (y - x)]
    refine lintegral_congr_ae ?_
    filter_upwards [(Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε.ne')).ae hfin]
      with w hw
    rw [smul_add, eNorm_smul, eNorm_smul, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hw]
    congr 3; abel_nf
  rw [hshift]
  exact lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction
    (hρ'_anti.antitoneOn _) hk₀ hf x hε

/-- **Nontangential bound for convolutions with dilated kernels.** Let `L` be a continuous bilinear
map and let `k` be a kernel such that `z ↦ ‖k z‖ₑ` is `μ`-a.e. measurable. If `ρ` is nonincreasing
on `[0, ∞)` and `‖k z‖ₑ ≤ ρ ‖z‖` almost everywhere, then for every function `f`, every `ε > 0`,
every `α : ℝ`, and every `y` with `dist y x ≤ α * ε`,

`‖(k_ε ⋆[L, μ] f) y‖ₑ ≤ ‖L‖ₑ * ((∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * M f x)`,

where `k_ε z = (ε ^ n)⁻¹ • k (ε⁻¹ • z)` and `n = finrank ℝ E`. No measurability of `f` is needed. -/
theorem eNorm_convolution_dilation_le_eNorm_mul_lintegral_mul_maximalFunction_of_dist_le
    {𝕜 E' V W : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace 𝕜 W]
    (L : E' →L[𝕜] V →L[𝕜] W) {k : E → E'} {f : E → V} (hρ : AntitoneOn ρ (Ici 0))
    (hk_meas : AEMeasurable (fun z => ‖k z‖ₑ) μ) (hk : ∀ᵐ z ∂μ, ‖k z‖ₑ ≤ ρ ‖z‖)
    {x y : E} {α ε : ℝ} (hε : 0 < ε) (hdist : dist y x ≤ α * ε) :
    ‖((fun z => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z)) ⋆[L, μ] f) y‖ₑ ≤
      ‖L‖ₑ * ((∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * maximalFunction μ f x) := by
  set kε : E → E' := fun z => (ε ^ finrank ℝ E)⁻¹ • k (ε⁻¹ • z) with hkε_def
  rw [convolution_def]
  by_cases hh : AEStronglyMeasurable (fun t => L (kε t) (f (y - t))) μ
  swap
  · simp [integral_undef fun h : Integrable _ μ => hh h.aestronglyMeasurable]
  have hkε : AEMeasurable (fun z => ‖kε z‖ₑ) μ := by
    simp only [hkε_def, eNorm_smul]
    exact (hk_meas.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul μ (inv_ne_zero hε.ne'))).const_mul _
  -- Replace `‖f ·‖ₑ` by an a.e. measurable minorant that gives the same norm of the integrand.
  set g : E → ℝ≥0∞ := fun z => ‖L (kε (y - z)) (f z)‖ₑ / (‖L‖ₑ * ‖kε (y - z)‖ₑ) with hg_def
  have hg_meas : AEMeasurable g μ := by
    simpa only [Function.comp_def, Pi.div_apply, sub_sub_cancel] using
      (hh.eNorm.div (hkε.const_mul ‖L‖ₑ)).comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left μ y).quasiMeasurePreserving
  have hg_le (z : E) : ‖g z‖ₑ ≤ ‖f z‖ₑ := ENNReal.div_le_of_le_mul' (L.le_opENorm₂ _ _)
  have hg_eq (t : E) : ‖L (kε t) (f (y - t))‖ₑ = ‖L‖ₑ * (‖kε t‖ₑ * ‖g (y - t)‖ₑ) := by
    rw [eNorm_eq_self, hg_def, ← mul_assoc]
    simp only [sub_sub_cancel]
    refine (ENNReal.mul_div_cancel' (fun h0 => ?_) fun htop => ?_).symm
    · exact le_antisymm ((L.le_opENorm₂ _ _).trans_eq (by rw [h0, zero_mul])) zero_le
    · exact absurd htop (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)
  calc ‖∫ t, L (kε t) (f (y - t)) ∂μ‖ₑ
      ≤ ∫⁻ t, ‖L (kε t) (f (y - t))‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
    _ = ‖L‖ₑ * ∫⁻ t, ‖kε t‖ₑ * ‖g (y - t)‖ₑ ∂μ := by
        simp_rw [hg_eq]
        exact lintegral_const_mul' _ _ eNorm_ne_top
    _ ≤ ‖L‖ₑ * ((∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * maximalFunction μ g x) := by
        gcongr
        exact lintegral_eNorm_dilation_mul_le_lintegral_mul_maximalFunction_of_dist_le
          hρ hk hg_meas.eNorm hε hdist
    _ ≤ ‖L‖ₑ * ((∫⁻ z, ρ (max (‖z‖ - α) 0) ∂μ) * maximalFunction μ f x) := by
        gcongr
        exact maximalFunction_mono_ae (.of_forall hg_le)

end TauCeti
