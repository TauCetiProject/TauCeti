/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Extrapolation.Algorithm
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# Abstract Rubio de Francia extrapolation from `p₀ = 1`

Proves `TauCeti.eLpNorm_rubioDeFrancia_le` (majorant `Lᵖ` bound) and **abstract operator Rubio de
Francia extrapolation** from `p₀ = 1` to `1 < p < ∞` (`lintegral_rpow_mul_le_of_extrapolation_one`),
after Rubio de Francia (1984) and Cruz-Uribe–Martell–Pérez (*Weights, Extrapolation...*, 2011).
-/

public section
namespace TauCeti

open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- **The `Lᵖ` norm bound for the Rubio de Francia majorant.** If `1 ≤ p`, `M` preserves a.e.
measurability with `eLpNorm (M u) p ν ≤ C * eLpNorm u p ν` for all a.e.-measurable `u`, and `h`
is a.e.-measurable, then `eLpNorm (rubioDeFrancia M C h) p ν ≤ 2 * eLpNorm h p ν`. -/
theorem eLpNorm_rubioDeFrancia_le {ν : Measure X} {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hM : ∀ u, AEMeasurable u ν → AEMeasurable (M u) ν) {p : ℝ≥0∞} (hp : 1 ≤ p) {C : ℝ≥0∞}
    (hbound : ∀ u, AEMeasurable u ν → eLpNorm (M u) p ν ≤ C * eLpNorm u p ν)
    {h : X → ℝ≥0∞} (hh : AEMeasurable h ν) :
    eLpNorm (rubioDeFrancia M C h) p ν ≤ 2 * eLpNorm h p ν := by
  have hiter (k) := Function.Iterate.rec (fun u ↦ AEMeasurable u ν) hh hM k
  have hbd (k : ℕ) : eLpNorm (M^[k] h) p ν ≤ C ^ k * eLpNorm h p ν := Nat.rec (by simp)
    (fun k ih ↦ by rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
                   exact (hbound _ (hiter k)).trans (by gcongr)) k
  have hc : (2 * C)⁻¹ * C ≤ 2⁻¹ := by
    rw [ENNReal.le_inv_iff_mul_le, mul_assoc, mul_comm C]; exact ENNReal.inv_mul_le_one _
  rw [funext (rubioDeFrancia_apply M C h)]
  refine (eLpNorm_tsum_le (fun k ↦ (hiter k).const_mul _) hp).trans <|
    (tsum_le_tsum (g := fun k ↦ (2⁻¹ : ℝ≥0∞) ^ k * eLpNorm h p ν) fun k ↦ ?_).trans_eq ?_
  · rw [eLpNorm_const_mul_ennreal (hiter k).aestronglyMeasurable]
    exact (mul_le_mul_right (hbd k) _).trans (by dsimp only; rw [← mul_assoc, ← mul_pow]; gcongr)
  · rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two]

variable {μ : Measure X} {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
  (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ) {p q : ℝ} (hpq : p.HolderConjugate q)
  {w : X → ℝ≥0∞} (hw : AEMeasurable w μ) (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
  {K₂ : ℝ≥0∞} (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
    eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
      K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
  {f : X → ℝ≥0∞} (hf : AEMeasurable f μ)
include hM_meas hpq hw hw_pos hw_top hM_dual hf

/-- A.e. finiteness and weighted Hölder bound for the dual Rubio de Francia majorant. -/
private theorem lintegral_mul_rubioDeFrancia_dual_le {A : ℝ≥0∞}
    (hI : ∫⁻ x, (f x / A) ^ p * w x ∂μ = 1) :
    (∀ᵐ x ∂μ, rubioDeFrancia M K₂ (fun y ↦ (f y / A) ^ (p - 1) * w y) x < ∞) ∧
    ∀ u, AEMeasurable u μ → ∫⁻ x, u x * rubioDeFrancia M K₂ (fun y ↦
      (f y / A) ^ (p - 1) * w y) x ∂μ ≤ (∫⁻ x, u x ^ p * w x ∂μ) ^ (1 / p) * 2 := by
  set σ : X → ℝ≥0∞ := fun x ↦ w x ^ (1 - q); set h₂ : X → ℝ≥0∞ := fun x ↦ (f x / A) ^ (p - 1) * w x
  have hσ : AEMeasurable σ μ := hw.pow_const _; have hac := withDensity_absolutelyContinuous μ σ
  have hh₂ : AEMeasurable h₂ μ := ((hf.div_const A).pow_const _).mul hw
  have hH₂ : AEMeasurable (rubioDeFrancia M K₂ h₂) μ := aemeasurable_rubioDeFrancia hM_meas K₂ hh₂
  have hrew {v} (hv : AEMeasurable v μ) : eLpNorm v (ENNReal.ofReal q) (μ.withDensity σ) =
      (∫⁻ x, v x ^ q * σ x ∂μ) ^ (1 / q) := by
    simp [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
      ENNReal.ofReal_ne_top (hv.mono_ac hac).aestronglyMeasurable, ENNReal.toReal_ofReal
      hpq.symm.pos.le, lintegral_withDensity_eq_lintegral_mul₀ hσ (hv.pow_const q), mul_comm (σ _)]
  have hh₂_norm : ∫⁻ x, h₂ x ^ q * σ x ∂μ = 1 := (lintegral_congr_ae <| by
    filter_upwards [hw_pos, hw_top] with x h0 ht
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.pos.le, ← ENNReal.rpow_mul, mul_assoc,
      ← ENNReal.rpow_add _ _ h0.ne' ht, hpq.sub_one_mul_conj, add_sub_cancel,
      ENNReal.rpow_one]).trans hI
  have hH₂_norm : (∫⁻ x, rubioDeFrancia M K₂ h₂ x ^ q * σ x ∂μ) ^ (1 / q) ≤ 2 := by
    have hac' := withDensity_absolutelyContinuous' hσ
      ((hw_pos.and hw_top).mono fun _ ⟨h0, ht⟩ ↦ (ENNReal.rpow_pos h0 ht).ne')
    have hle := eLpNorm_rubioDeFrancia_le (fun v hv ↦ (hM_meas v (hv.mono_ac hac')).mono_ac hac)
      (ENNReal.one_le_ofReal.mpr hpq.symm.lt.le) hM_dual (hh₂.mono_ac hac)
    rwa [hrew hH₂, hrew hh₂, hh₂_norm, ENNReal.one_rpow, mul_one] at hle
  refine ⟨?_, fun u hu ↦ (lintegral_congr_ae ?_).le.trans
    ((ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hu.mul (hw.pow_const (1 / p)))
      (hH₂.mul (hw.pow_const (-(1 / p))))).trans ?_)⟩
  · have hlt : ∫⁻ x, rubioDeFrancia M K₂ h₂ x ^ q * σ x ∂μ ≠ ∞ := fun h ↦ absurd (by
      rwa [h, ENNReal.top_rpow_of_pos (one_div_pos.mpr hpq.symm.pos)] at hH₂_norm) (by norm_num)
    filter_upwards [ae_lt_top' ((hH₂.pow_const q).mul hσ) hlt, hw_pos, hw_top] with x hx h0 ht
    exact (ENNReal.rpow_lt_top_iff_of_pos hpq.symm.pos).mp
      (ENNReal.lt_top_of_mul_ne_top_left hx.ne (ENNReal.rpow_pos h0 ht).ne')
  · filter_upwards [hw_pos, hw_top] with x h0 ht
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm,
      ← ENNReal.rpow_add _ _ h0.ne' ht, add_neg_cancel, ENNReal.rpow_zero, mul_one]
  · have hexp : -(1 / p) * q = 1 - q := by
      rw [neg_mul, one_div, inv_mul_eq_div, hpq.symm.div_conj_eq_sub_one]; ring
    simp_rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le,
      ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.pos.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hpq.pos.ne', ENNReal.rpow_one, hexp]; gcongr

/-- **Abstract Rubio de Francia operator extrapolation from `p₀ = 1` to `1 < p < ∞`.** For Hölder
conjugates `p, q`, a.e.-measurable, a.e. positive finite `w`, a.e.-measurable `f, g`, and
countably subadditive, sub-homogeneous `M` preserving a.e. measurability and bounded on
`L^q(μ.withDensity (w ^ (1 - q)))` with `K₂ ∈ (0, ∞)`, if `∫⁻ f * v ≤ N * ∫⁻ g * v` for all
a.e.-measurable, a.e.-finite `v` with `A₁`-type bound `M v ≤ (2 * K₂) * v` and `∫⁻ f * v ≠ ∞`,
then `∫⁻ f ^ p * w ≤ (2 * N) ^ p * ∫⁻ g ^ p * w` whenever `∫⁻ f ^ p * w ≠ ∞`. -/
theorem lintegral_rpow_mul_le_of_extrapolation_one
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞), c ≠ ∞ → AEMeasurable u μ →
      ∀ x, M (fun y ↦ c * u y) x ≤ c * M u x)
    {N : ℝ≥0∞} (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞) {g : X → ℝ≥0∞} (hg : AEMeasurable g μ)
    (hextrap : ∀ v : X → ℝ≥0∞, AEMeasurable v μ → (∀ᵐ x ∂μ, v x < ∞) →
      (∀ x, M v x ≤ (2 * K₂) * v x) → ∫⁻ x, f x * v x ∂μ ≠ ∞ →
      ∫⁻ x, f x * v x ∂μ ≤ N * ∫⁻ x, g x * v x ∂μ)
    (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, f x ^ p * w x ∂μ ≤ (2 * N) ^ p * ∫⁻ x, g x ^ p * w x ∂μ := by
  rcases eq_or_ne (∫⁻ x, f x ^ p * w x ∂μ) 0 with hI0 | hI0; · simp [hI0]
  set A := (∫⁻ x, f x ^ p * w x ∂μ) ^ (1 / p)
  have hA0 : A ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hfin).ne'
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpq.pos.le) hfin
  have hI_norm : ∫⁻ x, (f x / A) ^ p * w x ∂μ = 1 := by
    rw [show (fun x ↦ (f x / A) ^ p * w x) = fun x ↦ (∫⁻ y, f y ^ p * w y ∂μ)⁻¹ * (f x ^ p * w x)
      from funext fun x ↦ by dsimp only [A]; rw [ENNReal.div_eq_inv_mul,
        ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le, ENNReal.inv_rpow, one_div,
        ENNReal.rpow_inv_rpow hpq.pos.ne', mul_assoc],
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hI0), ENNReal.inv_mul_cancel hI0 hfin]
  set h₂ : X → ℝ≥0∞ := fun x ↦ (f x / A) ^ (p - 1) * w x
  have hh₂ : AEMeasurable h₂ μ := ((hf.div_const A).pow_const _).mul hw
  have ⟨hH₂_fin, hH₂_mul⟩ :=
    lintegral_mul_rubioDeFrancia_dual_le hM_meas hpq hw hw_pos hw_top hM_dual hf hI_norm
  have hA_le : A ≤ (2 * N) * (∫⁻ x, g x ^ p * w x ∂μ) ^ (1 / p) := calc
    A ≤ ∫⁻ x, f x * rubioDeFrancia M K₂ h₂ x ∂μ := by
        rw [← mul_one A, ← hI_norm, ← lintegral_const_mul' A _ hAtop]
        refine lintegral_mono fun x ↦ ?_
        have hpow : (f x / A) ^ p = (f x / A) * (f x / A) ^ (p - 1) := by
          simpa [add_sub_cancel] using ENNReal.rpow_add_of_nonneg 1 (p - 1) zero_le_one
            (sub_nonneg.mpr hpq.lt.le)
        rw [hpow, ← mul_assoc, ← mul_assoc, ENNReal.mul_div_cancel hA0 hAtop, mul_assoc]
        exact mul_le_mul_right (le_rubioDeFrancia M K₂ h₂ x) _
    _ ≤ N * ∫⁻ x, g x * rubioDeFrancia M K₂ h₂ x ∂μ := hextrap _ (aemeasurable_rubioDeFrancia
        hM_meas K₂ hh₂) hH₂_fin (apply_rubioDeFrancia_le hM_meas hsub hhom hK₂0 hK₂top hh₂)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top hAtop (by norm_num)) (hH₂_mul f hf))
    _ ≤ N * ((∫⁻ x, g x ^ p * w x ∂μ) ^ (1 / p) * 2) := by gcongr; exact hH₂_mul g hg
    _ = (2 * N) * (∫⁻ x, g x ^ p * w x ∂μ) ^ (1 / p) := by ring
  dsimp only [A] at hA_le; rwa [one_div, ENNReal.rpow_inv_le_iff hpq.pos,
    ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le, ENNReal.rpow_inv_rpow hpq.pos.ne'] at hA_le
end TauCeti
