/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Prod.Basic
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Strictness in the bilinear Schur bound

On the product space with the kernel as density, the bilinear Schur bound follows from Hölder's
inequality. The equality criterion `ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top`
would make the normalized powers constant. This is impossible for nonzero functions of finite
norm when the first factor has infinite measure.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite ν]
  {k : α → β → ℝ≥0∞} {f : α → ℝ≥0∞} {g : β → ℝ≥0∞}

-- With the kernel as a density, Hölder equality would force a nonzero normalized power
-- to be constant on an infinite measure space.
private theorem lintegral_mul_fst_snd_lt_withDensity
    (hk : AEMeasurable (Function.uncurry k) (μ.prod ν))
    (hkpos : ∀ᵐ z ∂μ.prod ν, 0 < k z.1 z.2)
    (hμ : μ univ = ∞) {p q : ℝ} (hpq : p.HolderConjugate q)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (hf0 : ∫⁻ x, f x ^ p ∂μ ≠ 0) (hft : ∫⁻ x, f x ^ p ∂μ ≠ ∞)
    (hg0 : ∫⁻ y, g y ^ q ∂ν ≠ 0)
    (hFt : ∫⁻ z, f z.1 ^ p ∂(μ.prod ν).withDensity (Function.uncurry k) ≠ ∞)
    (hGt : ∫⁻ z, g z.2 ^ q ∂(μ.prod ν).withDensity (Function.uncurry k) ≠ ∞) :
    let ρ := (μ.prod ν).withDensity (Function.uncurry k)
    ∫⁻ z, ((fun u : α × β ↦ f u.1) * fun u : α × β ↦ g u.2) z ∂ρ <
      (∫⁻ z, f z.1 ^ p ∂ρ) ^ p⁻¹ * (∫⁻ z, g z.2 ^ q ∂ρ) ^ q⁻¹ := by
  dsimp only
  set ρ := (μ.prod ν).withDensity (Function.uncurry k)
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hg0
  have : (ae μ).NeBot := ae_neBot.mpr hμ0
  have : (ae ν).NeBot := ae_neBot.mpr hν0
  have hρ := withDensity_absolutelyContinuous (μ.prod ν) (Function.uncurry k)
  have hprod := withDensity_absolutelyContinuous' hk (hkpos.mono fun _ hz ↦ hz.ne')
  have hf' : AEMeasurable (fun z : α × β ↦ f z.1) ρ := hf.comp_fst.mono_ac hρ
  have hg' : AEMeasurable (fun z : α × β ↦ g z.2) ρ := hg.comp_snd.mono_ac hρ
  have hF0 : ∫⁻ z, f z.1 ^ p ∂ρ ≠ 0 := by
    intro h
    apply hf0
    refine lintegral_eq_zero_of_ae_eq_zero ((Measure.ae_ae_of_ae_prod
      (hprod.ae_eq ((lintegral_eq_zero_iff' (hf'.pow_const p)).mp h))).mono fun _ hx ↦ ?_)
    obtain ⟨_, hy⟩ := hx.exists
    exact hy
  have hG0 : ∫⁻ z, g z.2 ^ q ∂ρ ≠ 0 := by
    intro h
    obtain ⟨_, hx⟩ := (Measure.ae_ae_of_ae_prod
      (hprod.ae_eq ((lintegral_eq_zero_iff' (hg'.pow_const q)).mp h))).exists
    exact hg0 (lintegral_eq_zero_of_ae_eq_zero hx)
  refine lt_of_le_of_ne (by simpa only [one_div] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hpq hf' hg') ?_
  intro heq
  have he := (ENNReal.lintegral_mul_eq_Lp_mul_Lq_iff_of_ne_zero_of_ne_top hpq hf' hg'
    hFt hGt hF0 hG0).mp (by simpa only [one_div] using heq)
  let F := fun x ↦ (∫⁻ z, f z.1 ^ p ∂ρ)⁻¹ * f x ^ p
  let G := fun y ↦ (∫⁻ z, g z.2 ^ q ∂ρ)⁻¹ * g y ^ q
  have he' : (fun z : α × β ↦ F z.1) =ᵐ[ρ] fun z ↦ G z.2 := by
    filter_upwards [he] with z hz
    simpa only [F, G, Pi.smul_apply, Pi.pow_apply, smul_eq_mul] using hz
  obtain ⟨c, hc, _⟩ := exists_ae_eq_const_of_ae_prod_eq hμ0 hν0 (hprod.ae_eq he')
  have hint := lintegral_congr_ae hc
  dsimp only [F] at hint
  rw [lintegral_const_mul'' _ (hf.pow_const p), lintegral_const, hμ] at hint
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [ENNReal.inv_ne_zero.2 hFt, hf0] at hint
  · rw [ENNReal.mul_top hc0] at hint
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hF0) hft hint

/-- **Strict bilinear Schur bound.** An almost everywhere positive kernel with finite upper bounds
`A` and `B` on its row and column integrals gives a strict bilinear inequality for functions with
finite nonzero Hölder norms if the first factor has infinite measure. -/
theorem lintegral_lintegral_mul_mul_lt [SFinite μ]
    (hk : AEMeasurable (Function.uncurry k) (μ.prod ν))
    (hkpos : ∀ᵐ z ∂μ.prod ν, 0 < k z.1 z.2) {A B : ℝ≥0∞} (hA : A ≠ ∞) (hB : B ≠ ∞)
    (hrow : ∀ᵐ x ∂μ, ∫⁻ y, k x y ∂ν ≤ A) (hcol : ∀ᵐ y ∂ν, ∫⁻ x, k x y ∂μ ≤ B)
    (hμ : μ univ = ∞) {p q : ℝ} (hpq : p.HolderConjugate q)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g ν)
    (hf0 : ∫⁻ x, f x ^ p ∂μ ≠ 0) (hft : ∫⁻ x, f x ^ p ∂μ ≠ ∞)
    (hg0 : ∫⁻ y, g y ^ q ∂ν ≠ 0) (hgt : ∫⁻ y, g y ^ q ∂ν ≠ ∞) :
    ∫⁻ x, ∫⁻ y, f x * (k x y * g y) ∂ν ∂μ <
      (A ^ p⁻¹ * B ^ q⁻¹) * (∫⁻ x, f x ^ p ∂μ) ^ p⁻¹ * (∫⁻ y, g y ^ q ∂ν) ^ q⁻¹ := by
  let ρ := (μ.prod ν).withDensity (Function.uncurry k)
  have hF : ∫⁻ z, f z.1 ^ p ∂ρ ≤ A * ∫⁻ x, f x ^ p ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hk (hf.comp_fst.pow_const p),
      lintegral_prod _ (hk.mul (hf.comp_fst.pow_const p)),
      ← lintegral_const_mul'' _ (hf.pow_const p)]
    refine lintegral_mono_ae ?_
    filter_upwards [hrow, hk.prodMk_left] with x hx hm
    simp only [Function.uncurry, Pi.mul_apply] at hm ⊢
    rw [lintegral_mul_const'' _ hm]
    gcongr
  have hG : ∫⁻ z, g z.2 ^ q ∂ρ ≤ B * ∫⁻ y, g y ^ q ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hk (hg.comp_snd.pow_const q),
      lintegral_prod_symm _ (hk.mul (hg.comp_snd.pow_const q)),
      ← lintegral_const_mul'' _ (hg.pow_const q)]
    refine lintegral_mono_ae ?_
    filter_upwards [hcol, hk.prod_swap.prodMk_left] with y hy hm
    simp only [Function.uncurry, Prod.swap, Pi.mul_apply] at hm ⊢
    rw [lintegral_mul_const'' _ hm]
    gcongr
  have hlt := lintegral_mul_fst_snd_lt_withDensity hk hkpos hμ hpq hf hg hf0 hft hg0
    (ne_of_lt (hF.trans_lt (ENNReal.mul_lt_top hA.lt_top hft.lt_top)))
    (ne_of_lt (hG.trans_lt (ENNReal.mul_lt_top hB.lt_top hgt.lt_top)))
  dsimp only at hlt
  rw [lintegral_withDensity_eq_lintegral_mul₀ hk (hf.comp_fst.mul hg.comp_snd),
    lintegral_prod _ (hk.mul (hf.comp_fst.mul hg.comp_snd))] at hlt
  have hbilinear : ∫⁻ x, ∫⁻ y, f x * (k x y * g y) ∂ν ∂μ =
      ∫⁻ x, ∫⁻ y, k x y * (f x * g y) ∂ν ∂μ :=
    lintegral_congr fun x ↦ lintegral_congr fun y ↦ by rw [mul_left_comm]
  rw [hbilinear]
  refine hlt.trans_le ?_
  calc
    _ ≤ (A * ∫⁻ x, f x ^ p ∂μ) ^ p⁻¹ * (B * ∫⁻ y, g y ^ q ∂ν) ^ q⁻¹ :=
      mul_le_mul' (ENNReal.rpow_le_rpow hF hpq.inv_nonneg)
        (ENNReal.rpow_le_rpow hG hpq.symm.inv_nonneg)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.inv_nonneg,
        ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.inv_nonneg]
      ring

end TauCeti
