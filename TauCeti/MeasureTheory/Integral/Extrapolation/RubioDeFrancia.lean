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
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.LpSeminorm.WithDensity
import TauCeti.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Abstract Rubio de Francia extrapolation

Proves `TauCeti.eLpNorm_rubioDeFrancia_le` (majorant `Lᵖ` bound) and **abstract operator Rubio de
Francia extrapolation** to `1 < p < ∞` from `p₀ = 1` (`lintegral_rpow_mul_le_of_extrapolation_one`)
and from any `1 ≤ p₀ < ∞` (`lintegral_rpow_mul_le_of_extrapolation`), with the **vector-valued**
form for `ℓ^{p₀}` norms of countable families (`lintegral_rpow_tsum_rpow_mul_le_of_extrapolation`),
after Rubio de Francia (1984) and Cruz-Uribe–Martell–Pérez (*Weights, Extrapolation...*, 2011).

The general case reduces to `p₀ = 1`: if `H` is the majorant of `N ^ (1 / p₀) * g + t * f`, `t > 0`,
the hypothesis for the weights `v * H ^ (1 - p₀)` and Young's inequality give `∫ f v ≤ ∫ H v` for
admissible `v`, so the case `p₀ = 1` applies to the pair `(f, H)`; then `t` tends to `0`.

The vector-valued form is the scalar one for the pair of `ℓ^{p₀}` norms, whose hypothesis is the sum
of those of the single pairs, by Tonelli's theorem.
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

/-- If `N ^ (1 / p₀) * g ≤ H` and `t * f ≤ H` with `1 ≤ p₀` and `0 < t < ∞`, if `H, v` are
a.e.-measurable and `∫⁻ f * v` is finite, then the weighted `L^{p₀}` inequality for `(f, g)` with
the factored weight `v * H ^ (1 - p₀)` gives `∫⁻ f * v ≤ ∫⁻ H * v`. -/
private theorem lintegral_mul_le_of_factored_weight {μ : Measure X} {p₀ : ℝ} (hp₀ : 1 ≤ p₀)
    {N t : ℝ≥0∞} (ht0 : t ≠ 0) (ht : t ≠ ∞) {f g H v : X → ℝ≥0∞} (hH : AEMeasurable H μ)
    (hv : AEMeasurable v μ) (hgH : ∀ x, N ^ (1 / p₀) * g x ≤ H x)
    (hfH : ∀ x, t * f x ≤ H x) (hfv : ∫⁻ x, f x * v x ∂μ ≠ ∞)
    (hext : ∫⁻ x, f x ^ p₀ * (v x * H x ^ (1 - p₀)) ∂μ ≠ ∞ →
      ∫⁻ x, f x ^ p₀ * (v x * H x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g x ^ p₀ * (v x * H x ^ (1 - p₀)) ∂μ) :
    ∫⁻ x, f x * v x ∂μ ≤ ∫⁻ x, H x * v x ∂μ := by
  have hp0 : 0 < p₀ := zero_lt_one.trans_le hp₀
  -- A function below `H` satisfies `u ^ p₀ * H ^ (1 - p₀) ≤ u`.
  have hle {u : ℝ≥0∞} {x} (hu : u ≤ H x) : u ^ p₀ * (v x * H x ^ (1 - p₀)) ≤ u * v x := calc
    _ ≤ H x ^ (p₀ - 1) * u * (v x * H x ^ (1 - p₀)) := by
        gcongr; exact ENNReal.rpow_le_rpow_sub_one_mul hu hp₀
    _ = H x ^ (p₀ - 1) * H x ^ (1 - p₀) * (u * v x) := by ring
    _ ≤ 1 * (u * v x) := by
        gcongr
        exact (ENNReal.le_rpow_add _ _ _).trans_eq (by simp)
    _ = u * v x := one_mul _
  have hfin : t ^ p₀ * ∫⁻ x, f x ^ p₀ * (v x * H x ^ (1 - p₀)) ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ht hfv) ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ht),
      ← lintegral_const_mul' _ _ ht]
    refine lintegral_mono fun x ↦ ?_
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_assoc] using hle (hfH x)
  have hfW : ∫⁻ x, f x ^ p₀ * (v x * H x ^ (1 - p₀)) ∂μ ≤ ∫⁻ x, H x * v x ∂μ := by
    refine (hext (ENNReal.lt_top_of_mul_ne_top_right hfin
      (ENNReal.rpow_pos (pos_iff_ne_zero.2 ht0) ht).ne').ne).trans ?_
    refine (lintegral_const_mul_le N _).trans (lintegral_mono fun x ↦
      (Eq.trans_le ?_ (hle (hgH x))).trans (by gcongr; exact hgH x))
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, one_div, ENNReal.rpow_inv_rpow hp0.ne', mul_assoc]
  -- Young's inequality `p₀ f ≤ f ^ p₀ * H ^ (1 - p₀) + (p₀ - 1) H`, integrated against `v`.
  refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top).1 ?_
  calc ENNReal.ofReal p₀ * ∫⁻ x, f x * v x ∂μ
      = ∫⁻ x, ENNReal.ofReal p₀ * f x * v x ∂μ := by
        simp_rw [mul_assoc]; exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x, f x ^ p₀ * (v x * H x ^ (1 - p₀)) + ENNReal.ofReal (p₀ - 1) * (H x * v x) ∂μ :=
        lintegral_mono fun x ↦ (mul_le_mul_left
          (ENNReal.ofReal_mul_le_rpow_mul_rpow_one_sub_add hp₀ (f x) (H x)) _).trans_eq (by ring)
    _ ≤ ∫⁻ x, H x * v x ∂μ + ENNReal.ofReal (p₀ - 1) * ∫⁻ x, H x * v x ∂μ := by
        have hm : AEMeasurable (fun x ↦ ENNReal.ofReal (p₀ - 1) * (H x * v x)) μ := by fun_prop
        rw [lintegral_add_right' _ hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr
    _ = ENNReal.ofReal p₀ * ∫⁻ x, H x * v x ∂μ := by
        rw [← one_add_mul, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_add zero_le_one (sub_nonneg.2 hp₀), add_sub_cancel]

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
    have h := lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow hσ
      (hv.mono_ac hac).aestronglyMeasurable hpq.symm.pos
    simp only [eNorm_eq_self] at h
    rw [h, one_div, ENNReal.rpow_rpow_inv hpq.symm.pos.ne']
  have hh₂_norm : ∫⁻ x, h₂ x ^ q * σ x ∂μ = 1 := (lintegral_congr_ae <| by
    filter_upwards [hw_pos, hw_top] with x h0 ht
    rw [ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.pos.le, ← ENNReal.rpow_mul, mul_assoc,
      ← ENNReal.rpow_add _ _ h0.ne' ht, hpq.sub_one_mul_conj, add_sub_cancel,
      ENNReal.rpow_one]).trans hI
  have hac' := withDensity_absolutelyContinuous' hσ
    ((hw_pos.and hw_top).mono fun _ ⟨h0, ht⟩ ↦ (ENNReal.rpow_pos h0 ht).ne')
  have hH₂_norm : (∫⁻ x, rubioDeFrancia M K₂ h₂ x ^ q * σ x ∂μ) ^ (1 / q) ≤ 2 := by
    have hle := eLpNorm_rubioDeFrancia_le (fun v hv ↦ (hM_meas v (hv.mono_ac hac')).mono_ac hac)
      (ENNReal.one_le_ofReal.mpr hpq.symm.lt.le) hM_dual (hh₂.mono_ac hac)
    rwa [hrew hH₂, hrew hh₂, hh₂_norm, ENNReal.one_rpow, mul_one] at hle
  refine ⟨?_, fun u hu ↦ (lintegral_congr_ae ?_).le.trans
    ((ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq (hu.mul (hw.pow_const (1 / p)))
      (hH₂.mul (hw.pow_const (-(1 / p))))).trans ?_)⟩
  · exact hac'.ae_le (ae_lt_top_of_eLpNorm_ne_top (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
      (((hrew hH₂).trans_le hH₂_norm).trans_lt (by norm_num)).ne)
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
      ∫⁻ x, f x * v x ∂μ ≤ N * ∫⁻ x, g x * v x ∂μ) (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, f x ^ p * w x ∂μ ≤ (2 * N) ^ p * ∫⁻ x, g x ^ p * w x ∂μ := by
  rcases eq_or_ne (∫⁻ x, f x ^ p * w x ∂μ) 0 with hI0 | hI0; · simp [hI0]
  set A := (∫⁻ x, f x ^ p * w x ∂μ) ^ (1 / p)
  have hA0 : A ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hfin).ne'
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpq.pos.le) hfin
  have hwd {v} (hv : AEMeasurable v μ) : ∫⁻ x, v x * w x ∂μ = ∫⁻ x, v x ∂μ.withDensity w := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hw hv]; simp_rw [Pi.mul_apply, mul_comm (w _)]
  have hI_norm : ∫⁻ x, (f x / A) ^ p * w x ∂μ = 1 := by
    rw [hwd ((hf.div_const A).pow_const p), lintegral_div_const_rpow f hA0 hpq.pos.le,
      ← hwd (hf.pow_const p)]; dsimp only [A]
    rw [one_div, ENNReal.rpow_inv_rpow hpq.pos.ne', ENNReal.inv_mul_cancel hI0 hfin]
  set h₂ : X → ℝ≥0∞ := fun x ↦ (f x / A) ^ (p - 1) * w x
  have hh₂ : AEMeasurable h₂ μ := ((hf.div_const A).pow_const _).mul hw
  have ⟨hH₂_fin, hH₂_mul⟩ :=
    lintegral_mul_rubioDeFrancia_dual_le hM_meas hpq hw hw_pos hw_top hM_dual hf hI_norm
  have hA_le : A ≤ (2 * N) * (∫⁻ x, g x ^ p * w x ∂μ) ^ (1 / p) := calc
    A ≤ ∫⁻ x, f x * rubioDeFrancia M K₂ h₂ x ∂μ := by
        rw [← mul_one A, ← hI_norm, ← lintegral_const_mul' A _ hAtop]
        refine lintegral_mono fun x ↦ ?_
        rw [ENNReal.rpow_eq_mul_rpow_sub_one (f x / A) hpq.lt.le, ← mul_assoc, ← mul_assoc,
          ENNReal.mul_div_cancel hA0 hAtop, mul_assoc]
        exact mul_le_mul_right (le_rubioDeFrancia M K₂ h₂ x) _
    _ ≤ N * ∫⁻ x, g x * rubioDeFrancia M K₂ h₂ x ∂μ := hextrap _ (aemeasurable_rubioDeFrancia
        hM_meas K₂ hh₂) hH₂_fin (apply_rubioDeFrancia_le hM_meas hsub hhom hK₂0 hK₂top hh₂)
        (ne_top_of_le_ne_top (ENNReal.mul_ne_top hAtop (by norm_num)) (hH₂_mul f hf))
    _ ≤ N * ((∫⁻ x, g x ^ p * w x ∂μ) ^ (1 / p) * 2) := by gcongr; exact hH₂_mul g hg
    _ = (2 * N) * (∫⁻ x, g x ^ p * w x ∂μ) ^ (1 / p) := by ring
  dsimp only [A] at hA_le; rwa [one_div, ENNReal.rpow_inv_le_iff hpq.pos,
    ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le, ENNReal.rpow_inv_rpow hpq.pos.ne'] at hA_le

/-- **Abstract Rubio de Francia operator extrapolation from `1 ≤ p₀ < ∞` to `1 < p < ∞`.** For
Hölder conjugates `p, q`, a.e.-measurable, a.e. positive finite `w`, a.e.-measurable `f, g`, and
countably subadditive, sub-homogeneous `M` preserving a.e. measurability and bounded on
`Lᵖ(μ.withDensity w)` with `K₁ ∈ (0, ∞)` and on `L^q(μ.withDensity (w ^ (1 - q)))` with
`K₂ ∈ (0, ∞)`, suppose that `∫⁻ f ^ p₀ * W ≤ N * ∫⁻ g ^ p₀ * W` whenever the left side is finite
and `W = v₀ * v₁ ^ (1 - p₀)` with a.e.-measurable, a.e.-finite `v₀, v₁` satisfying the `A₁`-type
bounds `M v₀ ≤ (2 * K₂) * v₀` and `M v₁ ≤ (2 * K₁) * v₁`. Then
`∫⁻ f ^ p * w ≤ (4 * N ^ (1 / p₀)) ^ p * ∫⁻ g ^ p * w` whenever `∫⁻ f ^ p * w ≠ ∞`. -/
theorem lintegral_rpow_mul_le_of_extrapolation
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞), c ≠ ∞ → AEMeasurable u μ →
      ∀ x, M (fun y ↦ c * u y) x ≤ c * M u x)
    {p₀ : ℝ} (hp₀ : 1 ≤ p₀) {K₁ N : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞) (hK₂0 : K₂ ≠ 0)
    (hK₂top : K₂ ≠ ∞) (hM_primal : ∀ u, AEMeasurable u (μ.withDensity w) →
      eLpNorm (M u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    {g : X → ℝ≥0∞} (hg : AEMeasurable g μ)
    (hextrap : ∀ v₀ v₁ : X → ℝ≥0∞, AEMeasurable v₀ μ → AEMeasurable v₁ μ →
      (∀ᵐ x ∂μ, v₀ x < ∞) → (∀ᵐ x ∂μ, v₁ x < ∞) →
      (∀ x, M v₀ x ≤ (2 * K₂) * v₀ x) → (∀ x, M v₁ x ≤ (2 * K₁) * v₁ x) →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≠ ∞ →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ)
    (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, f x ^ p * w x ∂μ ≤ (4 * N ^ (1 / p₀)) ^ p * ∫⁻ x, g x ^ p * w x ∂μ := by
  have hp1 : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.2 hpq.lt.le
  have hac := withDensity_absolutelyContinuous μ w
  have hac' := withDensity_absolutelyContinuous' hw (hw_pos.mono fun _ h ↦ h.ne')
  have hnorm {u} (hu : AEMeasurable u μ) : ∫⁻ x, u x ^ p * w x ∂μ =
      eLpNorm u (ENNReal.ofReal p) (μ.withDensity w) ^ p := by
    simpa only [eNorm_eq_self] using
      lintegral_rpow_enorm_mul_eq_eLpNorm_withDensity_rpow hw
        (hu.mono_ac hac).aestronglyMeasurable hpq.pos
  have hf_top : eLpNorm f (ENNReal.ofReal p) (μ.withDensity w) ≠ ∞ := fun h ↦
    hfin (by rw [hnorm hf, h, ENNReal.top_rpow_of_pos hpq.pos])
  rw [hnorm hf, hnorm hg, ← ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le, mul_assoc,
    ← eLpNorm_const_mul_ennreal (hg.mono_ac hac).aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow (ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_) hpq.pos.le
  obtain ⟨t, ht0, ht⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.mul_ne_top (by simp : (4 : ℝ≥0∞) ≠ ∞) hf_top) (ENNReal.coe_ne_zero.2 hε.ne')
  -- The majorant `H` of `N ^ (1 / p₀) * g + t * f` and its norm.
  have hh := (hg.const_mul (N ^ (1 / p₀))).add (hf.const_mul (t : ℝ≥0∞))
  have hH := aemeasurable_rubioDeFrancia hM_meas K₁ hh
  have hle := le_rubioDeFrancia M K₁ (fun x ↦ N ^ (1 / p₀) * g x + t * f x)
  have hHn := (eLpNorm_rubioDeFrancia_le (fun v hv ↦ (hM_meas v (hv.mono_ac hac')).mono_ac hac)
    hp1 hM_primal (hh.mono_ac hac)).trans (mul_le_mul_right (eLpNorm_add_le hp1) 2)
  rw [eLpNorm_const_mul_ennreal (c := (t : ℝ≥0∞)) (hf.mono_ac hac).aestronglyMeasurable] at hHn
  have hHtop := hac'.ae_le (ae_lt_top_of_eLpNorm_ne_top (ENNReal.ofReal_pos.2 hpq.pos).ne'
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2
      ⟨(ENNReal.lt_top_of_mul_ne_top_right htop.ne (by simp)).ne,
        ENNReal.mul_ne_top ENNReal.coe_ne_top hf_top⟩)) hHn))
  -- Extrapolation from `p₀ = 1` for the pair `(f, H)`.
  have h := lintegral_rpow_mul_le_of_extrapolation_one hM_meas hpq hw hw_pos hw_top hM_dual hf
    hsub hhom (N := 1) hK₂0 hK₂top hH (fun v hv hvt hvM hfv ↦ by
      rw [one_mul]
      exact lintegral_mul_le_of_factored_weight hp₀ (ENNReal.coe_ne_zero.2 ht0.ne')
        ENNReal.coe_ne_top hH hv (fun x ↦ le_self_add.trans (hle x))
        (fun x ↦ le_add_self.trans (hle x)) hfv (hextrap v _ hv hH hvt hHtop hvM
          (apply_rubioDeFrancia_le hM_meas hsub hhom hK₁0 hK₁top hh))) hfin
  rw [hnorm hf, hnorm hH, ← ENNReal.mul_rpow_of_nonneg _ _ hpq.pos.le,
    ENNReal.rpow_le_rpow_iff hpq.pos, mul_one] at h
  refine h.trans ((mul_le_mul_right hHn 2).trans ?_)
  rw [← mul_assoc, show (2 : ℝ≥0∞) * 2 = 4 by norm_num, mul_add, mul_left_comm 4 (t : ℝ≥0∞)]
  gcongr

omit hf in
/-- **Vector-valued Rubio de Francia extrapolation**, from `1 ≤ p₀ < ∞` to `1 < p < ∞`, for the
`ℓ^{p₀}` norms of countable families. For Hölder conjugates `p, q`, a.e.-measurable, a.e. positive
finite `w`, a.e.-measurable `f i, g i` with `i` in a countable type, and countably subadditive,
sub-homogeneous `M` preserving a.e. measurability and bounded on `Lᵖ(μ.withDensity w)` with
`K₁ ∈ (0, ∞)` and on `L^q(μ.withDensity (w ^ (1 - q)))` with `K₂ ∈ (0, ∞)`, suppose that, with the
same `N` for all `i`, `∫⁻ f i ^ p₀ * W ≤ N * ∫⁻ g i ^ p₀ * W` whenever the left side is finite and
`W = v₀ * v₁ ^ (1 - p₀)` with a.e.-measurable, a.e.-finite `v₀, v₁` satisfying the `A₁`-type bounds
`M v₀ ≤ (2 * K₂) * v₀` and `M v₁ ≤ (2 * K₁) * v₁`. Then
`∫⁻ (∑' i, f i ^ p₀) ^ (p / p₀) * w ≤ (4 * N ^ (1 / p₀)) ^ p * ∫⁻ (∑' i, g i ^ p₀) ^ (p / p₀) * w`
whenever the left side is finite. -/
theorem lintegral_rpow_tsum_rpow_mul_le_of_extrapolation {ι : Type*} [Countable ι]
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞), c ≠ ∞ → AEMeasurable u μ →
      ∀ x, M (fun y ↦ c * u y) x ≤ c * M u x)
    {p₀ : ℝ} (hp₀ : 1 ≤ p₀) {K₁ N : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞) (hK₂0 : K₂ ≠ 0)
    (hK₂top : K₂ ≠ ∞) (hM_primal : ∀ u, AEMeasurable u (μ.withDensity w) →
      eLpNorm (M u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    {f g : ι → X → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) (hg : ∀ i, AEMeasurable (g i) μ)
    (hextrap : ∀ (i : ι) (v₀ v₁ : X → ℝ≥0∞), AEMeasurable v₀ μ → AEMeasurable v₁ μ →
      (∀ᵐ x ∂μ, v₀ x < ∞) → (∀ᵐ x ∂μ, v₁ x < ∞) →
      (∀ x, M v₀ x ≤ (2 * K₂) * v₀ x) → (∀ x, M v₁ x ≤ (2 * K₁) * v₁ x) →
      ∫⁻ x, f i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≠ ∞ →
      ∫⁻ x, f i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ)
    (hfin : ∫⁻ x, (∑' i, f i x ^ p₀) ^ (p / p₀) * w x ∂μ ≠ ∞) :
    ∫⁻ x, (∑' i, f i x ^ p₀) ^ (p / p₀) * w x ∂μ ≤
      (4 * N ^ (1 / p₀)) ^ p * ∫⁻ x, (∑' i, g i x ^ p₀) ^ (p / p₀) * w x ∂μ := by
  have hp0 : p₀ ≠ 0 := (zero_lt_one.trans_le hp₀).ne'
  simp only [← inv_mul_eq_div p₀ p, ENNReal.rpow_mul] at hfin ⊢
  refine lintegral_rpow_mul_le_of_extrapolation hM_meas hpq hw hw_pos hw_top hM_dual
    ((AEMeasurable.tsum fun i ↦ (hf i).pow_const p₀).pow_const p₀⁻¹) hsub hhom hp₀ hK₁0 hK₁top
    hK₂0 hK₂top hM_primal ((AEMeasurable.tsum fun i ↦ (hg i).pow_const p₀).pow_const p₀⁻¹)
    (fun v₀ v₁ hv₀ hv₁ hv₀t hv₁t hMv₀ hMv₁ hF ↦ ?_) hfin
  have hfW (i) : AEMeasurable (fun x ↦ f i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀))) μ := by fun_prop
  have hgW (i) : AEMeasurable (fun x ↦ g i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀))) μ := by fun_prop
  simp only [ENNReal.rpow_inv_rpow hp0, ← ENNReal.tsum_mul_right] at hF ⊢
  rw [lintegral_tsum hfW] at hF ⊢
  rw [lintegral_tsum hgW, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i ↦ hextrap i v₀ v₁ hv₀ hv₁ hv₀t hv₁t hMv₀ hMv₁
    (ne_top_of_tsum_ne_top hF i)
end TauCeti
