/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Integral.Extrapolation.Algorithm
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# The Rubio de Francia extrapolation theorem

This file proves the abstract **Rubio de Francia extrapolation theorem** for pairs of nonnegative
functions, together with its **vector-valued** corollary, using the iteration algorithm from
`TauCeti.MeasureTheory.Integral.Extrapolation.Algorithm`.

Applying `TauCeti.rubioDeFrancia` simultaneously on `Lᵖ(w dμ)` and `L^{p'}(w^{1 - p'} dμ)`
produces a pair of `M`-eigenfunctions `H₁, H₂` whose factored weight `v = H₂ * H₁^{1 - p₀}` turns
a weighted `L^{p₀}` inequality for a pair `(f, g)` into a weighted `Lᵖ` inequality for every
`1 < p < ∞`, following the unified proof of Cruz-Uribe, Martell, and Pérez (2011).

## Main declarations

* `TauCeti.lintegral_rpow_mul_le_of_extrapolation_one`: extrapolation from `p₀ = 1` to all
  `1 < p < ∞`.
* `TauCeti.lintegral_rpow_mul_le_of_extrapolation`: Rubio de Francia extrapolation from any
  `1 ≤ p₀ < ∞` to all `1 < p < ∞`.
* `TauCeti.eLpNorm_le_of_extrapolation`: the `eLpNorm` form on `μ.withDensity w`.
* `TauCeti.lintegral_rpow_tsum_rpow_mul_le_of_extrapolation` and
  `TauCeti.eLpNorm_tsum_rpow_rpow_inv_le_of_extrapolation`: vector-valued extrapolation for
  countable families of pairs.

## References

* J. L. Rubio de Francia, *Factorization theory and `A_p` weights*, Amer. J. Math. **106**
  (1984), 533–547.
* D. V. Cruz-Uribe, J. M. Martell, and C. Pérez, *Weights, Extrapolation and the Theory of Rubio
  de Francia*, Operator Theory: Advances and Applications **215**, Birkhäuser, 2011, Theorem 3.9.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §7.5.
-/

public section

namespace TauCeti

open MeasureTheory Filter
open scoped ENNReal NNReal

section Extrapolation

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Helper: `eLpNorm` on `μ.withDensity w` expressed via `lintegral` with weight `w`. -/
private theorem eLpNorm_withDensity_eq {p : ℝ} (hp : 0 < p) {w u : X → ℝ≥0∞}
    (hw : AEMeasurable w μ) (hu : AEMeasurable u μ) :
    eLpNorm u (ENNReal.ofReal p) (μ.withDensity w) =
      (∫⁻ x, u x ^ p * w x ∂μ) ^ (1 / p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp
  have hu' : AEMeasurable u (μ.withDensity w) := hu.mono_ac (withDensity_absolutelyContinuous μ w)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hu'.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  simp only [eNorm_eq_self]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hw (hu.pow_const p)]
  congr 1; apply lintegral_congr; intro x; exact mul_comm _ _

/-- Helper: `(a / b) ^ (1 - r) = a ^ (1 - r) * b ^ (r - 1)` for `a ≠ 0`, `b ≠ ∞`. -/
private theorem div_rpow_one_sub_eq {a b : ℝ≥0∞} {r : ℝ}
    (ha0 : a ≠ 0) (hbtop : b ≠ ∞) :
    (a / b) ^ (1 - r) = a ^ (1 - r) * b ^ (r - 1) := by
  rw [ENNReal.div_eq_inv_mul,
    ENNReal.mul_rpow_of_ne_zero (ENNReal.inv_ne_zero.mpr hbtop) ha0,
    ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub, mul_comm]

/-- Helper: antitone power `b ^ r ≤ a ^ r` when `a ≤ b` and `r ≤ 0`. -/
private theorem rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {r : ℝ} (hab : a ≤ b) (hr : r ≤ 0) :
    b ^ r ≤ a ^ r := by
  conv_lhs => rw [← neg_neg r, ENNReal.rpow_neg]
  conv_rhs => rw [← neg_neg r, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.mpr (ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hr))

/-- Helper: `a ^ p = a * a ^ (p - 1)` for `1 ≤ p`. -/
private theorem rpow_eq_mul_rpow_sub_one (a : ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    a ^ p = a * a ^ (p - 1) := by
  -- Split `p = 1 + (p - 1)` to apply `ENNReal.rpow_add_of_nonneg`.
  conv_lhs => rw [show p = 1 + (p - 1) by ring]
  rw [ENNReal.rpow_add_of_nonneg (1 : ℝ) (p - 1) zero_le_one (sub_nonneg.mpr hp), ENNReal.rpow_one]

/-- Helper: Hölder pairing between `Lᵖ(w dμ)` and `L^{q}(w^{1 - q} dμ)`. -/
private theorem lintegral_mul_le_weighted_holder {p q : ℝ} (hpq : p.HolderConjugate q)
    {w u v : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    ∫⁻ x, u x * v x ∂μ ≤
      (∫⁻ x, u x ^ p * w x ∂μ) ^ (1 / p) *
        (∫⁻ x, v x ^ q * w x ^ (1 - q) ∂μ) ^ (1 / q) := by
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hrewrite : (fun x ↦ u x * v x) =ᵐ[μ]
      fun x ↦ (u x * w x ^ (1 / p)) * (v x * w x ^ (-(1 / p))) := by
    filter_upwards [hw_pos, hw_top] with x hx0 hxtop
    rw [mul_mul_mul_comm, ← ENNReal.rpow_add _ _ hx0.ne' hxtop, add_neg_cancel,
      ENNReal.rpow_zero, mul_one]
  rw [lintegral_congr_ae hrewrite]
  have hle := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (hu.mul (hw.pow_const (1 / p))) (hv.mul (hw.pow_const (-(1 / p))))
  refine hle.trans_eq ?_
  congr 1
  · congr 1; apply lintegral_congr; intro x
    dsimp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  · congr 1; apply lintegral_congr; intro x
    dsimp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul]
    have hexp : -(1 / p) * q = 1 - q := by
      have hsum := hpq.inv_add_inv_eq_one
      field_simp [hp0.ne', hq0.ne'] at hsum ⊢
      linarith
    rw [hexp]

/-- Helper: `∫⁻ (u / A) ^ p * w = 1` when `A = (∫⁻ u ^ p * w) ^ (1 / p) ∈ (0, ∞)`. -/
private theorem lintegral_div_rpow_mul_eq_one {p : ℝ} (hp : 0 < p) {w u : X → ℝ≥0∞}
    (hI0 : ∫⁻ x, u x ^ p * w x ∂μ ≠ 0) (hItop : ∫⁻ x, u x ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, (u x / (∫⁻ y, u y ^ p * w y ∂μ) ^ (1 / p)) ^ p * w x ∂μ = 1 := by
  set I := ∫⁻ y, u y ^ p * w y ∂μ
  have hAp : (I ^ (1 / p)) ^ p = I := by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  have hrew : (fun x ↦ (u x / I ^ (1 / p)) ^ p * w x) =
      fun x ↦ I⁻¹ * (u x ^ p * w x) := by
    ext x
    rw [ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.inv_rpow, hAp, mul_assoc]
  rw [hrew, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hI0),
    ENNReal.inv_mul_cancel hI0 hItop]

/-- Helper: rewrite `∫⁻ x, u x ^ r ∂(μ.withDensity d)` as `∫⁻ x, u x ^ r * d x ∂μ`. -/
private theorem lintegral_withDensity_rpow {d u : X → ℝ≥0∞} {r : ℝ}
    (hd : AEMeasurable d μ) (hu : AEMeasurable u μ) :
    ∫⁻ x, u x ^ r ∂(μ.withDensity d) = ∫⁻ x, u x ^ r * d x ∂μ := by
  rw [lintegral_withDensity_eq_lintegral_mul₀ hd (hu.pow_const r)]
  exact lintegral_congr fun x ↦ mul_comm _ _

/-- Helper: dual Rubio de Francia majorant `H₂ = rubioDeFrancia M K₂ ((f / A)^(p - 1) * w)` has
`L^q(σ)` norm at most `2`. -/
private theorem rubioDeFrancia_dual_norm_le
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₂ : ℝ≥0∞} (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hI0 : ∫⁻ x, f x ^ p * w x ∂μ ≠ 0) (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞) :
    let A := (∫⁻ x, f x ^ p * w x ∂μ) ^ (1 / p)
    let H₂ := rubioDeFrancia M K₂ (fun x ↦ (f x / A) ^ (p - 1) * w x)
    (∫⁻ x, H₂ x ^ q * w x ^ (1 - q) ∂μ) ^ (1 / q) ≤ 2 := by
  intro A H₂
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hq1 : 1 < q := hpq.symm.lt
  set σ : X → ℝ≥0∞ := fun x ↦ w x ^ (1 - q)
  have hσ_meas : AEMeasurable σ μ := hw.pow_const _
  have hσ_ne0 : ∀ᵐ x ∂μ, σ x ≠ 0 := by
    filter_upwards [hw_pos, hw_top] with x hx0 hxtop
    exact (ENNReal.rpow_pos hx0 hxtop).ne'
  have hM_meas_σ : ∀ u, AEMeasurable u (μ.withDensity σ) → AEMeasurable (M u) (μ.withDensity σ) :=
    fun u hu ↦ (hM_meas u (hu.mono_ac (withDensity_absolutelyContinuous' hσ_meas hσ_ne0))).mono_ac
      (withDensity_absolutelyContinuous μ σ)
  set h₂ : X → ℝ≥0∞ := fun x ↦ (f x / A) ^ (p - 1) * w x
  have hh₂_meas : AEMeasurable h₂ μ := ((hf.div_const A).pow_const _).mul hw
  have hH₂_meas : AEMeasurable H₂ μ := aemeasurable_rubioDeFrancia hM_meas K₂ hh₂_meas
  -- Show `h₂` has unit `L^q(σ)` norm by the identity `(p - 1) * q = p`.
  have hh₂_norm : ∫⁻ x, h₂ x ^ q * σ x ∂μ = 1 := by
    have hrew : (fun x ↦ h₂ x ^ q * σ x) =ᵐ[μ] fun x ↦ (f x / A) ^ p * w x := by
      filter_upwards [hw_pos, hw_top] with x hx0 hxtop
      dsimp only [h₂, σ]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, mul_assoc,
        ← ENNReal.rpow_add _ _ hx0.ne' hxtop]
      have hpq1 : (p - 1) * q = p := by
        have hsum := hpq.inv_add_inv_eq_one
        field_simp [hp0.ne', hq0.ne'] at hsum ⊢
        linarith
      -- Simplify the exponent `q + (1 - q) = 1`.
      rw [hpq1, show q + (1 - q) = 1 by ring, ENNReal.rpow_one]
    rw [lintegral_congr_ae hrew]
    exact lintegral_div_rpow_mul_eq_one hp0 hI0 hfin
  have hbound := lintegral_rubioDeFrancia_rpow_le hM_meas_σ hq1.le hK₂0 hK₂top hM_dual
    (hh₂_meas.mono_ac (withDensity_absolutelyContinuous μ σ))
  rw [lintegral_withDensity_rpow hσ_meas hH₂_meas,
    lintegral_withDensity_rpow hσ_meas hh₂_meas, hh₂_norm, mul_one] at hbound
  -- Take the `(1 / q)`-th power of both sides.
  have hr := ENNReal.rpow_le_rpow hbound (show 0 ≤ 1 / q by positivity)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one] at hr

/-- Helper: upper bound `∫⁻ u ^ p₀ * (H₂ * H₁ ^ (1 - p₀)) ≤ C ^ (p₀ - 1) * ∫⁻ u * H₂` when
`u / C ≤ H₁` pointwise and `u < ∞` a.e. -/
private theorem lintegral_rpow_mul_factored_le {p₀ : ℝ} (hp₀ : 1 < p₀) {C : ℝ≥0∞} (hCtop : C ≠ ∞)
    {u H₁ H₂ : X → ℝ≥0∞} (hu_top : ∀ᵐ x ∂μ, u x ≠ ∞) (hle : ∀ x, u x / C ≤ H₁ x) :
    ∫⁻ x, u x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ ≤ C ^ (p₀ - 1) * ∫⁻ x, u x * H₂ x ∂μ := by
  have hp₀_pos : 0 < p₀ := by linarith
  rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) hCtop)]
  refine lintegral_mono_ae ?_
  filter_upwards [hu_top] with x hux_top
  rcases eq_or_ne (u x) 0 with hux0 | hux0
  · simp [hux0, ENNReal.zero_rpow_of_pos hp₀_pos]
  · have hle1 : H₁ x ^ (1 - p₀) ≤ (u x / C) ^ (1 - p₀) :=
      rpow_le_rpow_of_nonpos (hle x) (by linarith)
    have hdiv : (u x / C) ^ (1 - p₀) = u x ^ (1 - p₀) * C ^ (p₀ - 1) :=
      div_rpow_one_sub_eq hux0 hCtop
    calc u x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀))
        ≤ u x ^ p₀ * (H₂ x * (u x / C) ^ (1 - p₀)) := by gcongr
      _ = C ^ (p₀ - 1) * (u x * H₂ x) := by
          rw [hdiv]
          have huxp : u x ^ p₀ * u x ^ (1 - p₀) = u x := by
            -- Combine exponents `p₀ + (1 - p₀) = 1`.
            rw [← ENNReal.rpow_add _ _ hux0 hux_top, show p₀ + (1 - p₀) = 1 by ring,
              ENNReal.rpow_one]
          calc u x ^ p₀ * (H₂ x * (u x ^ (1 - p₀) * C ^ (p₀ - 1)))
              = C ^ (p₀ - 1) * ((u x ^ p₀ * u x ^ (1 - p₀)) * H₂ x) := by ring
            _ = C ^ (p₀ - 1) * (u x * H₂ x) := by rw [huxp]

/-- Helper: pointwise splitting of `(f / A) * H₂` for the `(p₀, q₀)`-Hölder lower bound. -/
private theorem ae_le_factored_holder_split {p₀ q₀ : ℝ} (hp₀q₀ : p₀.HolderConjugate q₀)
    {A : ℝ≥0∞} (hAtop : A ≠ ∞) {f H₁ H₂ : X → ℝ≥0∞}
    (hH₁_top : ∀ᵐ x ∂μ, H₁ x ≠ ∞) (hH₂_top : ∀ᵐ x ∂μ, H₂ x ≠ ∞)
    (hH₁_ge : ∀ x, f x / A ≤ H₁ x) :
    (fun x ↦ (f x / A) * H₂ x) ≤ᵐ[μ]
      fun x ↦ ((f x / A) * H₁ x ^ ((1 - p₀) / p₀) * H₂ x ^ (1 / p₀)) *
        (H₁ x ^ ((p₀ - 1) / p₀) * H₂ x ^ (1 / q₀)) := by
  filter_upwards [hH₁_top, hH₂_top] with x hH₁x hH₂x
  rcases eq_or_ne (f x) 0 with hfx0 | hfx0
  · simp [hfx0]
  rcases eq_or_ne (H₂ x) 0 with hH₂0 | hH₂0
  · simp [hH₂0]
  have hH₁pos : 0 < H₁ x := lt_of_lt_of_le (ENNReal.div_pos hfx0 hAtop) (hH₁_ge x)
  have h1H₁ : H₁ x ^ ((1 - p₀) / p₀) * H₁ x ^ ((p₀ - 1) / p₀) = 1 := by
    -- Cancel opposite exponents `(1 - p₀) / p₀ + (p₀ - 1) / p₀ = 0`.
    rw [← ENNReal.rpow_add _ _ hH₁pos.ne' hH₁x,
      show (1 - p₀) / p₀ + (p₀ - 1) / p₀ = 0 by ring, ENNReal.rpow_zero]
  have h1H₂ : H₂ x ^ (1 / p₀) * H₂ x ^ (1 / q₀) = H₂ x := by
    rw [← ENNReal.rpow_add _ _ hH₂0 hH₂x, one_div, one_div, hp₀q₀.inv_add_inv_eq_one,
      ENNReal.rpow_one]
  refine le_of_eq ?_
  calc (f x / A) * H₂ x
      = (f x / A) * (1 * H₂ x) := by rw [one_mul]
    _ = ((f x / A) * H₁ x ^ ((1 - p₀) / p₀) * H₂ x ^ (1 / p₀)) *
          (H₁ x ^ ((p₀ - 1) / p₀) * H₂ x ^ (1 / q₀)) := by
        conv_lhs => rw [← h1H₁, ← h1H₂]
        ring

/-- Helper: Hölder lower bound
`1 ≤ (A ^ (-p₀) * ∫⁻ f ^ p₀ * v) ^ (1 / p₀) * (∫⁻ H₁ * H₂) ^ (1 / q₀)`
for `v = H₂ * H₁ ^ (1 - p₀)` when `f / A ≤ H₁` and `(f / A) ^ (p - 1) * w ≤ H₂`. -/
private theorem one_le_factored_holder_bound
    {p₀ q₀ p : ℝ} (hp₀q₀ : p₀.HolderConjugate q₀) (hp1 : 1 < p)
    {w f H₁ H₂ : X → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hH₁ : AEMeasurable H₁ μ) (hH₂ : AEMeasurable H₂ μ)
    (hH₁_top : ∀ᵐ x ∂μ, H₁ x ≠ ∞) (hH₂_top : ∀ᵐ x ∂μ, H₂ x ≠ ∞)
    (hI0 : ∫⁻ x, f x ^ p * w x ∂μ ≠ 0) (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞)
    (hH₁_ge : ∀ x, f x / (∫⁻ y, f y ^ p * w y ∂μ) ^ (1 / p) ≤ H₁ x)
    (hH₂_ge : ∀ x, (f x / (∫⁻ y, f y ^ p * w y ∂μ) ^ (1 / p)) ^ (p - 1) * w x ≤ H₂ x) :
    1 ≤ (((∫⁻ y, f y ^ p * w y ∂μ) ^ (1 / p)) ^ (-p₀) *
      ∫⁻ x, f x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ) ^ (1 / p₀) *
      (∫⁻ x, H₁ x * H₂ x ∂μ) ^ (1 / q₀) := by
  set A := (∫⁻ y, f y ^ p * w y ∂μ) ^ (1 / p)
  have hp0 : 0 < p := by linarith
  have hp₀_pos : 0 < p₀ := hp₀q₀.pos
  have hq₀_pos : 0 < q₀ := hp₀q₀.symm.pos
  have hA0 : A ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hfin).ne'
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  -- Step 1: Lower bound `1 ≤ ∫⁻ (f / A) * H₂` from the normalization of `f / A`.
  have h1 : 1 ≤ ∫⁻ x, (f x / A) * H₂ x ∂μ := by
    have hrew : (fun x ↦ (f x / A) ^ p * w x) =
        fun x ↦ (f x / A) * ((f x / A) ^ (p - 1) * w x) := by
      ext x; rw [← mul_assoc, rpow_eq_mul_rpow_sub_one _ hp1.le]
    rw [← lintegral_div_rpow_mul_eq_one hp0 hI0 hfin, hrew]
    exact lintegral_mono fun x ↦ by gcongr; exact hH₂_ge x
  -- Step 2: Apply Hölder's inequality to the factored integrand and simplify both factors.
  have hsplit := ae_le_factored_holder_split hp₀q₀ hAtop hH₁_top hH₂_top hH₁_ge
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hp₀q₀
    (((hf.div_const A).mul (hH₁.pow_const ((1 - p₀) / p₀))).mul (hH₂.pow_const (1 / p₀)))
    ((hH₁.pow_const ((p₀ - 1) / p₀)).mul (hH₂.pow_const (1 / q₀)))
  refine h1.trans ((lintegral_mono_ae hsplit).trans (hholder.trans_eq ?_))
  congr 1
  · congr 1
    have hAneg : A ^ (-p₀) ≠ ∞ := by
      rw [ENNReal.rpow_neg]
      exact ENNReal.inv_ne_top.mpr (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hA0) hAtop).ne'
    rw [← lintegral_const_mul' _ _ hAneg]
    apply lintegral_congr; intro x
    dsimp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le, ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, div_mul_cancel₀ _ hp₀_pos.ne',
      one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one,
      ENNReal.div_eq_inv_mul, ENNReal.mul_rpow_of_nonneg _ _ hp₀_pos.le,
      ENNReal.inv_rpow, ← ENNReal.rpow_neg]
    ring
  · congr 1
    apply lintegral_congr; intro x
    dsimp only [Pi.mul_apply]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq₀_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hq₀_pos.ne', ENNReal.rpow_one]
    have hexp : (p₀ - 1) / p₀ * q₀ = 1 := by
      have hsum := hp₀q₀.inv_add_inv_eq_one
      field_simp [hp₀_pos.ne', hq₀_pos.ne'] at hsum ⊢
      linarith
    rw [hexp, ENNReal.rpow_one]

/-- Helper: almost everywhere finiteness of `u` from `∫⁻ u ^ r * d < ∞` and `d ≠ 0` a.e. -/
private theorem ae_ne_top_of_lintegral_rpow_mul_ne_top {r : ℝ} (hr : 0 < r) {u d : X → ℝ≥0∞}
    (hu : AEMeasurable u μ) (hd : AEMeasurable d μ) (hd0 : ∀ᵐ x ∂μ, d x ≠ 0)
    (hfin : ∫⁻ x, u x ^ r * d x ∂μ ≠ ∞) : ∀ᵐ x ∂μ, u x ≠ ∞ := by
  filter_upwards [ae_lt_top' ((hu.pow_const r).mul hd) hfin, hd0] with x hx hdx
  dsimp only [Pi.mul_apply] at hx
  intro htop
  rw [htop, ENNReal.top_rpow_of_pos hr, ENNReal.top_mul hdx] at hx
  exact lt_irrefl ∞ hx

/-- **Rubio de Francia extrapolation from `p₀ = 1` (`A₁` weights) to all `1 < p < ∞`.**
Let `M : (X → ℝ≥0∞) → (X → ℝ≥0∞)` be countably subadditive on a.e. measurable sequences,
positively homogeneous for finite scalars, and preserving a.e. measurability w.r.t. `μ`. Fix
`1 < p < ∞` with Hölder conjugate `q`, and a weight `w` with `0 < w < ∞` a.e. such that
`M` is bounded on `L^q(μ.withDensity (w ^ (1 - q)))` with constant `K₂ ∈ (0, ∞)`. If a pair
`(f, g)` of a.e. measurable nonnegative functions satisfies `∫⁻ f * v ∂μ ≤ N * ∫⁻ g * v ∂μ` for
every a.e. measurable `v` with `M v ≤ (2 * K₂) * v` and `∫⁻ f * v ∂μ ≠ ∞`, then
`∫⁻ f ^ p * w ∂μ ≤ (2 * N) ^ p * ∫⁻ g ^ p * w ∂μ` whenever `∫⁻ f ^ p * w ∂μ ≠ ∞`. -/
theorem lintegral_rpow_mul_le_of_extrapolation_one
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₂ N : ℝ≥0∞} (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hextrap : ∀ v : X → ℝ≥0∞, AEMeasurable v μ → (∀ x, M v x ≤ (2 * K₂) * v x) →
      ∫⁻ x, f x * v x ∂μ ≠ ∞ → ∫⁻ x, f x * v x ∂μ ≤ N * ∫⁻ x, g x * v x ∂μ)
    (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, f x ^ p * w x ∂μ ≤ (2 * N) ^ p * ∫⁻ x, g x ^ p * w x ∂μ := by
  have hp1 : 1 < p := hpq.lt
  have hp0 : 0 < p := hpq.pos
  set I := ∫⁻ x, f x ^ p * w x ∂μ
  set J := ∫⁻ x, g x ^ p * w x ∂μ
  rcases eq_or_ne I 0 with hI0 | hI0
  · simp [hI0]
  -- Step 1: Build the dual Rubio de Francia majorant `H₂` with `‖H₂‖_{L^q(σ)} ≤ 2`.
  set A := I ^ (1 / p)
  have hA0 : A ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hfin).ne'
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  set h₂ : X → ℝ≥0∞ := fun x ↦ (f x / A) ^ (p - 1) * w x
  have hh₂_meas : AEMeasurable h₂ μ := ((hf.div_const A).pow_const _).mul hw
  set H₂ : X → ℝ≥0∞ := rubioDeFrancia M K₂ h₂
  have hH₂_meas : AEMeasurable H₂ μ := aemeasurable_rubioDeFrancia hM_meas K₂ hh₂_meas
  have hH₂_A1 : ∀ x, M H₂ x ≤ (2 * K₂) * H₂ x :=
    apply_rubioDeFrancia_le_of_aemeasurable hM_meas hsub hhom hK₂0 hK₂top hh₂_meas
  have hH₂_norm : (∫⁻ x, H₂ x ^ q * w x ^ (1 - q) ∂μ) ^ (1 / q) ≤ 2 :=
    rubioDeFrancia_dual_norm_le hM_meas hpq hw hw_pos hw_top hK₂0 hK₂top hM_dual hf hI0 hfin
  -- Step 2: Upper-bound `∫⁻ f * H₂` and `∫⁻ g * H₂` via weighted Hölder.
  have hfH₂_ne_top : ∫⁻ x, f x * H₂ x ∂μ ≠ ∞ := by
    have hle : ∫⁻ x, f x * H₂ x ∂μ ≤ A * 2 :=
      (lintegral_mul_le_weighted_holder hpq hw hw_pos hw_top hf hH₂_meas).trans (by gcongr)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hAtop (by norm_num)) hle
  have hgH₂_le : ∫⁻ x, g x * H₂ x ∂μ ≤ 2 * J ^ (1 / p) :=
    ((lintegral_mul_le_weighted_holder hpq hw hw_pos hw_top hg hH₂_meas).trans
      (by gcongr)).trans_eq (mul_comm _ _)
  -- Step 3: Lower-bound `A ≤ ∫⁻ f * H₂`, apply `hextrap`, and raise to the `p`-th power.
  have hA_le : A ≤ (2 * N) * J ^ (1 / p) := by
    have h1 : 1 ≤ ∫⁻ x, (f x / A) * H₂ x ∂μ := by
      have hrew : (fun x ↦ (f x / A) ^ p * w x) = fun x ↦ (f x / A) * h₂ x := by
        ext x; dsimp only [h₂]; rw [← mul_assoc, rpow_eq_mul_rpow_sub_one _ hp1.le]
      rw [← lintegral_div_rpow_mul_eq_one hp0 hI0 hfin, hrew]
      exact lintegral_mono fun x ↦ by gcongr; exact le_rubioDeFrancia M K₂ h₂ x
    have hA_le_int : A ≤ ∫⁻ x, f x * H₂ x ∂μ := by
      have hmul := mul_le_mul_right h1 A
      rw [mul_one, ← lintegral_const_mul' A _ hAtop] at hmul
      exact hmul.trans_eq (lintegral_congr fun x ↦ by
        rw [← mul_assoc, ENNReal.mul_div_cancel hA0 hAtop])
    calc A ≤ ∫⁻ x, f x * H₂ x ∂μ := hA_le_int
      _ ≤ N * ∫⁻ x, g x * H₂ x ∂μ := hextrap H₂ hH₂_meas hH₂_A1 hfH₂_ne_top
      _ ≤ N * (2 * J ^ (1 / p)) := by gcongr
      _ = (2 * N) * J ^ (1 / p) := by ring
  have hrpow := ENNReal.rpow_le_rpow hA_le hp0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hrpow

/-- Helper: algebraic finish of the extrapolation bound from the Hölder lower bound. -/
private theorem extrapolation_finish_algebra {p₀ q₀ : ℝ} (hp₀q₀ : p₀.HolderConjugate q₀)
    {A B N : ℝ≥0∞} (hA0 : A ≠ 0) (hAtop : A ≠ ∞)
    (hlow : 1 ≤ (A ^ (-p₀) * (N * (2 * B ^ p₀))) ^ (1 / p₀) * 8 ^ (1 / q₀)) :
    A ≤ (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) * B := by
  have hp₀_pos : 0 < p₀ := hp₀q₀.pos
  have hstep : 1 ≤ A⁻¹ * (N ^ (1 / p₀) * (2 ^ (1 / p₀) * B)) * 8 ^ (1 / q₀) := by
    refine hlow.trans_eq ?_
    congr 1
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, neg_mul, mul_one_div_cancel hp₀_pos.ne',
      ENNReal.rpow_neg_one, ENNReal.rpow_one]
  have h28 : (2 : ℝ≥0∞) ^ (1 / p₀) * 8 ^ (1 / q₀) = 2 ^ (3 - 2 / p₀) := by
    have h8 : (8 : ℝ≥0∞) = 2 ^ (3 : ℝ) := by norm_num
    rw [h8, ← ENNReal.rpow_mul, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]
    congr 1
    have hq₀_inv : 1 / q₀ = 1 - 1 / p₀ := by
      have hsum := hp₀q₀.inv_add_inv_eq_one; rw [one_div, one_div]; linarith
    rw [hq₀_inv]; ring
  have hmul := mul_le_mul_right hstep A
  rw [mul_one] at hmul
  calc A ≤ A * (A⁻¹ * (N ^ (1 / p₀) * (2 ^ (1 / p₀) * B)) * 8 ^ (1 / q₀)) := hmul
    _ = (A * A⁻¹) * ((2 ^ (1 / p₀) * 8 ^ (1 / q₀)) * N ^ (1 / p₀) * B) := by ring
    _ = (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) * B := by
        rw [ENNReal.mul_inv_cancel hA0 hAtop, one_mul, h28]

/-- Helper: in `lintegral_rpow_mul_le_of_extrapolation`, if `I > 0` and `J = 0 ∨ N = 0`,
then applying `hextrap` to `H₁ = R(f / A)` contradicts `one_le_factored_holder_bound`. -/
private theorem extrapolation_absurd_of_zero
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p₀ q₀ p : ℝ} (hp₀q₀ : p₀.HolderConjugate q₀) (hp1 : 1 < p)
    {w f g H₂ : X → ℝ≥0∞} (hw : AEMeasurable w μ) (hw_ne0 : ∀ᵐ x ∂μ, w x ≠ 0)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hH₂_meas : AEMeasurable H₂ μ) (hH₂_top : ∀ᵐ x ∂μ, H₂ x ≠ ∞)
    {K₁ K₂ N : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞)
    (hH₂_A1 : ∀ x, M H₂ x ≤ (2 * K₂) * H₂ x)
    (hM_primal : ∀ u, AEMeasurable u (μ.withDensity w) →
      eLpNorm (M u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    (hextrap : ∀ v₀ v₁ : X → ℝ≥0∞, AEMeasurable v₀ μ → AEMeasurable v₁ μ →
      (∀ x, M v₀ x ≤ (2 * K₂) * v₀ x) → (∀ x, M v₁ x ≤ (2 * K₁) * v₁ x) →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≠ ∞ →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ)
    (hI0 : ∫⁻ x, f x ^ p * w x ∂μ ≠ 0) (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞)
    (hH₂_ge : ∀ x, (f x / (∫⁻ y, f y ^ p * w y ∂μ) ^ (1 / p)) ^ (p - 1) * w x ≤ H₂ x)
    (hfH₂_fin : ∫⁻ x, f x * H₂ x ∂μ ≠ ∞)
    (hJN0 : ∫⁻ x, g x ^ p * w x ∂μ = 0 ∨ N = 0) : False := by
  have hp0 : 0 < p := by linarith
  have hp₀_gt : 1 < p₀ := hp₀q₀.lt
  have hp₀_pos : 0 < p₀ := hp₀q₀.pos
  set A := (∫⁻ y, f y ^ p * w y ∂μ) ^ (1 / p)
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have hM_meas_w : ∀ u, AEMeasurable u (μ.withDensity w) → AEMeasurable (M u) (μ.withDensity w) :=
    fun u hu ↦ (hM_meas u (hu.mono_ac (withDensity_absolutelyContinuous' hw hw_ne0))).mono_ac
      (withDensity_absolutelyContinuous μ w)
  set h₁ : X → ℝ≥0∞ := fun x ↦ f x / A
  have hh₁_meas : AEMeasurable h₁ μ := hf.div_const A
  set H₁ := rubioDeFrancia M K₁ h₁
  have hH₁_meas : AEMeasurable H₁ μ := aemeasurable_rubioDeFrancia hM_meas K₁ hh₁_meas
  have hH₁_fin : ∫⁻ x, H₁ x ^ p * w x ∂μ ≠ ∞ := by
    have hb := lintegral_rubioDeFrancia_rpow_le hM_meas_w hp1.le hK₁0 hK₁top hM_primal
      (hh₁_meas.mono_ac (withDensity_absolutelyContinuous μ w))
    rw [lintegral_withDensity_rpow hw hH₁_meas, lintegral_withDensity_rpow hw hh₁_meas,
      lintegral_div_rpow_mul_eq_one hp0 hI0 hfin, mul_one] at hb
    exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)) hb
  have hf_top : ∀ᵐ x ∂μ, f x ≠ ∞ := ae_ne_top_of_lintegral_rpow_mul_ne_top hp0 hf hw hw_ne0 hfin
  have hfv_fin : ∫⁻ x, f x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hAtop)
      hfH₂_fin) (lintegral_rpow_mul_factored_le hp₀_gt hAtop hf_top (le_rubioDeFrancia M K₁ h₁))
  have hlow := one_le_factored_holder_bound hp₀q₀ hp1 hf hH₁_meas hH₂_meas
    (ae_ne_top_of_lintegral_rpow_mul_ne_top hp0 hH₁_meas hw hw_ne0 hH₁_fin) hH₂_top hI0 hfin
    (le_rubioDeFrancia M K₁ h₁) hH₂_ge
  have hfv_zero : ∫⁻ x, f x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ = 0 := by
    have hle := hextrap H₂ H₁ hH₂_meas hH₁_meas hH₂_A1
      (apply_rubioDeFrancia_le_of_aemeasurable hM_meas hsub hhom hK₁0 hK₁top hh₁_meas) hfv_fin
    rcases hJN0 with hJ0 | hN0
    · have hg0 : ∀ᵐ x ∂μ, g x = 0 := by
        filter_upwards [(lintegral_eq_zero_iff' ((hg.pow_const p).mul hw)).mp hJ0,
          hw_ne0] with x hx hwx
        by_contra hgx
        exact (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hgx) hp0.le).ne'
          ((mul_eq_zero.mp hx).resolve_right hwx)
      have hgv0 : ∫⁻ x, g x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ = 0 := by
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [hg0] with x hx; simp [hx, ENNReal.zero_rpow_of_pos hp₀_pos]
      rw [hgv0, mul_zero] at hle; exact nonpos_iff_eq_zero.mp hle
    · rw [hN0, zero_mul] at hle; exact nonpos_iff_eq_zero.mp hle
  rw [hfv_zero, mul_zero, ENNReal.zero_rpow_of_pos (by positivity), zero_mul] at hlow
  exact absurd hlow (by norm_num)

/-- Helper: `H₁ = rubioDeFrancia M K₁ (f / A + g / B)` has `Lᵖ(w)` norm at most `4`. -/
private theorem rubioDeFrancia_primal_norm_le
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p : ℝ} (hp1 : 1 < p)
    {w f g : X → ℝ≥0∞} (hw : AEMeasurable w μ) (hw_ne0 : ∀ᵐ x ∂μ, w x ≠ 0)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    {K₁ : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞)
    (hM_primal : ∀ u, AEMeasurable u (μ.withDensity w) →
      eLpNorm (M u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    (hI0 : ∫⁻ x, f x ^ p * w x ∂μ ≠ 0) (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞)
    (hJ0 : ∫⁻ x, g x ^ p * w x ∂μ ≠ 0) (hJtop : ∫⁻ x, g x ^ p * w x ∂μ ≠ ∞) :
    let A := (∫⁻ y, f y ^ p * w y ∂μ) ^ (1 / p)
    let B := (∫⁻ y, g y ^ p * w y ∂μ) ^ (1 / p)
    let H₁ := rubioDeFrancia M K₁ (fun x ↦ f x / A + g x / B)
    (∫⁻ x, H₁ x ^ p * w x ∂μ) ^ (1 / p) ≤ 4 := by
  intro A B H₁
  have hp0 : 0 < p := by linarith
  have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1.le
  have hM_meas_w : ∀ u, AEMeasurable u (μ.withDensity w) → AEMeasurable (M u) (μ.withDensity w) :=
    fun u hu ↦ (hM_meas u (hu.mono_ac (withDensity_absolutelyContinuous' hw hw_ne0))).mono_ac
      (withDensity_absolutelyContinuous μ w)
  have hh₁_meas : AEMeasurable (fun x ↦ f x / A + g x / B) μ :=
    (hf.div_const A).add (hg.div_const B)
  have hH₁_meas : AEMeasurable H₁ μ := aemeasurable_rubioDeFrancia hM_meas K₁ hh₁_meas
  have hh₁_eLp : eLpNorm (fun x ↦ f x / A + g x / B) (ENNReal.ofReal p) (μ.withDensity w) ≤ 2 := by
    calc eLpNorm (fun x ↦ f x / A + g x / B) (ENNReal.ofReal p) (μ.withDensity w)
        ≤ eLpNorm (fun x ↦ f x / A) (ENNReal.ofReal p) (μ.withDensity w) +
            eLpNorm (fun x ↦ g x / B) (ENNReal.ofReal p) (μ.withDensity w) := eLpNorm_add_le hp1'
      _ = 1 + 1 := by
          rw [eLpNorm_withDensity_eq hp0 hw (hf.div_const A),
            eLpNorm_withDensity_eq hp0 hw (hg.div_const B),
            lintegral_div_rpow_mul_eq_one hp0 hI0 hfin,
            lintegral_div_rpow_mul_eq_one hp0 hJ0 hJtop, ENNReal.one_rpow]
      _ = 2 := by norm_num
  have hb := eLpNorm_rubioDeFrancia_le hM_meas_w hp1' hK₁0 hK₁top hM_primal
    (hh₁_meas.mono_ac (withDensity_absolutelyContinuous μ w))
  rw [eLpNorm_withDensity_eq hp0 hw hH₁_meas] at hb
  exact hb.trans ((mul_le_mul_right hh₁_eLp 2).trans_eq (by norm_num))

/-- Helper: a.e. finiteness of `H₂` from its `L^q(w^{1-q})` norm bound `≤ 2`. -/
private theorem ae_ne_top_of_dual_norm_le {q : ℝ} (hq0 : 0 < q)
    {w H₂ : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    (hH₂_meas : AEMeasurable H₂ μ)
    (hH₂_norm : (∫⁻ x, H₂ x ^ q * w x ^ (1 - q) ∂μ) ^ (1 / q) ≤ 2) :
    ∀ᵐ x ∂μ, H₂ x ≠ ∞ := by
  have hfinH₂ : ∫⁻ x, H₂ x ^ q * w x ^ (1 - q) ∂μ ≠ ∞ := by
    have hr := ENNReal.rpow_le_rpow hH₂_norm hq0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one] at hr
    exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le (by norm_num)) hr
  exact ae_ne_top_of_lintegral_rpow_mul_ne_top hq0 hH₂_meas (hw.pow_const _)
    (by filter_upwards [hw_pos, hw_top] with x hx0 hxt; exact (ENNReal.rpow_pos hx0 hxt).ne')
    hfinH₂

/-- Helper: main case `0 < I, J < ∞` and `N ≠ 0` of `lintegral_rpow_mul_le_of_extrapolation`,
using `h₁ = f / A + g / B` and `H₁ = R(h₁)`. -/
private theorem extrapolation_main_case
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p₀ q₀ p q : ℝ} (hp₀q₀ : p₀.HolderConjugate q₀) (hpq : p.HolderConjugate q)
    {w f g H₂ : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hH₂_meas : AEMeasurable H₂ μ) (hH₂_top : ∀ᵐ x ∂μ, H₂ x ≠ ∞)
    {K₁ K₂ N : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞)
    (hH₂_A1 : ∀ x, M H₂ x ≤ (2 * K₂) * H₂ x)
    (hH₂_norm : (∫⁻ x, H₂ x ^ q * w x ^ (1 - q) ∂μ) ^ (1 / q) ≤ 2)
    (hM_primal : ∀ u, AEMeasurable u (μ.withDensity w) →
      eLpNorm (M u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    (hextrap : ∀ v₀ v₁ : X → ℝ≥0∞, AEMeasurable v₀ μ → AEMeasurable v₁ μ →
      (∀ x, M v₀ x ≤ (2 * K₂) * v₀ x) → (∀ x, M v₁ x ≤ (2 * K₁) * v₁ x) →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≠ ∞ →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ)
    (hI0 : ∫⁻ x, f x ^ p * w x ∂μ ≠ 0) (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞)
    (hJ0 : ∫⁻ x, g x ^ p * w x ∂μ ≠ 0) (hJtop : ∫⁻ x, g x ^ p * w x ∂μ ≠ ∞)
    (hH₂_ge : ∀ x, (f x / (∫⁻ y, f y ^ p * w y ∂μ) ^ (1 / p)) ^ (p - 1) * w x ≤ H₂ x)
    (hfH₂_fin : ∫⁻ x, f x * H₂ x ∂μ ≠ ∞) :
    ∫⁻ x, f x ^ p * w x ∂μ ≤
      (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) ^ p * ∫⁻ x, g x ^ p * w x ∂μ := by
  have ⟨hp0, hp₀_gt, hq₀_pos⟩ : 0 < p ∧ 1 < p₀ ∧ 0 < q₀ := ⟨hpq.pos, hp₀q₀.lt, hp₀q₀.symm.pos⟩
  set A := (∫⁻ y, f y ^ p * w y ∂μ) ^ (1 / p)
  set B := (∫⁻ y, g y ^ p * w y ∂μ) ^ (1 / p)
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  have hBtop : B ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hJtop
  have hw_ne0 : ∀ᵐ x ∂μ, w x ≠ 0 := hw_pos.mono fun _ h ↦ h.ne'
  -- Step 1: Build `H₁ = rubioDeFrancia M K₁ (f / A + g / B)` with `‖H₁‖_{Lᵖ(w)} ≤ 4`.
  set h₁ : X → ℝ≥0∞ := fun x ↦ f x / A + g x / B
  have hh₁_meas : AEMeasurable h₁ μ := (hf.div_const A).add (hg.div_const B)
  set H₁ := rubioDeFrancia M K₁ h₁
  have hH₁_meas : AEMeasurable H₁ μ := aemeasurable_rubioDeFrancia hM_meas K₁ hh₁_meas
  have hH₁_norm : (∫⁻ x, H₁ x ^ p * w x ∂μ) ^ (1 / p) ≤ 4 :=
    rubioDeFrancia_primal_norm_le hM_meas hpq.lt hw hw_ne0 hf hg hK₁0 hK₁top hM_primal hI0 hfin
      hJ0 hJtop
  have hH₁_fin : ∫⁻ x, H₁ x ^ p * w x ∂μ ≠ ∞ := by
    have hr := ENNReal.rpow_le_rpow hH₁_norm hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hr
    exact ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (by norm_num)) hr
  -- Step 2: Bound `∫⁻ H₁ * H₂ ≤ 8`, `∫⁻ f ^ p₀ * v < ∞`, and `∫⁻ g ^ p₀ * v ≤ 2 * B ^ p₀`.
  have hH₁H₂_le : ∫⁻ x, H₁ x * H₂ x ∂μ ≤ 8 :=
    ((lintegral_mul_le_weighted_holder hpq hw hw_pos hw_top hH₁_meas hH₂_meas).trans
      (mul_le_mul' hH₁_norm hH₂_norm)).trans_eq (by norm_num)
  have hfv_fin : ∫⁻ x, f x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by linarith) hAtop)
      hfH₂_fin) (lintegral_rpow_mul_factored_le hp₀_gt hAtop
        (ae_ne_top_of_lintegral_rpow_mul_ne_top hp0 hf hw hw_ne0 hfin)
        fun x ↦ le_self_add.trans (le_rubioDeFrancia M K₁ h₁ x))
  have hgv_le : ∫⁻ x, g x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ ≤ 2 * B ^ p₀ := by
    have h1 := lintegral_rpow_mul_factored_le (H₂ := H₂) hp₀_gt hBtop
      (ae_ne_top_of_lintegral_rpow_mul_ne_top hp0 hg hw hw_ne0 hJtop)
      fun x ↦ le_add_self.trans (le_rubioDeFrancia M K₁ h₁ x)
    have hgH₂ : ∫⁻ x, g x * H₂ x ∂μ ≤ B * 2 :=
      (lintegral_mul_le_weighted_holder hpq hw hw_pos hw_top hg hH₂_meas).trans (by gcongr)
    calc ∫⁻ x, g x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ
        ≤ B ^ (p₀ - 1) * (B * 2) := h1.trans (by gcongr)
      _ = 2 * (B * B ^ (p₀ - 1)) := by ring
      _ = 2 * B ^ p₀ := by rw [← rpow_eq_mul_rpow_sub_one B hp₀_gt.le]
  -- Step 3: Combine the Hölder lower bound with `hextrap` and raise to the `p`-th power.
  have hlow := one_le_factored_holder_bound hp₀q₀ hpq.lt hf hH₁_meas hH₂_meas
    (ae_ne_top_of_lintegral_rpow_mul_ne_top hp0 hH₁_meas hw hw_ne0 hH₁_fin) hH₂_top hI0 hfin
    (fun x ↦ le_self_add.trans (le_rubioDeFrancia M K₁ h₁ x)) hH₂_ge
  have hfv_le_N : ∫⁻ x, f x ^ p₀ * (H₂ x * H₁ x ^ (1 - p₀)) ∂μ ≤ N * (2 * B ^ p₀) :=
    (hextrap H₂ H₁ hH₂_meas hH₁_meas hH₂_A1
      (apply_rubioDeFrancia_le_of_aemeasurable hM_meas hsub hhom hK₁0 hK₁top hh₁_meas)
      hfv_fin).trans (by gcongr)
  have hA_le : A ≤ (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) * B :=
    extrapolation_finish_algebra hp₀q₀ (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hfin).ne'
      hAtop (hlow.trans (by gcongr))
  have hrpow := ENNReal.rpow_le_rpow hA_le hp0.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hrpow

/-- **Rubio de Francia's extrapolation theorem** for pairs of nonnegative functions, from any
`1 ≤ p₀ < ∞` to all `1 < p < ∞`.

Let `M : (X → ℝ≥0∞) → (X → ℝ≥0∞)` be countably subadditive on a.e. measurable sequences,
positively homogeneous for finite scalars, and preserving a.e. measurability w.r.t. `μ`. Fix
`1 ≤ p₀`, `1 < p < ∞` with Hölder conjugate `q`, and a weight `w` with `0 < w < ∞` a.e.
such that `M` is bounded on `Lᵖ(μ.withDensity w)` with constant `K₁ ∈ (0, ∞)` and on
`L^q(μ.withDensity (w ^ (1 - q)))` with constant `K₂ ∈ (0, ∞)`. If a pair `(f, g)` of a.e.
measurable nonnegative functions satisfies

`∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤ N * ∫⁻ x, g x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ`

for all a.e. measurable `v₀, v₁` with `M v₀ ≤ (2 * K₂) * v₀`, `M v₁ ≤ (2 * K₁) * v₁`, and
finite left-hand side, then

`∫⁻ x, f x ^ p * w x ∂μ ≤ (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) ^ p * ∫⁻ x, g x ^ p * w x ∂μ`

whenever `∫⁻ x, f x ^ p * w x ∂μ ≠ ∞`. -/
theorem lintegral_rpow_mul_le_of_extrapolation
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p₀ p q : ℝ} (hp₀ : 1 ≤ p₀) (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₁ K₂ N : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞) (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_primal : ∀ u, AEMeasurable u (μ.withDensity w) →
      eLpNorm (M u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hextrap : ∀ v₀ v₁ : X → ℝ≥0∞, AEMeasurable v₀ μ → AEMeasurable v₁ μ →
      (∀ x, M v₀ x ≤ (2 * K₂) * v₀ x) → (∀ x, M v₁ x ≤ (2 * K₁) * v₁ x) →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≠ ∞ →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ)
    (hfin : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, f x ^ p * w x ∂μ ≤
      (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) ^ p * ∫⁻ x, g x ^ p * w x ∂μ := by
  -- Step 1: Handle `p₀ = 1` via `lintegral_rpow_mul_le_of_extrapolation_one`.
  rcases eq_or_lt_of_le hp₀ with rfl | hp₀_gt
  · have hconst : (2 : ℝ≥0∞) ^ (3 - 2 / (1 : ℝ)) * N ^ (1 / (1 : ℝ)) = 2 * N := by norm_num
    rw [hconst]
    refine lintegral_rpow_mul_le_of_extrapolation_one hsub hhom hM_meas hpq hw hw_pos hw_top
      hK₂0 hK₂top hM_dual hf hg (fun v hv hv_A1 hfv_fin ↦ ?_) hfin
    have h1 := hextrap v (rubioDeFrancia M K₁ (fun _ ↦ 1)) hv
      (aemeasurable_rubioDeFrancia hM_meas K₁ aemeasurable_const) hv_A1
      (apply_rubioDeFrancia_le_of_aemeasurable hM_meas hsub hhom hK₁0 hK₁top aemeasurable_const)
    simpa using h1 (by simpa using hfv_fin)
  -- Step 2: Setup for `1 < p₀` and trivial cases `I = 0` or `J = ∞ ∧ N ≠ 0`.
  have hp₀_pos : 0 < p₀ := by linarith
  have hp₀q₀ : p₀.HolderConjugate (p₀ / (p₀ - 1)) := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp₀_gt, by field_simp [hp₀_pos.ne', (sub_pos.mpr hp₀_gt).ne']; ring⟩
  set I := ∫⁻ x, f x ^ p * w x ∂μ
  set J := ∫⁻ x, g x ^ p * w x ∂μ
  rcases eq_or_ne I 0 with hI0 | hI0
  · simp [hI0]
  by_cases hJN : J = ∞ ∧ N ≠ 0
  · have hC0 : (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) ^ p ≠ 0 :=
      (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr (mul_ne_zero
        (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
        (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr hJN.2) (by positivity)).ne'))
        hpq.pos.le).ne'
    rw [hJN.1, ENNReal.mul_top hC0]; exact le_top
  -- Step 3: Build the dual majorant `H₂` and dispatch to `J = 0 ∨ N = 0` or the main case.
  have hp0 : 0 < p := hpq.pos
  set A := I ^ (1 / p)
  have hAtop : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin
  set h₂ : X → ℝ≥0∞ := fun x ↦ (f x / A) ^ (p - 1) * w x
  have hh₂_meas : AEMeasurable h₂ μ := ((hf.div_const A).pow_const _).mul hw
  set H₂ : X → ℝ≥0∞ := rubioDeFrancia M K₂ h₂
  have hH₂_meas : AEMeasurable H₂ μ := aemeasurable_rubioDeFrancia hM_meas K₂ hh₂_meas
  have hH₂_A1 : ∀ x, M H₂ x ≤ (2 * K₂) * H₂ x :=
    apply_rubioDeFrancia_le_of_aemeasurable hM_meas hsub hhom hK₂0 hK₂top hh₂_meas
  have hH₂_norm : (∫⁻ x, H₂ x ^ q * w x ^ (1 - q) ∂μ) ^ (1 / q) ≤ 2 :=
    rubioDeFrancia_dual_norm_le hM_meas hpq hw hw_pos hw_top hK₂0 hK₂top hM_dual hf hI0 hfin
  have hH₂_top : ∀ᵐ x ∂μ, H₂ x ≠ ∞ :=
    ae_ne_top_of_dual_norm_le hpq.symm.pos hw hw_pos hw_top hH₂_meas hH₂_norm
  have hfH₂_fin : ∫⁻ x, f x * H₂ x ∂μ ≠ ∞ := by
    have hle : ∫⁻ x, f x * H₂ x ∂μ ≤ A * 2 :=
      (lintegral_mul_le_weighted_holder hpq hw hw_pos hw_top hf hH₂_meas).trans (by gcongr)
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top hAtop (by norm_num)) hle
  by_cases hJN0 : J = 0 ∨ N = 0
  · exact (extrapolation_absurd_of_zero hsub hhom hM_meas hp₀q₀ hpq.lt hw
      (hw_pos.mono fun _ h ↦ h.ne') hf hg hH₂_meas hH₂_top hK₁0 hK₁top hH₂_A1 hM_primal
      hextrap hI0 hfin (le_rubioDeFrancia M K₂ h₂) hfH₂_fin hJN0).elim
  · push Not at hJN0
    exact extrapolation_main_case hsub hhom hM_meas hp₀q₀ hpq hw hw_pos hw_top hf hg hH₂_meas
      hH₂_top hK₁0 hK₁top hH₂_A1 hH₂_norm hM_primal hextrap hI0 hfin hJN0.1
      (fun h ↦ hJN ⟨h, hJN0.2⟩) (le_rubioDeFrancia M K₂ h₂) hfH₂_fin

/-- **Rubio de Francia's extrapolation theorem** (`eLpNorm` form on `μ.withDensity w`). -/
theorem eLpNorm_le_of_extrapolation
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p₀ p q : ℝ} (hp₀ : 1 ≤ p₀) (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₁ K₂ N : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞) (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_primal : ∀ u, AEMeasurable u (μ.withDensity w) →
      eLpNorm (M u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f g : X → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hextrap : ∀ v₀ v₁ : X → ℝ≥0∞, AEMeasurable v₀ μ → AEMeasurable v₁ μ →
      (∀ x, M v₀ x ≤ (2 * K₂) * v₀ x) → (∀ x, M v₁ x ≤ (2 * K₁) * v₁ x) →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≠ ∞ →
      ∫⁻ x, f x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ)
    (hfin : eLpNorm f (ENNReal.ofReal p) (μ.withDensity w) ≠ ∞) :
    eLpNorm f (ENNReal.ofReal p) (μ.withDensity w) ≤
      (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) * eLpNorm g (ENNReal.ofReal p) (μ.withDensity w) := by
  have hp0 : 0 < p := hpq.pos
  rw [eLpNorm_withDensity_eq hp0 hw hf] at hfin ⊢
  rw [eLpNorm_withDensity_eq hp0 hw hg]
  have hfin' : ∫⁻ x, f x ^ p * w x ∂μ ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hfin
    exact hfin rfl
  have hle := lintegral_rpow_mul_le_of_extrapolation hsub hhom hM_meas hp₀ hpq hw hw_pos hw_top
    hK₁0 hK₁top hK₂0 hK₂top hM_primal hM_dual hf hg hextrap hfin'
  -- Raise both sides of the `lintegral` bound to the power `1 / p`.
  have hr := ENNReal.rpow_le_rpow hle (show 0 ≤ 1 / p by positivity)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hr

/-- Helper: a.e. measurability of the `ℓ^{p₀}` norm `(∑' i, u i ^ p₀) ^ (1 / p₀)` of a countable
family of a.e. measurable functions. -/
private theorem aemeasurable_tsum_rpow_inv {ι : Type*} [Countable ι] {p₀ : ℝ}
    {u : ι → X → ℝ≥0∞} (hu : ∀ i, AEMeasurable (u i) μ) :
    AEMeasurable (fun x ↦ (∑' i, u i x ^ p₀) ^ (1 / p₀)) μ := by
  have := Encodable.ofCountable ι
  set s : ℕ → Finset ι := fun n ↦
    (Finset.range n).preimage Encodable.encode Encodable.encode_injective.injOn
  have hs : ∀ t : Finset ι, ∃ n, t ⊆ s n := fun t ↦
    ⟨t.sup Encodable.encode + 1, fun i hi ↦ by
      simpa [s, Nat.lt_succ_iff] using Finset.le_sup (f := Encodable.encode) hi⟩
  have hrew : (fun x ↦ ∑' i, u i x ^ p₀) = fun x ↦ ⨆ n, ∑ i ∈ s n, u i x ^ p₀ := by
    ext x; exact tsum_eq_iSup_sum' s hs
  exact (hrew ▸ AEMeasurable.iSup fun n ↦
    Finset.aemeasurable_fun_sum _ fun i _ ↦ (hu i).pow_const p₀).pow_const (1 / p₀)

/-- Helper: Tonelli identity for the `p₀`-th power of the `ℓ^{p₀}` norm against a weight `v`. -/
private theorem lintegral_tsum_rpow_inv_rpow_mul {ι : Type*} [Countable ι] {p₀ : ℝ}
    (hp₀_pos : 0 < p₀) {u : ι → X → ℝ≥0∞} (hu : ∀ i, AEMeasurable (u i) μ)
    {v : X → ℝ≥0∞} (hv : AEMeasurable v μ) :
    ∫⁻ x, ((∑' i, u i x ^ p₀) ^ (1 / p₀)) ^ p₀ * v x ∂μ =
      ∑' i, ∫⁻ x, u i x ^ p₀ * v x ∂μ := by
  have h1 : (fun x ↦ ((∑' i, u i x ^ p₀) ^ (1 / p₀)) ^ p₀ * v x) =
      fun x ↦ ∑' i, u i x ^ p₀ * v x := by
    ext x
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp₀_pos.ne', ENNReal.rpow_one,
      ENNReal.tsum_mul_right]
  rw [h1]
  exact lintegral_tsum (f := fun i x ↦ u i x ^ p₀ * v x) fun i ↦
    ((hu i).pow_const p₀).mul hv

/-- **Vector-valued Rubio de Francia extrapolation** (`lintegral` form).
From a uniform weighted `L^{p₀}` bound for a countable family of pairs `(f i, g i)` at a single
exponent `1 ≤ p₀ < ∞`, Tonelli's theorem gives the `L^{p₀}` bound for the `ℓ^{p₀}`-norm pair
`((∑' i, f i ^ p₀) ^ (1 / p₀), (∑' i, g i ^ p₀) ^ (1 / p₀))`, and Rubio de Francia extrapolation
yields the weighted `Lᵖ(ℓ^{p₀})` inequality for every `1 < p < ∞`. -/
theorem lintegral_rpow_tsum_rpow_mul_le_of_extrapolation
    {ι : Type*} [Countable ι]
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p₀ p q : ℝ} (hp₀ : 1 ≤ p₀) (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₁ K₂ N : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞) (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_primal : ∀ u, AEMeasurable u (μ.withDensity w) →
      eLpNorm (M u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f g : ι → X → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) (hg : ∀ i, AEMeasurable (g i) μ)
    (hextrap : ∀ (i : ι) (v₀ v₁ : X → ℝ≥0∞), AEMeasurable v₀ μ → AEMeasurable v₁ μ →
      (∀ x, M v₀ x ≤ (2 * K₂) * v₀ x) → (∀ x, M v₁ x ≤ (2 * K₁) * v₁ x) →
      ∫⁻ x, f i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≠ ∞ →
      ∫⁻ x, f i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ)
    (hfin : ∫⁻ x, ((∑' i, f i x ^ p₀) ^ (1 / p₀)) ^ p * w x ∂μ ≠ ∞) :
    ∫⁻ x, ((∑' i, f i x ^ p₀) ^ (1 / p₀)) ^ p * w x ∂μ ≤
      (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) ^ p *
        ∫⁻ x, ((∑' i, g i x ^ p₀) ^ (1 / p₀)) ^ p * w x ∂μ := by
  have hp₀_pos : 0 < p₀ := lt_of_lt_of_le zero_lt_one hp₀
  refine lintegral_rpow_mul_le_of_extrapolation hsub hhom hM_meas hp₀ hpq hw hw_pos hw_top
    hK₁0 hK₁top hK₂0 hK₂top hM_primal hM_dual (aemeasurable_tsum_rpow_inv hf)
    (aemeasurable_tsum_rpow_inv hg) (fun v₀ v₁ hv₀ hv₁ hv₀_A1 hv₁_A1 hF_fin ↦ ?_) hfin
  set v : X → ℝ≥0∞ := fun x ↦ v₀ x * v₁ x ^ (1 - p₀)
  have hv_meas : AEMeasurable v μ := hv₀.mul (hv₁.pow_const _)
  rw [lintegral_tsum_rpow_inv_rpow_mul hp₀_pos hf hv_meas] at hF_fin ⊢
  rw [lintegral_tsum_rpow_inv_rpow_mul hp₀_pos hg hv_meas, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i ↦ hextrap i v₀ v₁ hv₀ hv₁ hv₀_A1 hv₁_A1 ?_
  exact ne_top_of_le_ne_top hF_fin (le_tsum (f := fun j ↦ ∫⁻ x, f j x ^ p₀ * v x ∂μ) i)

/-- **Vector-valued Rubio de Francia extrapolation** (`eLpNorm` form on `μ.withDensity w`). -/
theorem eLpNorm_tsum_rpow_rpow_inv_le_of_extrapolation
    {ι : Type*} [Countable ι]
    {M : (X → ℝ≥0∞) → (X → ℝ≥0∞)}
    (hsub : ∀ (u : ℕ → X → ℝ≥0∞), (∀ k, AEMeasurable (u k) μ) →
      ∀ x, M (fun y ↦ ∑' k, u k y) x ≤ ∑' k, M (u k) x)
    (hhom : ∀ (c : ℝ≥0∞) (u : X → ℝ≥0∞) (x : X), c ≠ ∞ → M (fun y ↦ c * u y) x ≤ c * M u x)
    (hM_meas : ∀ u, AEMeasurable u μ → AEMeasurable (M u) μ)
    {p₀ p q : ℝ} (hp₀ : 1 ≤ p₀) (hpq : p.HolderConjugate q)
    {w : X → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_pos : ∀ᵐ x ∂μ, 0 < w x) (hw_top : ∀ᵐ x ∂μ, w x ≠ ∞)
    {K₁ K₂ N : ℝ≥0∞} (hK₁0 : K₁ ≠ 0) (hK₁top : K₁ ≠ ∞) (hK₂0 : K₂ ≠ 0) (hK₂top : K₂ ≠ ∞)
    (hM_primal : ∀ u, AEMeasurable u (μ.withDensity w) →
      eLpNorm (M u) (ENNReal.ofReal p) (μ.withDensity w) ≤
        K₁ * eLpNorm u (ENNReal.ofReal p) (μ.withDensity w))
    (hM_dual : ∀ u, AEMeasurable u (μ.withDensity fun x ↦ w x ^ (1 - q)) →
      eLpNorm (M u) (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)) ≤
        K₂ * eLpNorm u (ENNReal.ofReal q) (μ.withDensity fun x ↦ w x ^ (1 - q)))
    {f g : ι → X → ℝ≥0∞} (hf : ∀ i, AEMeasurable (f i) μ) (hg : ∀ i, AEMeasurable (g i) μ)
    (hextrap : ∀ (i : ι) (v₀ v₁ : X → ℝ≥0∞), AEMeasurable v₀ μ → AEMeasurable v₁ μ →
      (∀ x, M v₀ x ≤ (2 * K₂) * v₀ x) → (∀ x, M v₁ x ≤ (2 * K₁) * v₁ x) →
      ∫⁻ x, f i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≠ ∞ →
      ∫⁻ x, f i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ ≤
        N * ∫⁻ x, g i x ^ p₀ * (v₀ x * v₁ x ^ (1 - p₀)) ∂μ)
    (hfin : eLpNorm (fun x ↦ (∑' i, f i x ^ p₀) ^ (1 / p₀))
      (ENNReal.ofReal p) (μ.withDensity w) ≠ ∞) :
    eLpNorm (fun x ↦ (∑' i, f i x ^ p₀) ^ (1 / p₀)) (ENNReal.ofReal p) (μ.withDensity w) ≤
      (2 ^ (3 - 2 / p₀) * N ^ (1 / p₀)) *
        eLpNorm (fun x ↦ (∑' i, g i x ^ p₀) ^ (1 / p₀)) (ENNReal.ofReal p) (μ.withDensity w) := by
  have hp0 : 0 < p := hpq.pos
  rw [eLpNorm_withDensity_eq hp0 hw (aemeasurable_tsum_rpow_inv hf)] at hfin ⊢
  rw [eLpNorm_withDensity_eq hp0 hw (aemeasurable_tsum_rpow_inv hg)]
  have hfin' : ∫⁻ x, ((∑' i, f i x ^ p₀) ^ (1 / p₀)) ^ p * w x ∂μ ≠ ∞ := by
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos (by positivity)] at hfin
    exact hfin rfl
  have hle := lintegral_rpow_tsum_rpow_mul_le_of_extrapolation hsub hhom hM_meas hp₀ hpq hw hw_pos
    hw_top hK₁0 hK₁top hK₂0 hK₂top hM_primal hM_dual hf hg hextrap hfin'
  -- Raise both sides of the `lintegral` bound to the power `1 / p`.
  have hr := ENNReal.rpow_le_rpow hle (show 0 ≤ 1 / p by positivity)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hr

end Extrapolation

end TauCeti
