/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Meromorphic.NormalForm
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Quadratic
public import TauCeti.NumberTheory.LSeries.EntireExtension
import TauCeti.Analysis.Complex.ClosedHalfPlane
import TauCeti.Analysis.Complex.HalfPlaneIdentity
import TauCeti.Analysis.Complex.RemovableSingularity
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Liouville.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Nonvanishing
import TauCeti.NumberTheory.LSeries.Landau
import TauCeti.NumberTheory.LSeries.Twist
import TauCeti.NumberTheory.NumberField.DedekindZeta.Basic
import TauCeti.NumberTheory.NumberField.DedekindZeta.Limits

/-!
# Landau's nonvanishing theorem for quadratic ideal weights

Let `K` be a number field and `χ : TauCeti.MultiplicativeIdealWeight K` a completely multiplicative
ideal weight whose pointwise square `χ ^ 2` is trivial on its good ideals, or more generally a
purely imaginary norm twist `I ↦ N(I) ^ (u * I)` on its good ideals. While `3-4-1` rules out zeros
of `L(χ, s)` on `Re s = 1` away from `s = 1 + (u / 2) * I`, it misses that point because
`L(χ ^ 2, 2s - 1)` has a pole there. This file closes the exceptional point without assuming
partial-sum cancellation:

1. For `(χ ^ 2).IsTrivialOnGood`, `1 * χ` has nonnegative norm coefficients
   (`normCoeff_convolution_one_nonneg`) and abscissa in `[1 / 2, 1]`. By
   `TauCeti.LSeries.abscissaOfAbsConv_le_of_differentiableOn`, any holomorphic continuation `F` of
   `ζ_K(s) L(χ, s)` to `Re s > σ₁` forces `abscissaOfAbsConv (1 * χ) ≤ σ₁`, hence `1 / 2 ≤ σ₁`;
   on `Re s > 1 / 2`, `ζ_K(2σ) ≤ L(1 * χ, σ)` forces `(F σ).re → +∞` as `σ → (1 / 2)⁺`.
2. If `Z` continues `ζ_K` holomorphically to `{s | 1 / 2 < s.re} \ {1}` and `L` continues `L(χ, ·)`
   holomorphically to `{s | 1 / 2 < s.re}` with `L 1 = 0`, the simple pole of `Z` at `1` cancels
   the zero of `L`, forcing `(Z σ * L σ).re → +∞` as `σ → (1 / 2)⁺`. Thus `L 1 ≠ 0` whenever this
   blowup fails (e.g. continuity at `1 / 2`).
3. Twisting by `N(I) ^ (-(u / 2) * I)` reduces `(χ ^ 2).IsNormTwistOnGood u` to `u = 0` and gives
   `L (1 + (u / 2) * I) ≠ 0`. Combining this with the Euler product and `3-4-1` yields
   branch-minimal `L s ≠ 0` and `meromorphicOrderAt L s = 0` criteria on `Re s ≥ 1`.
4. Over fields with `[K : ℚ] = 1`, `exists_differentiableOn_eq_dedekindZeta` supplies `Z` on
   `{s | 0 < s.re} \ {1}`. Sharpness: `Convolution/Liouville/Continuation.lean` shows local
   continuation across `s = 1` alone does not rule out `L 1 = 0`.

## Main results

* `abscissaOfAbsConv_normCoeff_convolution_one_le_of_differentiableOn`,
  `not_hasEntireExtension_normCoeff_convolution_one`,
  `not_differentiableOn_of_lt_half_of_eqOn_dedekindZeta_mul`, and
  `tendsto_re_atTop_of_differentiableOn_eqOn_dedekindZeta_mul` (in `MultiplicativeIdealWeight`).
* `apply_one_ne_zero_of_eqOn_LSeries`, `apply_one_ne_zero_of_continuousAt_half`,
  `apply_one_ne_zero_of_differentiableOn_re_gt`,
  `apply_one_add_div_two_mul_I_ne_zero_of_isNormTwistOnGood_sq`, and
  `apply_one_add_div_two_mul_I_ne_zero_of_isNormTwistOnGood_sq_of_continuousAt`.
* `ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq`,
  `ne_zero_of_eqOn_LSeries_of_one_le_re_of_isTrivialOnGood_sq`,
  `ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq_of_continuousAt`,
  `meromorphicOrderAt_eq_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq`, and
  `ne_zero_of_eqOn_LSeries_of_one_le_re_of_finrank_eq_one`.

## References

* E. Landau, *Über die zu einem algebraischen Zahlkörper gehörige Zetafunction...*,
  J. Reine Angew. Math. 125 (1903), 64–188.
* H. Davenport, *Multiplicative Number Theory*, Chapter 4; J. Neukirch, Chapter VII, §5–§6.
* Mathlib's `DirichletCharacter.LFunction_ne_zero_of_one_le_re` in
  `Mathlib/NumberTheory/LSeries/Nonvanishing.lean` (M. Stoll, D. Loeffler, T. Tao).
-/

public section

namespace TauCeti.MultiplicativeIdealWeight

open Complex Filter IsDedekindDomain NumberField Set
open scoped ComplexOrder NumberField Topology

variable {K : Type*} [Field K] [NumberField K]

/-! ### Landau obstructions for `ζ_K(s) L(χ, s)` -/

/-- Any continuation `F` of `ζ_K(s) L(χ, s)` holomorphic on `Re s > τ` with `abscissaOfAbsConv ≤ τ`
agrees with `L(1 * χ, s)` throughout `Re s > τ`. -/
private theorem eqOn_LSeries_convolution_one_of_eqOn_dedekindZeta_mul
    {χ : MultiplicativeIdealWeight K} (hχ : (χ ^ 2).IsTrivialOnGood) {τ : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {s | τ < s.re})
    (hFeq : EqOn F
      (fun s ↦ dedekindZeta K s * LSeries (normCoeff K χ.toIdealArithmeticFunction) s)
      {s | 1 < s.re})
    (habs : LSeries.abscissaOfAbsConv
      (normCoeff K (IdealArithmeticFunction.convolution 1 χ.toIdealArithmeticFunction)) ≤
        (τ : EReal)) :
    EqOn F
      (LSeries (normCoeff K (IdealArithmeticFunction.convolution 1 χ.toIdealArithmeticFunction)))
      {s | τ < s.re} := by
  set a : ℕ → ℂ :=
    ⇑(normCoeff K (IdealArithmeticFunction.convolution 1 χ.toIdealArithmeticFunction))
  have hLdiff : DifferentiableOn ℂ (LSeries a) {s | τ < s.re} :=
    (LSeries_differentiableOn a).mono fun _ hs ↦
      habs.trans_lt (by simpa only [mem_ofPred_eq] using EReal.coe_lt_coe_iff.mpr hs)
  exact hF.eqOn_of_eqOn_re_gt hLdiff fun s hs ↦ by
    rw [hFeq hs, LSeries_normCoeff_convolution_one_eq_dedekindZeta_mul hs
      (LSeriesSummable_normCoeff_of_isTrivialOnGood_sq hχ hs)]

/-- **Abscissa pushdown for `1 * χ`.** If `(χ ^ 2).IsTrivialOnGood` and `F` is holomorphic on
`Re s > σ₁` agreeing with `ζ_K(s) L(χ, s)` on `Re s > 1`, then the abscissa of absolute
convergence of `L(1 * χ, ·)` is at most `σ₁`. -/
theorem abscissaOfAbsConv_normCoeff_convolution_one_le_of_differentiableOn
    {χ : MultiplicativeIdealWeight K} (hχ : (χ ^ 2).IsTrivialOnGood) {σ₁ : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {s | σ₁ < s.re})
    (hFeq : EqOn F
      (fun s ↦ dedekindZeta K s * LSeries (normCoeff K χ.toIdealArithmeticFunction) s)
      {s | 1 < s.re}) :
    LSeries.abscissaOfAbsConv
      (normCoeff K (IdealArithmeticFunction.convolution 1 χ.toIdealArithmeticFunction)) ≤ σ₁ := by
  set a : ℕ → ℂ :=
    ⇑(normCoeff K (IdealArithmeticFunction.convolution 1 χ.toIdealArithmeticFunction))
  have htop : LSeries.abscissaOfAbsConv a ≠ ⊤ :=
    ((abscissaOfAbsConv_normCoeff_convolution_one_le_one hχ).trans_lt (EReal.coe_lt_top 1)).ne
  have hbot : LSeries.abscissaOfAbsConv a ≠ ⊥ :=
    ((EReal.bot_lt_coe (1 / 2 : ℝ)).trans_le
      (half_le_abscissaOfAbsConv_normCoeff_convolution_one hχ)).ne'
  set σ : ℝ := (LSeries.abscissaOfAbsConv a).toReal
  have hcoe : (σ : EReal) = LSeries.abscissaOfAbsConv a := EReal.coe_toReal htop hbot
  have hEq : EqOn F (LSeries a) {s | max σ₁ σ < s.re} :=
    eqOn_LSeries_convolution_one_of_eqOn_dedekindZeta_mul hχ
      (hF.mono fun _ hs ↦ (le_max_left σ₁ σ).trans_lt hs) hFeq
      (by rw [← hcoe, EReal.coe_le_coe_iff]; exact le_max_right σ₁ σ)
  exact TauCeti.LSeries.abscissaOfAbsConv_le_of_differentiableOn
    (normCoeff_convolution_one_nonneg hχ) htop hF fun s hs₁ hsa ↦
      hEq (max_lt hs₁ (EReal.coe_lt_coe_iff.mp (hcoe.symm ▸ hsa)))

/-- **No entire extension for `1 * χ`.** When `χ ^ 2` is trivial on its good ideals, the Dirichlet
series of `1 * χ` has no entire extension. -/
theorem not_hasEntireExtension_normCoeff_convolution_one {χ : MultiplicativeIdealWeight K}
    (hχ : (χ ^ 2).IsTrivialOnGood) :
    ¬ LSeries.HasEntireExtension
      (normCoeff K (IdealArithmeticFunction.convolution 1 χ.toIdealArithmeticFunction)) :=
  fun h ↦ not_lt_of_ge (TauCeti.LSeries.abscissaOfAbsConv_eq_bot_of_hasEntireExtension
    (normCoeff_convolution_one_nonneg hχ) h ▸
      half_le_abscissaOfAbsConv_normCoeff_convolution_one hχ) (EReal.bot_lt_coe _)

/-- **No holomorphic continuation of `ζ_K(s) L(χ, s)` past `Re s = 1 / 2`.** If `χ ^ 2` is trivial
on its good ideals and `σ₁ < 1 / 2`, no function holomorphic on `Re s > σ₁` can agree with
`ζ_K(s) L(χ, s)` on `Re s > 1`. -/
theorem not_differentiableOn_of_lt_half_of_eqOn_dedekindZeta_mul {χ : MultiplicativeIdealWeight K}
    (hχ : (χ ^ 2).IsTrivialOnGood) {σ₁ : ℝ} (hσ₁ : σ₁ < 1 / 2) {F : ℂ → ℂ}
    (hFeq : EqOn F
      (fun s ↦ dedekindZeta K s * LSeries (normCoeff K χ.toIdealArithmeticFunction) s)
      {s | 1 < s.re}) :
    ¬ DifferentiableOn ℂ F {s | σ₁ < s.re} :=
  fun hF ↦ not_lt_of_ge (EReal.coe_le_coe_iff.mp <|
    (half_le_abscissaOfAbsConv_normCoeff_convolution_one hχ).trans
      (abscissaOfAbsConv_normCoeff_convolution_one_le_of_differentiableOn hχ hF hFeq)) hσ₁

/-- **Sharp boundary blowup at `Re s = 1 / 2`.** If `χ ^ 2` is trivial on its good ideals and `F`
continues `ζ_K(s) L(χ, s)` holomorphically to the sharp half-plane `Re s > 1 / 2`, then
`(F σ).re → +∞` as real `σ → (1 / 2)⁺`. -/
theorem tendsto_re_atTop_of_differentiableOn_eqOn_dedekindZeta_mul
    {χ : MultiplicativeIdealWeight K} (hχ : (χ ^ 2).IsTrivialOnGood) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {s | (1 / 2 : ℝ) < s.re})
    (hFeq : EqOn F
      (fun s ↦ dedekindZeta K s * LSeries (normCoeff K χ.toIdealArithmeticFunction) s)
      {s | 1 < s.re}) :
    Tendsto (fun σ : ℝ ↦ (F σ).re) (𝓝[>] (1 / 2 : ℝ)) atTop := by
  set a : ℕ → ℂ :=
    ⇑(normCoeff K (IdealArithmeticFunction.convolution 1 χ.toIdealArithmeticFunction))
  have habs_le : LSeries.abscissaOfAbsConv a ≤ ((1 / 2 : ℝ) : EReal) :=
    abscissaOfAbsConv_normCoeff_convolution_one_le_of_differentiableOn hχ hF hFeq
  have hFeqhalf := eqOn_LSeries_convolution_one_of_eqOn_dedekindZeta_mul hχ hF hFeq habs_le
  have h2 : Tendsto (fun σ : ℝ ↦ 2 * σ) (𝓝[>] (1 / 2 : ℝ)) (𝓝[>] 1) := by
    simpa [mul_one_div_cancel (two_ne_zero : (2 : ℝ) ≠ 0)] using
      Filter.TendstoNhdsWithinIoi.const_mul (by norm_num : (0 : ℝ) < 2)
        (tendsto_id : Tendsto id (𝓝[>] (1 / 2 : ℝ)) (𝓝[>] (1 / 2 : ℝ)))
  refine Filter.tendsto_atTop_mono' _ ?_ ((tendsto_re_dedekindZeta_nhdsGT_one K).comp h2)
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : (1 / 2 : ℝ) < σ)
  have hsum : LSeriesSummable a σ := LSeriesSummable_of_abscissaOfAbsConv_lt_re
    (habs_le.trans_lt (by simpa using (EReal.coe_lt_coe_iff.mpr hσ)))
  rw [hFeqhalf (by simpa using hσ)]
  exact (Complex.le_def.mp (dedekindZeta_two_mul_le_LSeries_convolution_one hχ hsum)).1

/-! ### Pole cancellation and Landau nonvanishing at `s = 1` -/

/-- **Landau's nonvanishing theorem at `s = 1`, sharp boundary form.** Let `χ` be a completely
multiplicative ideal weight with `(χ ^ 2).IsTrivialOnGood`. Suppose `Z` continues `ζ_K`
holomorphically to `{s | 1 / 2 < s.re} \ {1}` and `L` continues `L(χ, ·)` holomorphically to
`{s | 1 / 2 < s.re}`. If `(Z σ * L σ).re` does not tend to `+∞` as real `σ → (1 / 2)⁺`, then
`L 1 ≠ 0`. -/
theorem apply_one_ne_zero_of_eqOn_LSeries {χ : MultiplicativeIdealWeight K}
    (hχ : (χ ^ 2).IsTrivialOnGood) {Z L : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z ({s | (1 / 2 : ℝ) < s.re} \ {1}))
    (hZζ : EqOn Z (dedekindZeta K) {s | 1 < s.re})
    (hL : DifferentiableOn ℂ L {s | (1 / 2 : ℝ) < s.re})
    (hLL : EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {s | 1 < s.re})
    (hnot : ¬ Tendsto (fun σ : ℝ ↦ (Z σ * L σ).re) (𝓝[>] (1 / 2 : ℝ)) atTop) :
    L 1 ≠ 0 := by
  classical
  intro hL1
  have hopen : IsOpen {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hU : {s : ℂ | (1 / 2 : ℝ) < s.re} ∈ 𝓝 (1 : ℂ) := hopen.mem_nhds (by norm_num)
  have hZlim : Tendsto (fun s : ℂ ↦ (s - 1) * Z s) (𝓝[≠] 1) (𝓝 (dedekindZeta_residue K : ℂ)) :=
    tendsto_sub_one_mul_of_eventuallyEq_dedekindZeta
      (Filter.Eventually.mono (inter_mem_nhdsWithin _ hU) fun s hs ↦
        hZ.differentiableAt ((hopen.sdiff isClosed_singleton).mem_nhds ⟨hs.2, hs.1⟩))
      hZζ.eventuallyEq_nhdsWithin
  have hblow := tendsto_re_atTop_of_differentiableOn_eqOn_dedekindZeta_mul hχ
    (TauCeti.differentiableOn_update_mul_of_apply_eq_zero hU hZ hZlim hL hL1) fun s hs ↦ by
      simp only [Function.update_of_ne (fun (h : s = 1) ↦ by simp [h] at hs), hZζ hs, hLL hs]
  refine hnot (hblow.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with σ hσ
  simp [Function.update_of_ne (fun h ↦ hσ.2.ne (by exact_mod_cast h) : (σ : ℂ) ≠ 1)]

/-- **Landau's nonvanishing theorem at `s = 1`, continuous-at-`1 / 2` form.** When
`(χ ^ 2).IsTrivialOnGood`, if `Z` and `L` continue `ζ_K` and `L(χ, ·)` holomorphically to
`{s | 1 / 2 < s.re}` (with `1` punctured from `Z`) and both are continuous at `1 / 2`, then
`L 1 ≠ 0`. -/
theorem apply_one_ne_zero_of_continuousAt_half {χ : MultiplicativeIdealWeight K}
    (hχ : (χ ^ 2).IsTrivialOnGood) {Z L : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z ({s | (1 / 2 : ℝ) < s.re} \ {1}))
    (hZζ : EqOn Z (dedekindZeta K) {s | 1 < s.re})
    (hL : DifferentiableOn ℂ L {s | (1 / 2 : ℝ) < s.re})
    (hLL : EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {s | 1 < s.re})
    (hZhalf : ContinuousAt Z (1 / 2 : ℂ)) (hLhalf : ContinuousAt L (1 / 2 : ℂ)) :
    L 1 ≠ 0 :=
  apply_one_ne_zero_of_eqOn_LSeries hχ hZ hZζ hL hLL <|
    not_tendsto_atTop_of_tendsto_nhds <| by
      simpa using
        ((by simpa using hZhalf : ContinuousAt Z ((1 / 2 : ℝ) : ℂ)).tendsto_re_mul_add_nhdsGT
          (v := 0) (by simpa using hLhalf))

/-- **Landau's nonvanishing theorem at `s = 1`, open half-plane past `1 / 2`.** When
`(χ ^ 2).IsTrivialOnGood`, if `σ₁ < 1 / 2` and `Z`, `L` continue `ζ_K` and `L(χ, ·)`
holomorphically to `{s | σ₁ < s.re}` (with `1` punctured from `Z`), then `L 1 ≠ 0`. -/
theorem apply_one_ne_zero_of_differentiableOn_re_gt {χ : MultiplicativeIdealWeight K}
    (hχ : (χ ^ 2).IsTrivialOnGood) {σ₁ : ℝ} (hσ₁ : σ₁ < 1 / 2) {Z L : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z ({s | σ₁ < s.re} \ {1}))
    (hZζ : EqOn Z (dedekindZeta K) {s | 1 < s.re})
    (hL : DifferentiableOn ℂ L {s | σ₁ < s.re})
    (hLL : EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {s | 1 < s.re}) :
    L 1 ≠ 0 := by
  have hopen : IsOpen {s : ℂ | σ₁ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hhalf : (1 / 2 : ℂ) ∈ {s : ℂ | σ₁ < s.re} := by simpa using hσ₁
  have hsub : {s : ℂ | (1 / 2 : ℝ) < s.re} ⊆ {s : ℂ | σ₁ < s.re} := fun _ hs ↦ hσ₁.trans hs
  exact apply_one_ne_zero_of_continuousAt_half hχ
    (hZ.mono (sdiff_subset_sdiff_left hsub)) hZζ (hL.mono hsub) hLL
    ((hZ.differentiableAt ((hopen.sdiff isClosed_singleton).mem_nhds
      ⟨hhalf, by norm_num⟩)).continuousAt)
    (hL.differentiableAt (hopen.mem_nhds hhalf)).continuousAt

/-! ### Norm-twisted Landau nonvanishing at `s = 1 + (u / 2) * I` -/

/-- **Landau's nonvanishing theorem at `s = 1 + (u / 2) * I`, sharp boundary form.** If
`(χ ^ 2).IsNormTwistOnGood u`, `Z` continues `ζ_K` holomorphically to `{s | 1 / 2 < s.re} \ {1}`,
`L` continues `L(χ, ·)` holomorphically to `{s | 1 / 2 < s.re}`, and
`(Z σ * L (σ + (u / 2) * I)).re` does not tend to `+∞` as `σ → (1 / 2)⁺`, then
`L (1 + (u / 2) * I) ≠ 0`. -/
theorem apply_one_add_div_two_mul_I_ne_zero_of_isNormTwistOnGood_sq
    {χ : MultiplicativeIdealWeight K} {u : ℝ} (hχ : (χ ^ 2).IsNormTwistOnGood u) {Z L : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z ({s | (1 / 2 : ℝ) < s.re} \ {1}))
    (hZζ : EqOn Z (dedekindZeta K) {s | 1 < s.re})
    (hL : DifferentiableOn ℂ L {s | (1 / 2 : ℝ) < s.re})
    (hLL : EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {s | 1 < s.re})
    (hnot : ¬ Tendsto (fun σ : ℝ ↦ (Z σ * L ((σ : ℂ) + (u : ℂ) / 2 * I)).re)
      (𝓝[>] (1 / 2 : ℝ)) atTop) :
    L (1 + (u : ℂ) / 2 * I) ≠ 0 := by
  set v : ℂ := ((u / 2 : ℝ) : ℂ) * I
  have hv_eq : v = (u : ℂ) / 2 * I := by simp [v]
  have hv_re : v.re = 0 := by simp [v]
  set L' : ℂ → ℂ := fun s ↦ L (s + v)
  have hL' : DifferentiableOn ℂ L' {s | (1 / 2 : ℝ) < s.re} :=
    hL.comp (differentiableOn_id.add_const v) fun s hs ↦ by
      simp only [mem_ofPred_eq, add_re, hv_re, add_zero]; exact hs
  have hL'L : EqOn L' (LSeries (normCoeff K (normTwist v χ).toIdealArithmeticFunction))
      {s | 1 < s.re} := fun s hs ↦ by
    rw [funext (normCoeff_normTwist v χ), TauCeti.LSeries.LSeries_mul_natCast_cpow_neg]
    exact hLL (by simpa [hv_re] using hs)
  simpa [L', hv_eq] using apply_one_ne_zero_of_eqOn_LSeries
    (isTrivialOnGood_sq_normTwist_of_isNormTwistOnGood_sq hχ) hZ hZζ hL' hL'L
    (by simpa [L', hv_eq] using hnot)

/-- **Landau's nonvanishing theorem at `s = 1 + (u / 2) * I`, continuous-at-`1 / 2` form.** -/
theorem apply_one_add_div_two_mul_I_ne_zero_of_isNormTwistOnGood_sq_of_continuousAt
    {χ : MultiplicativeIdealWeight K} {u : ℝ} (hχ : (χ ^ 2).IsNormTwistOnGood u) {Z L : ℂ → ℂ}
    (hZ : DifferentiableOn ℂ Z ({s | (1 / 2 : ℝ) < s.re} \ {1}))
    (hZζ : EqOn Z (dedekindZeta K) {s | 1 < s.re})
    (hL : DifferentiableOn ℂ L {s | (1 / 2 : ℝ) < s.re})
    (hLL : EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {s | 1 < s.re})
    (hZhalf : ContinuousAt Z (1 / 2 : ℂ))
    (hLhalf : ContinuousAt L (1 / 2 + (u : ℂ) / 2 * I)) :
    L (1 + (u : ℂ) / 2 * I) ≠ 0 :=
  apply_one_add_div_two_mul_I_ne_zero_of_isNormTwistOnGood_sq hχ hZ hZζ hL hLL <|
    not_tendsto_atTop_of_tendsto_nhds <|
      ((by simpa using hZhalf : ContinuousAt Z ((1 / 2 : ℝ) : ℂ)).tendsto_re_mul_add_nhdsGT
        (by simpa using hLhalf))

/-! ### Full closed half-plane `Re s ≥ 1` nonvanishing -/

private theorem ne_zero_of_eqOn_LSeries_of_one_lt_re_of_isNormTwistOnGood_sq
    {χ : MultiplicativeIdealWeight K} {u : ℝ} (hχ : (χ ^ 2).IsNormTwistOnGood u) {L : ℂ → ℂ}
    (hLL : EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {z | 1 < z.re})
    {s : ℂ} (hs : 1 < s.re) : L s ≠ 0 := by
  rw [hLL hs]
  exact χ.LSeries_ne_zero_of_summable_idealTerm <| by
    simpa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using
      summable_idealTerm_of_unitary_of_one_lt_re (unitaryOfIsNormTwistOnGoodSq hχ) hs

private theorem ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq_aux
    {χ : MultiplicativeIdealWeight K} {u : ℝ} (hχ : (χ ^ 2).IsNormTwistOnGood u) {L : ℂ → ℂ}
    (hLL : EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {z | 1 < z.re})
    {s : ℂ} (hs : 1 ≤ s.re)
    (hLs : s.re = 1 → s ≠ 1 + (u : ℂ) / 2 * I → DifferentiableAt ℂ L s)
    (hexcept : s = 1 + (u : ℂ) / 2 * I → L (1 + (u : ℂ) / 2 * I) ≠ 0) :
    L s ≠ 0 := by
  rcases hs.lt_or_eq with hsgt | hseq
  · exact ne_zero_of_eqOn_LSeries_of_one_lt_re_of_isNormTwistOnGood_sq hχ hLL hsgt
  · by_cases hsu : s = 1 + (u : ℂ) / 2 * I
    · exact hsu ▸ hexcept hsu
    · exact χ.ne_zero_of_eqOn_LSeries_of_isNormTwistOnGood_sq hχ hseq.symm hsu
        (hLs hseq.symm hsu) hLL

/-- **Full closed half-plane `Re s ≥ 1` nonvanishing for norm-twisted-square ideal weights.**
Combining the Euler product on `Re s > 1`, the `3-4-1` inequality on
`Re s = 1 \ {1 + (u / 2) * I}`, and Landau's theorem at `s = 1 + (u / 2) * I` with branch-minimal
hypotheses: series agreement on `Re z > 1` suffices on `Re s > 1`, differentiability of `L` at `s`
suffices on `Re s = 1 \ {1 + (u / 2) * I}`, and half-plane continuations of `ζ_K` and `L` together
with the boundary condition are required only at `s = 1 + (u / 2) * I`. See
`ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq_of_continuousAt` for the special
case where `Z` and `L` are continuous at `1 / 2` and `1 / 2 + (u / 2) * I`. -/
theorem ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq
    {χ : MultiplicativeIdealWeight K} {u : ℝ} (hχ : (χ ^ 2).IsNormTwistOnGood u) {L : ℂ → ℂ}
    (hLL : EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {z | 1 < z.re})
    {s : ℂ} (hs : 1 ≤ s.re)
    (hLs : s.re = 1 → s ≠ 1 + (u : ℂ) / 2 * I → DifferentiableAt ℂ L s)
    (hlandau : s = 1 + (u : ℂ) / 2 * I → ∃ Z : ℂ → ℂ,
      DifferentiableOn ℂ Z ({z | (1 / 2 : ℝ) < z.re} \ {1}) ∧
      EqOn Z (dedekindZeta K) {z | 1 < z.re} ∧
      DifferentiableOn ℂ L {z | (1 / 2 : ℝ) < z.re} ∧
      ¬ Tendsto (fun σ : ℝ ↦ (Z σ * L ((σ : ℂ) + (u : ℂ) / 2 * I)).re)
        (𝓝[>] (1 / 2 : ℝ)) atTop) :
    L s ≠ 0 :=
  ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq_aux hχ hLL hs hLs fun hsu ↦
    let ⟨_, hZ, hZζ, hL, hnot⟩ := hlandau hsu
    apply_one_add_div_two_mul_I_ne_zero_of_isNormTwistOnGood_sq hχ hZ hZζ hL hLL hnot

/-- **Full closed half-plane `Re s ≥ 1` nonvanishing for quadratic ideal weights** (`u = 0`), with
branch-minimal hypotheses matching `ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq`.
See `ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq_of_continuousAt` at `u = 0` for
the continuity sufficient condition. -/
theorem ne_zero_of_eqOn_LSeries_of_one_le_re_of_isTrivialOnGood_sq
    {χ : MultiplicativeIdealWeight K} (hχ : (χ ^ 2).IsTrivialOnGood) {L : ℂ → ℂ}
    (hLL : EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {z | 1 < z.re})
    {s : ℂ} (hs : 1 ≤ s.re)
    (hLs : s.re = 1 → s ≠ 1 → DifferentiableAt ℂ L s)
    (hlandau : s = 1 → ∃ Z : ℂ → ℂ,
      DifferentiableOn ℂ Z ({z | (1 / 2 : ℝ) < z.re} \ {1}) ∧
      EqOn Z (dedekindZeta K) {z | 1 < z.re} ∧
      DifferentiableOn ℂ L {z | (1 / 2 : ℝ) < z.re} ∧
      ¬ Tendsto (fun σ : ℝ ↦ (Z σ * L σ).re) (𝓝[>] (1 / 2 : ℝ)) atTop) :
    L s ≠ 0 :=
  ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq
    ((isNormTwistOnGood_zero_iff _).mpr hχ) hLL hs (by simpa using hLs) (by simpa using hlandau)

/-- **Full closed half-plane `Re s ≥ 1` nonvanishing**, continuous-at-`1 / 2` form. -/
theorem ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq_of_continuousAt
    {χ : MultiplicativeIdealWeight K} {u : ℝ} (hχ : (χ ^ 2).IsNormTwistOnGood u) {L : ℂ → ℂ}
    (hLL : EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {z | 1 < z.re})
    {s : ℂ} (hs : 1 ≤ s.re)
    (hLs : s.re = 1 → s ≠ 1 + (u : ℂ) / 2 * I → DifferentiableAt ℂ L s)
    (hlandau : s = 1 + (u : ℂ) / 2 * I → ∃ Z : ℂ → ℂ,
      DifferentiableOn ℂ Z ({z | (1 / 2 : ℝ) < z.re} \ {1}) ∧
      EqOn Z (dedekindZeta K) {z | 1 < z.re} ∧
      ContinuousAt Z (1 / 2 : ℂ) ∧
      DifferentiableOn ℂ L {z | (1 / 2 : ℝ) < z.re} ∧
      ContinuousAt L (1 / 2 + (u : ℂ) / 2 * I)) :
    L s ≠ 0 :=
  ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq_aux hχ hLL hs hLs fun hsu ↦
    let ⟨_, hZ, hZζ, hZhalf, hL, hLhalf⟩ := hlandau hsu
    apply_one_add_div_two_mul_I_ne_zero_of_isNormTwistOnGood_sq_of_continuousAt
      hχ hZ hZζ hL hLL hZhalf hLhalf

/-- **Meromorphic order zero throughout `Re s ≥ 1`.** Under the branch-minimal hypotheses of
`ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq`, requiring `MeromorphicAt L s` on
`Re s = 1` and holomorphy of `toMeromorphicNFAt L s` on `{z | 1 / 2 < z.re}` together with the
sharp boundary condition at `s = 1 + (u / 2) * I`, `meromorphicOrderAt L s = 0` for every `s` with
`1 ≤ s.re`. -/
theorem meromorphicOrderAt_eq_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq
    {χ : MultiplicativeIdealWeight K} {u : ℝ} (hχ : (χ ^ 2).IsNormTwistOnGood u) {L : ℂ → ℂ}
    (hLL : EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {z | 1 < z.re})
    {s : ℂ} (hs : 1 ≤ s.re)
    (hLM : s.re = 1 → MeromorphicAt L s)
    (hlandau : s = 1 + (u : ℂ) / 2 * I → ∃ Z : ℂ → ℂ,
      DifferentiableOn ℂ Z ({z | (1 / 2 : ℝ) < z.re} \ {1}) ∧
      EqOn Z (dedekindZeta K) {z | 1 < z.re} ∧
      DifferentiableOn ℂ (toMeromorphicNFAt L s) {z | (1 / 2 : ℝ) < z.re} ∧
      ¬ Tendsto (fun σ : ℝ ↦ (Z σ * L ((σ : ℂ) + (u : ℂ) / 2 * I)).re)
        (𝓝[>] (1 / 2 : ℝ)) atTop) :
    meromorphicOrderAt L s = 0 := by
  rcases hs.lt_or_eq with hsgt | hseq
  · exact ((unitaryOfIsNormTwistOnGoodSq hχ).analyticAt_of_eqOn_LSeries
        (by simpa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using hLL)
        hsgt).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr <|
      ne_zero_of_eqOn_LSeries_of_one_lt_re_of_isNormTwistOnGood_sq hχ hLL hsgt
  · have hM : MeromorphicAt L s := hLM hseq.symm
    have hL'eq : EqOn (toMeromorphicNFAt L s)
        (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {z | 1 < z.re} :=
      fun z (hz : 1 < z.re) ↦ (hM.eqOn_compl_singleton_toMeromorphicNFAt
        (ne_of_apply_ne Complex.re (by rw [← hseq]; exact hz.ne'))).symm.trans (hLL hz)
    by_cases hsu : s = 1 + (u : ℂ) / 2 * I
    · obtain ⟨Z, hZ, hZζ, hL', hnot⟩ := hlandau hsu
      have hnot' : ¬ Tendsto
          (fun σ : ℝ ↦ (Z σ * toMeromorphicNFAt L s ((σ : ℂ) + (u : ℂ) / 2 * I)).re)
          (𝓝[>] (1 / 2 : ℝ)) atTop := by
        refine fun ht ↦ hnot (ht.congr' ?_)
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 / 2 : ℝ) < 1)] with σ hσ
        have hne : (σ : ℂ) + (u : ℂ) / 2 * I ≠ s :=
          ne_of_apply_ne Complex.re (by simpa [← hseq] using hσ.2.ne)
        rw [hM.eqOn_compl_singleton_toMeromorphicNFAt hne]
      rw [hsu] at hL' hL'eq hnot'
      exact hM.meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero.mpr <| hsu ▸
        apply_one_add_div_two_mul_I_ne_zero_of_isNormTwistOnGood_sq
          hχ hZ hZζ hL' hL'eq hnot'
    · have hnonneg : 0 ≤ meromorphicOrderAt L s := by
        by_contra! hlt
        set ψ : MultiplicativeIdealWeight K := χ * MultiplicativeIdealWeight.liouville K
        have hψsq : ψ ^ 2 = χ ^ 2 := by
          dsimp [ψ]
          rw [mul_pow, MultiplicativeIdealWeight.liouville_sq, mul_one]
        have hψ₂ : (ψ ^ 2).IsNormTwistOnGood u := hψsq ▸ hχ
        set F₂ : ℂ → ℂ := fun z ↦ LSeries (normCoeff K (χ ^ 2).toIdealArithmeticFunction) (2 * z)
        let uχ : UnitaryIdealWeight K := unitaryOfIsNormTwistOnGoodSq hχ
        have huχ2 : (uχ ^ 2).toIdealArithmeticFunction = (χ ^ 2).toIdealArithmeticFunction := by
          simp [uχ, UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, UnitaryIdealWeight.val_pow,
            val_unitaryOfIsNormTwistOnGoodSq]
        have h2s : 1 < (2 * s).re := by simp [← hseq]
        have hF₂a : AnalyticAt ℂ F₂ s := by
          have ha := (uχ ^ 2).analyticAt_of_eqOn_LSeries (fun _ _ ↦ by rw [huχ2]) h2s
          exact ha.comp (analyticAt_const.mul analyticAt_id)
        have hF₂ne : F₂ s ≠ 0 := by
          dsimp [F₂]
          refine (χ ^ 2).LSeries_ne_zero_of_summable_idealTerm ?_
          have hsum := summable_idealTerm_of_unitary_of_one_lt_re (uχ ^ 2) h2s
          rwa [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val, UnitaryIdealWeight.val_pow,
            val_unitaryOfIsNormTwistOnGoodSq] at hsum
        have hF₂M : MeromorphicAt F₂ s := hF₂a.meromorphicAt
        have hF₂ord : meromorphicOrderAt F₂ s = 0 :=
          hF₂a.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hF₂ne
        set M : ℂ → ℂ := fun z ↦ F₂ z / L z
        have hMdiv : MeromorphicAt M s :=
          (hF₂M.mul hM.inv).congr (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
        have hMord : meromorphicOrderAt M s = meromorphicOrderAt F₂ s - meromorphicOrderAt L s :=
          meromorphicOrderAt_div hF₂M hM
        lift meromorphicOrderAt L s to ℤ using hlt.ne_top with n hn
        have hn_neg : n < 0 := WithTop.coe_lt_coe.mp (hn.symm ▸ hlt)
        have hMord_eq : meromorphicOrderAt M s = ((-n : ℤ) : WithTop ℤ) := by
          simp [hMord, hF₂ord]
        have hMord_pos : 0 < meromorphicOrderAt M s := by
          rw [hMord_eq]
          exact WithTop.coe_lt_coe.mpr (neg_pos.mpr hn_neg)
        set G : ℂ → ℂ := toMeromorphicNFAt M s
        have hGa : AnalyticAt ℂ G s :=
          hMdiv.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hMord_pos.le
        have hGs0 : G s = 0 := toMeromorphicNFAt_of_meromorphicOrderAt_ne_zero hMord_pos.ne'
        have hGeq : EqOn G (LSeries (normCoeff K ψ.toIdealArithmeticFunction)) {z | 1 < z.re} := by
          intro z hz
          have hzne : z ≠ s := ne_of_apply_ne Complex.re (by rw [← hseq]; exact hz.ne')
          have hLne : LSeries (normCoeff K χ.toIdealArithmeticFunction) z ≠ 0 := by
            rw [← hLL hz]
            exact ne_zero_of_eqOn_LSeries_of_one_lt_re_of_isNormTwistOnGood_sq hχ hLL hz
          have hmul := LSeries_normCoeff_convolution_mul_liouville χ
            (MultiplicativeIdealWeight.LSeriesSummable_normCoeff_of_isNormTwistOnGood_sq hψ₂ hz)
            (MultiplicativeIdealWeight.LSeriesSummable_normCoeff_of_isNormTwistOnGood_sq hχ hz)
          dsimp [G]
          rw [← hMdiv.eqOn_compl_singleton_toMeromorphicNFAt hzne]
          dsimp [M, F₂]
          rw [hLL hz, ← hmul, mul_div_cancel_right₀ _ hLne]
        exact absurd (ψ.ne_zero_of_eqOn_LSeries_of_isNormTwistOnGood_sq hψ₂ hseq.symm hsu
          hGa.differentiableAt hGeq) (not_not.mpr hGs0)
      have hL'a : AnalyticAt ℂ (toMeromorphicNFAt L s) s :=
        hM.meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp hnonneg
      exact hM.meromorphicOrderAt_eq_zero_iff_toMeromorphicNFAt_ne_zero.mpr <|
        χ.ne_zero_of_eqOn_LSeries_of_isNormTwistOnGood_sq hχ hseq.symm hsu
          hL'a.differentiableAt hL'eq

/-! ### Degree-`1` specialization discharging the Dedekind zeta continuation -/

/-- **Nonvanishing on `Re s ≥ 1` when `[K : ℚ] = 1` at the exceptional point.** When
`s = 1 + (u / 2) * I` and `[K : ℚ] = 1`, `TauCeti.exists_differentiableOn_eq_dedekindZeta` already
continues `ζ_K` holomorphically to `{s | 0 < s.re} \ {1}`, discharging the `Z` hypothesis of
`ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq_of_continuousAt`; the pointwise
differentiability on `Re s = 1 \ {1 + (u / 2) * I}` and half-plane continuation/continuity
hypotheses on `L` at `s = 1 + (u / 2) * I` remain explicit. -/
theorem ne_zero_of_eqOn_LSeries_of_one_le_re_of_finrank_eq_one
    {χ : MultiplicativeIdealWeight K} {u : ℝ} (hχ : (χ ^ 2).IsNormTwistOnGood u) {L : ℂ → ℂ}
    (hLL : EqOn L (LSeries (normCoeff K χ.toIdealArithmeticFunction)) {z | 1 < z.re})
    {s : ℂ} (hs : 1 ≤ s.re)
    (hLs : s.re = 1 → s ≠ 1 + (u : ℂ) / 2 * I → DifferentiableAt ℂ L s)
    (hlandau : s = 1 + (u : ℂ) / 2 * I →
      DifferentiableOn ℂ L {z | (1 / 2 : ℝ) < z.re} ∧
      ContinuousAt L (1 / 2 + (u : ℂ) / 2 * I))
    (hK : s = 1 + (u : ℂ) / 2 * I → Module.finrank ℚ K = 1) :
    L s ≠ 0 := by
  refine ne_zero_of_eqOn_LSeries_of_one_le_re_of_isNormTwistOnGood_sq_of_continuousAt
    hχ hLL hs hLs fun hsu ↦ ?_
  obtain ⟨hL, hLhalf⟩ := hlandau hsu
  obtain ⟨Z, hZ0, hZζ⟩ := exists_differentiableOn_eq_dedekindZeta K
  have hZ0' : DifferentiableOn ℂ Z ({z | (0 : ℝ) < z.re} \ {1}) := by simpa [hK hsu] using hZ0
  have hopen : IsOpen ({z : ℂ | (0 : ℝ) < z.re} \ {1}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  exact ⟨Z, hZ0'.mono fun _ hz ↦ ⟨lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hz.1, hz.2⟩,
    hZζ, (hZ0'.differentiableAt (hopen.mem_nhds ⟨by norm_num, by norm_num⟩)).continuousAt,
    hL, hLhalf⟩

end TauCeti.MultiplicativeIdealWeight
