/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MellinTransform.MomentStrip
public import TauCeti.Analysis.Asymptotics.RegularVariation.PowerEnvelope

/-!
# The Abelian theorem for Mellin convolution

Let `k` be a real kernel in a Mellin strip about `p`, possibly of either sign, and let `f` be a
measurable function, regularly varying with index `p` at `∞` and bounded by a multiple of `x ^ p`
on every interval `(0, b]`. Then the real Mellin convolution
`(k ⋆ f)(x) = ∫_{(0,∞)} k(u) f(x/u) du/u` converges absolutely at every `x > 0`, the ratio
`(k ⋆ f)(x) / f(x)` tends to the Mellin moment `m(p) = ∫_{(0,∞)} u^{-p} k(u) du/u`, and `k ⋆ f`
again satisfies the power bound near `0`. When `m(p) > 0` the convolution is regularly varying
with index `p`, so the theorem can be iterated. This is the Abelian direction of the
Drasin–Shea theorem, whose Tauberian converse recovers regular variation of `f` from the limit
of the ratio.

Absolute convergence and the power bound of `k ⋆ f` near `0` only use a polynomial estimate
`|f y| ≤ C (y ^ p + y ^ (p + ε))` on `(0, ∞)` for every `ε > 0`, which regular variation
together with the left power bound supplies
(`TauCeti.IsRegularlyVarying.exists_abs_le_rpow_add_rpow`).
The ratio limit follows by dominated convergence from the power envelope
`|f (x u)| ≤ C f(x) u ^ p max (u ^ ε) (u ^ (-ε))` of
`TauCeti.IsRegularlyVarying.exists_abs_comp_mul_le`, with `ε` at most the radius of the strip.

## Main definitions

* `TauCeti.HasMellinConvRatio k f c`: the Mellin convolution of `k` and `f` converges absolutely
  at every `x > 0`, and `(k ⋆ f)(x) / f(x) → c`.

## Main statements

* `TauCeti.HasMellinStrip.integrableOn_mul_comp_div`,
  `TauCeti.HasMellinStrip.hasLeftPowerBound_realMellinConv`: absolute convergence, and the power
  bound of `k ⋆ f` near `0`, under the polynomial estimate.
* `TauCeti.HasMellinStrip.hasMellinConvRatio`: the Abelian theorem, `(k ⋆ f) / f → m(p)`.
* `TauCeti.HasMellinStrip.isRegularlyVarying_realMellinConv`: `k ⋆ f` is regularly varying with
  index `p` if `m(p) > 0`.

## References

* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Cambridge University
  Press, 1987, Theorem 4.1.6 (Abelian theorem for Mellin convolution) and Theorem 5.2.1
  (Drasin–Shea).
-/

public section

open MeasureTheory Set Filter Real
open scoped Topology

namespace TauCeti

variable {k f : ℝ → ℝ} {p c : ℝ}

/-! ### Absolute convergence and the power bound of the convolution -/

/-- The integrand of the Mellin convolution is dominated by two strip moments: a bound
`|f y| ≤ C (y ^ p + y ^ (p + h))` gives
`|k(u) f(x/u) / u| ≤ C x ^ p (|u^{-p-1} k(u)| + x ^ h |u^{-(p+h)-1} k(u)|)`. -/
private theorem exists_norm_integrand_le (hs : HasMellinStrip k p)
    (hb : ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ y > (0 : ℝ), |f y| ≤ C * (y ^ p + y ^ (p + ε))) :
    ∃ h > (0 : ℝ), IntegrableOn (fun u ↦ u ^ (-p - 1) * k u) (Ioi 0) ∧
      IntegrableOn (fun u ↦ u ^ (-(p + h) - 1) * k u) (Ioi 0) ∧
      ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), ∀ u > (0 : ℝ), ‖k u * f (x / u) / u‖ ≤
        C * x ^ p * (‖u ^ (-p - 1) * k u‖ + x ^ h * ‖u ^ (-(p + h) - 1) * k u‖) := by
  obtain ⟨h, hh, hint⟩ := hs.exists_integrableOn_rpow_mul
  obtain ⟨C, hC, hCb⟩ := hb h hh
  refine ⟨h, hh, hint p ⟨by linarith, by linarith⟩, hint (p + h) ⟨by linarith, le_rfl⟩, C, hC,
    fun x hx u hu ↦ ?_⟩
  have hfb := hCb (x / u) (div_pos hx hu)
  have hdiv (q : ℝ) : (x / u) ^ q / u = x ^ q * u ^ (-q - 1) := by
    rw [div_rpow hx.le hu.le, rpow_sub_one hu.ne', rpow_neg hu.le]
    field_simp
  simp only [norm_mul, norm_div, Real.norm_eq_abs, abs_of_pos hu,
    abs_of_pos (rpow_pos_of_pos hu _)]
  calc |k u| * |f (x / u)| / u ≤ |k u| * (C * ((x / u) ^ p + (x / u) ^ (p + h))) / u := by
        gcongr
    _ = C * (|k u| * ((x / u) ^ p / u + (x / u) ^ (p + h) / u)) := by ring
    _ = C * x ^ p * (u ^ (-p - 1) * |k u| + x ^ h * (u ^ (-(p + h) - 1) * |k u|)) := by
        rw [hdiv, hdiv, rpow_add hx]
        ring

/-- If `k` is in a Mellin strip about `p` and `f` is measurable with
`|f y| ≤ C_ε (y ^ p + y ^ (p + ε))` on `(0, ∞)` for every `ε > 0`, then the Mellin convolution
integral `∫_{(0,∞)} k(u) f(x/u) du/u` converges absolutely at every `x > 0`. -/
theorem HasMellinStrip.integrableOn_mul_comp_div (hs : HasMellinStrip k p) (hf : Measurable f)
    (hb : ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ y > (0 : ℝ), |f y| ≤ C * (y ^ p + y ^ (p + ε)))
    {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u ↦ k u * f (x / u) / u) (Ioi 0) := by
  obtain ⟨h, -, hA, hB, C, -, hbound⟩ := exists_norm_integrand_le hs hb
  have hk := hs.measurable
  refine Integrable.mono' (((hA.norm.add (hB.norm.const_mul (x ^ h))).const_mul (C * x ^ p)))
    (by fun_prop : Measurable fun u ↦ k u * f (x / u) / u).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun u hu ↦ hbound x hx u hu

/-- **Power bound of the convolution near zero.** If `k` is in a Mellin strip about `p` and `f`
is measurable with `|f y| ≤ C_ε (y ^ p + y ^ (p + ε))` on `(0, ∞)` for every `ε > 0`, then the
real Mellin convolution `k ⋆ f` has a left power bound of order `p`. The kernel may change
sign. -/
theorem HasMellinStrip.hasLeftPowerBound_realMellinConv (hs : HasMellinStrip k p)
    (hf : Measurable f)
    (hb : ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ y > (0 : ℝ), |f y| ≤ C * (y ^ p + y ^ (p + ε))) :
    HasLeftPowerBound (realMellinConv k f) p := by
  obtain ⟨h, hh, hA, hB, C, hC, hbound⟩ := exists_norm_integrand_le hs hb
  refine hasLeftPowerBound_iff.2 ⟨measurable_realMellinConv hs.measurable hf, fun b hb ↦ ?_⟩
  set A := ∫ u in Ioi 0, ‖u ^ (-p - 1) * k u‖
  set B := ∫ u in Ioi 0, ‖u ^ (-(p + h) - 1) * k u‖
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ norm_nonneg _
  have hK : 0 ≤ C * (A + b ^ h * B) :=
    mul_nonneg hC.le (add_nonneg hA0 (mul_nonneg (rpow_nonneg hb.le h) hB0))
  refine ⟨C * (A + b ^ h * B) + 1, by linarith, fun x hx ↦ ?_⟩
  have hx0 := hx.1
  have hxp : 0 ≤ x ^ p := rpow_nonneg hx0.le p
  rw [realMellinConv_eq_integral, ← Real.norm_eq_abs]
  calc ‖∫ u in Ioi 0, k u * f (x / u) / u‖
      ≤ ∫ u in Ioi 0, C * x ^ p * (‖u ^ (-p - 1) * k u‖ + x ^ h * ‖u ^ (-(p + h) - 1) * k u‖) := by
        refine norm_integral_le_of_norm_le
          ((hA.norm.add (hB.norm.const_mul (x ^ h))).const_mul (C * x ^ p)) ?_
        rw [ae_restrict_iff' measurableSet_Ioi]
        exact Eventually.of_forall fun u hu ↦ hbound x hx0 u hu
    _ = C * x ^ p * (A + x ^ h * B) := by
        rw [integral_const_mul, integral_add hA.norm (hB.norm.const_mul _), integral_const_mul]
    _ ≤ C * (A + b ^ h * B) * x ^ p := by
        have : x ^ h ≤ b ^ h := rpow_le_rpow hx0.le hx.2 hh.le
        nlinarith [mul_le_mul_of_nonneg_right this hB0, mul_nonneg hC.le hxp]
    _ ≤ (C * (A + b ^ h * B) + 1) * x ^ p := by nlinarith

/-! ### The ratio limit -/

/-- The kernel `k` and the function `f` have **Mellin convolution ratio** `c` if the Mellin
convolution integral `∫_{(0,∞)} k(u) f(x/u) du/u` converges absolutely at every `x > 0` and
`(k ⋆ f)(x) / f(x) → c` as `x → ∞`. Absolute convergence rules out the default value `0` of a
divergent integral. -/
def HasMellinConvRatio (k f : ℝ → ℝ) (c : ℝ) : Prop :=
  (∀ x > (0 : ℝ), IntegrableOn (fun u ↦ k u * f (x / u) / u) (Ioi 0)) ∧
    Tendsto (fun x ↦ realMellinConv k f x / f x) atTop (𝓝 c)

/-- `k` and `f` have Mellin convolution ratio `c` exactly when the convolution integral
converges absolutely at every `x > 0` and `(k ⋆ f)(x) / f(x) → c`. -/
theorem hasMellinConvRatio_iff :
    HasMellinConvRatio k f c ↔
      (∀ x > (0 : ℝ), IntegrableOn (fun u ↦ k u * f (x / u) / u) (Ioi 0)) ∧
        Tendsto (fun x ↦ realMellinConv k f x / f x) atTop (𝓝 c) :=
  (Iff.rfl) -- Definitional unfolding.

/-- If `k` and `f` have Mellin convolution ratio `c`, the convolution integral converges
absolutely at every `x > 0`. -/
theorem HasMellinConvRatio.integrableOn (h : HasMellinConvRatio k f c) {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u ↦ k u * f (x / u) / u) (Ioi 0) :=
  (hasMellinConvRatio_iff.1 h).1 x hx

/-- If `k` and `f` have Mellin convolution ratio `c`, then `(k ⋆ f)(x) / f(x) → c`. -/
theorem HasMellinConvRatio.tendsto (h : HasMellinConvRatio k f c) :
    Tendsto (fun x ↦ realMellinConv k f x / f x) atTop (𝓝 c) :=
  (hasMellinConvRatio_iff.1 h).2

/-- The ratio integrand `k(u) f(x/u) / (u f(x))` is dominated, for large `x`, by the strip
moments at `p ± h`, where the envelope of `f` at `u⁻¹` has slack `h`. -/
private theorem norm_ratio_integrand_le {C h x u : ℝ} (hu : 0 < u) (hfx : 0 < f x)
    (henv : |f (x * u⁻¹)| ≤ C * f x * u⁻¹ ^ p * max (u⁻¹ ^ h) (u⁻¹ ^ (-h))) :
    ‖k u * f (x / u) / u / f x‖ ≤
      C * (‖u ^ (-(p - h) - 1) * k u‖ + ‖u ^ (-(p + h) - 1) * k u‖) := by
  rw [inv_rpow hu.le, inv_rpow hu.le, inv_rpow hu.le, ← rpow_neg hu.le, ← rpow_neg hu.le,
    ← rpow_neg hu.le, neg_neg, ← div_eq_mul_inv] at henv
  -- The envelope bounds `|f (x / u)| ≥ 0` by `C` times a positive factor, so `C ≥ 0`.
  have hC : 0 ≤ C := by
    have h0 := (abs_nonneg _).trans henv
    rw [mul_assoc, mul_assoc] at h0
    exact nonneg_of_mul_nonneg_left h0
      (mul_pos hfx (mul_pos (rpow_pos_of_pos hu _) (lt_max_of_lt_left (rpow_pos_of_pos hu _))))
  have hmax : max (u ^ (-h)) (u ^ h) ≤ u ^ h + u ^ (-h) := max_le
    (le_add_of_nonneg_left (rpow_nonneg hu.le h)) (le_add_of_nonneg_right (rpow_nonneg hu.le _))
  simp only [norm_mul, norm_div, Real.norm_eq_abs, abs_of_pos hu, abs_of_pos hfx,
    abs_of_pos (rpow_pos_of_pos hu _)]
  calc |k u| * |f (x / u)| / u / f x
      ≤ |k u| * (C * f x * u ^ (-p) * (u ^ h + u ^ (-h))) / u / f x := by
        gcongr
        exact henv.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
    _ = C * (u ^ (-p) * u ^ h / u * |k u| + u ^ (-p) * u ^ (-h) / u * |k u|) := by
        field_simp
    _ = C * (u ^ (-(p - h) - 1) * |k u| + u ^ (-(p + h) - 1) * |k u|) := by
        rw [← rpow_add hu, ← rpow_add hu, ← rpow_sub_one hu.ne', ← rpow_sub_one hu.ne']
        ring_nf

/-- **Abelian theorem for Mellin convolution.** If `k` is in a Mellin strip about `p` and `f` is
measurable, regularly varying with index `p` and has a left power bound of order `p`, then the
Mellin convolution integral converges absolutely at every `x > 0` and
`(k ⋆ f)(x) / f(x) → m(p) = ∫_{(0,∞)} u^{-p} k(u) du/u`. The kernel may change sign, and the
moment may vanish. -/
theorem HasMellinStrip.hasMellinConvRatio (hs : HasMellinStrip k p)
    (hr : IsRegularlyVarying p f) (hf : HasLeftPowerBound f p) :
    HasMellinConvRatio k f (mellinMoment k p) := by
  refine hasMellinConvRatio_iff.2 ⟨fun x hx ↦ hs.integrableOn_mul_comp_div hf.measurable
    (fun ε hε ↦ hr.exists_abs_le_rpow_add_rpow hf hε) hx, ?_⟩
  obtain ⟨h, hh, hint⟩ := hs.exists_integrableOn_rpow_mul
  obtain ⟨C, -, X, -, henv⟩ := hr.exists_abs_comp_mul_le hf hh
  have hk := hs.measurable
  have hfm := hf.measurable
  rw [mellinMoment_eq_integral]
  simp_rw [realMellinConv_eq_integral, ← integral_div]
  -- Dominated convergence, with the envelope at `u⁻¹` and the strip moments at `p ± h`.
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ C * (‖u ^ (-(p - h) - 1) * k u‖ + ‖u ^ (-(p + h) - 1) * k u‖))
    (Eventually.of_forall fun x ↦
      (by fun_prop : Measurable fun u ↦ k u * f (x / u) / u / f x).aestronglyMeasurable)
    ?_ (((hint (p - h) ⟨le_rfl, by linarith⟩).norm.add
      (hint (p + h) ⟨by linarith, le_rfl⟩).norm).const_mul C) ?_
  · filter_upwards [eventually_ge_atTop X, hr.eventually_pos] with x hxX hfx
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun u (hu : 0 < u) ↦
      norm_ratio_integrand_le hu hfx (henv x hxX u⁻¹ (inv_pos.2 hu))
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun u (hu : 0 < u) ↦ ?_
    have hlim := ((hr.tendsto_div u⁻¹ (inv_pos.2 hu)).const_mul (k u)).div_const u
    rw [inv_rpow hu.le, ← rpow_neg hu.le, mul_comm (k u), mul_div_right_comm,
      ← rpow_sub_one hu.ne'] at hlim
    refine hlim.congr fun x ↦ ?_
    rw [div_eq_mul_inv x u]
    ring

/-- **Regular variation of the convolution.** If `k` is in a Mellin strip about `p` with
positive moment `m(p)`, and `f` is measurable, regularly varying with index `p` and has a left
power bound of order `p`, then `k ⋆ f` is regularly varying with index `p`. Together with
`TauCeti.HasMellinStrip.hasLeftPowerBound_realMellinConv` this lets the Abelian theorem be
iterated. -/
theorem HasMellinStrip.isRegularlyVarying_realMellinConv (hs : HasMellinStrip k p)
    (hr : IsRegularlyVarying p f) (hf : HasLeftPowerBound f p) (hm : 0 < mellinMoment k p) :
    IsRegularlyVarying p (realMellinConv k f) :=
  hr.of_tendsto_div (hs.hasMellinConvRatio hr hf).tendsto hm

end TauCeti
