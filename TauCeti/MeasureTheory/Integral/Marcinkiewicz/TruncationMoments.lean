/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Analysis.SpecialFunctions.Beta.LIntegral
public import TauCeti.Analysis.SpecialFunctions.Pow.Integral
public import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.Basic.ENNReal.Real

/-!
# Moments of the two parts of a truncation

Marcinkiewicz interpolation splits a function `g ≥ 0` at a height `l > 0` into the part above
the height, `(g - l)₊`, and the part below it, `min(g, l)`. For a Banach-valued `f` the radial
retraction `R_l` (`TauCeti.radialRetraction`) performs the same split without changing
directions: `‖f - R_l f‖ = (‖f‖ - l)₊` and `‖R_l f‖ = min(‖f‖, l)`. This file computes the
moments of the two parts with the coefficients

`a(s, p) = Γ(s + 1) Γ(p - s) / Γ(p)` for `0 < s < p`, and `b(r, p) = r / (r - p)` for `p < r`.

* **Weak-type input.** If `μ {g > t} ≤ t ^ (-p) W` at every height `t`, then
  `∫ (g - l)₊ ^ s dμ ≤ a(s, p) l ^ (s - p) W` and `∫ min(g, l) ^ r dμ ≤ b(r, p) l ^ (r - p) W`.
  For Banach-valued `f`, Chebyshev's inequality for the weak `Lᵖ` gauge
  `TauCeti.eLorentzNorm f p ∞ μ`
  (`TauCeti.measure_ofReal_lt_enorm_le_rpow_neg_mul_eLorentzNorm_top`) supplies this hypothesis
  with `W = ‖f‖_{p, ∞} ^ p`.
* **Strong-type input.** Integrating the two moments in the height against `p t ^ (p - s - 1)`
  and `p t ^ (p - r - 1)` recovers `a(s, p) ∫ g ^ p dμ` and `b(r, p) ∫ g ^ p dμ` exactly, on an
  arbitrary measure space.

In the strong-type identities the pointwise height integrals are beta integrals
(`TauCeti.lintegral_ofReal_mul_tsub_rpow`, `TauCeti.lintegral_ofReal_mul_min_rpow`), and
`TauCeti.lintegral_lintegral_comp_eq_mul_lintegral_rpow` exchanges the two integrals by Tonelli's
theorem on the σ-finite part of `μ` carried by `{g > 0}`. In the weak-type bounds the layer cake
formula reduces the remainder to Euler's second beta integral
`∫₀^∞ (l + u) ^ (-p) u ^ (s - 1) du = Β(s, p - s) l ^ (s - p)`
(`TauCeti.lintegral_ofReal_add_rpow_neg_mul_rpow`), and the truncated part to the integral of
`t ^ (r - p - 1)` over `(0, l)`. The Banach-valued statements transfer the scalar ones through the
extended-norm forms `TauCeti.enorm_sub_radialRetraction` and `TauCeti.enorm_radialRetraction` of
the two parts of the radial retraction.

Together with a superlevel-set estimate for a sublinear operator, these moments give the
Marcinkiewicz interpolation inequality with an explicit constant, for strong and weak `Lᵖ`
input alike.

## Main statements

* `TauCeti.lintegral_tsub_rpow_le_of_measure_lt_le`,
  `TauCeti.lintegral_min_rpow_le_of_measure_lt_le`: the moments of the two parts for weak-type
  input.
* `TauCeti.lintegral_ofReal_mul_lintegral_tsub_rpow`,
  `TauCeti.lintegral_ofReal_mul_lintegral_min_rpow`: the layer cake identities for strong-type
  input.
* `TauCeti.ofReal_mul_setLIntegral_lintegral_tsub_rpow_comp_mul`,
  `TauCeti.ofReal_mul_setLIntegral_lintegral_min_rpow_comp_mul`: the same identities with the
  height rescaled to `c t` by `TauCeti.ofReal_mul_setLIntegral_comp_mul_rpow`, and
  `TauCeti.measurable_lintegral_tsub_rpow_comp_mul`,
  `TauCeti.measurable_lintegral_min_rpow_comp_mul`: the measurability of the moments in `t`.
* `TauCeti.lintegral_enorm_sub_radialRetraction_rpow_le`,
  `TauCeti.lintegral_enorm_radialRetraction_rpow_le`,
  `TauCeti.lintegral_ofReal_mul_lintegral_enorm_sub_radialRetraction_rpow`,
  `TauCeti.lintegral_ofReal_mul_lintegral_enorm_radialRetraction_rpow`: the same statements for
  the radial retraction of a Banach-valued function, with the weak `Lᵖ` gauge.
* `TauCeti.MemLorentz.memLp_sub_radialRetraction`, `TauCeti.MemLorentz.memLp_radialRetraction`:
  a weak `Lᵖ` function is the sum of a function in `Lˢ` and a function in `Lʳ`, for every
  `s < p < r`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., GTM 249, Springer, 2014, §1.3.
* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Vol. I,
  Springer, 2016, Chapter 2.
-/

public section

namespace TauCeti

open MeasureTheory Set ProbabilityTheory
open scoped ENNReal

variable {s p r : ℝ}

/-! ### The elementary integrals in the height variable -/

/-- **The height integral of the part above the truncation.** For `0 < s < p` and every
`y ∈ [0, ∞]`,

`∫₀^∞ p t ^ (p - s - 1) (y - t)₊ ^ s dt = Γ(s + 1) Γ(p - s) / Γ(p) · y ^ p`.

It is a beta integral over `(0, y)`. -/
theorem lintegral_ofReal_mul_tsub_rpow (hs : 0 < s) (hsp : s < p) (y : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - s - 1)) * (y - ENNReal.ofReal t) ^ s =
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p) * y ^ p := by
  have hp : 0 < p := hs.trans hsp
  have hC := gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp
  induction y using ENNReal.cases_top_zero_ofReal with
  | top =>
    have htop : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - s - 1)) * (∞ - ENNReal.ofReal t) ^ s = ∞ := fun t ht => by
      rw [ENNReal.top_sub ENNReal.ofReal_ne_top, ENNReal.top_rpow_of_pos hs,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 (by have := mem_Ioi.1 ht; positivity)).ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi htop, setLIntegral_const, Real.volume_Ioi,
      ENNReal.top_rpow_of_pos hp, ENNReal.top_mul_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']
  | zero => simp [ENNReal.zero_rpow_of_pos hs, ENNReal.zero_rpow_of_pos hp]
  | ofReal b hb =>
    -- Above `b` the integrand vanishes.
    have hzero : ∫⁻ t in Ici b,
        ENNReal.ofReal (p * t ^ (p - s - 1)) * (ENNReal.ofReal b - ENNReal.ofReal t) ^ s = 0 := by
      refine (setLIntegral_congr_fun measurableSet_Ici fun t ht => ?_).trans lintegral_zero
      rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal (mem_Ici.1 ht)),
        ENNReal.zero_rpow_of_pos hs, mul_zero]
    -- On `(0, b)` it is the beta integrand.
    have hbeta : ∫⁻ t in Ioo 0 b,
        ENNReal.ofReal (p * t ^ (p - s - 1)) * (ENNReal.ofReal b - ENNReal.ofReal t) ^ s =
          ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p) *
            ENNReal.ofReal b ^ p := by
      have hpt : ∀ t ∈ Ioo 0 b,
          ENNReal.ofReal (p * t ^ (p - s - 1)) * (ENNReal.ofReal b - ENNReal.ofReal t) ^ s =
            ENNReal.ofReal (p * ((t - 0) ^ (p - s - 1) * (b - t) ^ (s + 1 - 1))) := fun t ht => by
        rw [← ENNReal.ofReal_sub _ ht.1.le,
          ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.2 ht.2.le) hs.le,
          ← ENNReal.ofReal_mul (by have := ht.1; positivity), sub_zero, add_sub_cancel_right,
          mul_assoc]
      have hint : IntegrableOn (fun t => p * ((t - 0) ^ (p - s - 1) * (b - t) ^ (s + 1 - 1)))
          (Ioo 0 b) :=
        (integrableOn_Ioo_sub_rpow_mul_sub_rpow (a := p - s) (b := s + 1) (by linarith)
          (by linarith) 0 b).const_mul p
      have hnonneg : 0 ≤ᵐ[volume.restrict (Ioo 0 b)]
          fun t => p * ((t - 0) ^ (p - s - 1) * (b - t) ^ (s + 1 - 1)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have := ht.1
        exact mul_nonneg hp.le (mul_nonneg (by positivity)
          (Real.rpow_nonneg (sub_nonneg.2 ht.2.le) _))
      rw [setLIntegral_congr_fun measurableSet_Ioo hpt,
        ← ofReal_integral_eq_lintegral_ofReal hint hnonneg, integral_const_mul,
        integral_Ioo_sub_rpow_mul_sub_rpow (by linarith) (by linarith) hb, ← mul_assoc,
        mul_beta_sub_add_one s hp.ne', sub_zero, show p - s + (s + 1) - 1 = p by ring,
        ENNReal.ofReal_mul hC.le, ENNReal.ofReal_rpow_of_nonneg hb.le hp.le]
    rw [← Ioo_union_Ici_eq_Ioi hb,
      lintegral_union measurableSet_Ici ((Iio_disjoint_Ici le_rfl).mono_left Ioo_subset_Iio_self),
      hbeta, hzero, add_zero]

/-- **The height integral of the part below the truncation.** For `0 < p < r` and every
`y ∈ [0, ∞]`,

`∫₀^∞ p t ^ (p - r - 1) min(y, t) ^ r dt = r / (r - p) · y ^ p`. -/
theorem lintegral_ofReal_mul_min_rpow (hp : 0 < p) (hpr : p < r) (y : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - r - 1)) * min y (ENNReal.ofReal t) ^ r =
      ENNReal.ofReal (r / (r - p)) * y ^ p := by
  have hr : 0 < r := hp.trans hpr
  -- Below the truncation the integrand is `p t ^ (p - 1)`.
  have hbelow : ∀ t ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (p * t ^ (p - r - 1)) * ENNReal.ofReal t ^ r =
        ENNReal.ofReal p * ENNReal.ofReal (t ^ (p - 1)) := fun t (ht : 0 < t) => by
    rw [ENNReal.ofReal_rpow_of_nonneg ht.le hr.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hp.le, mul_assoc, ← Real.rpow_add ht, show p - r - 1 + r = p - 1 by ring]
  induction y using ENNReal.cases_top_zero_ofReal with
  | top =>
    rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
        rw [min_eq_right le_top, hbelow t ht], lintegral_const_mul _ (by fun_prop),
      lintegral_ofReal_rpow_Ioi, ENNReal.top_rpow_of_pos hp,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hp).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos hr (sub_pos.2 hpr))).ne']
  | zero => simp [ENNReal.zero_rpow_of_pos hr, ENNReal.zero_rpow_of_pos hp]
  | ofReal b hb =>
    -- On `(0, b]` the integrand is `p t ^ (p - 1)`, with integral `b ^ p`.
    have hlow : ∫⁻ t in Ioc 0 b,
        ENNReal.ofReal (p * t ^ (p - r - 1)) * min (ENNReal.ofReal b) (ENNReal.ofReal t) ^ r =
          ENNReal.ofReal (b ^ p) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
          rw [min_eq_right (ENNReal.ofReal_le_ofReal ht.2), hbelow t ht.1],
        lintegral_const_mul _ (by fun_prop), Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm,
        lintegral_ofReal_rpow_Ioo (by linarith) hb.le, sub_add_cancel,
        ← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']
    -- On `(b, ∞)` it is `p b ^ r t ^ (p - r - 1)`, with integral `p b ^ r · b ^ (p - r) / (r - p)`.
    have hhigh : ∫⁻ t in Ioi b,
        ENNReal.ofReal (p * t ^ (p - r - 1)) * min (ENNReal.ofReal b) (ENNReal.ofReal t) ^ r =
          ENNReal.ofReal (p * b ^ r) * ENNReal.ofReal (b ^ (p - r) / (r - p)) := by
      have hpt : ∀ t ∈ Ioi b,
          ENNReal.ofReal (p * t ^ (p - r - 1)) * min (ENNReal.ofReal b) (ENNReal.ofReal t) ^ r =
          ENNReal.ofReal (p * b ^ r) * ENNReal.ofReal (t ^ (p - r - 1)) := fun t (ht : b < t) => by
        rw [min_eq_left (ENNReal.ofReal_le_ofReal ht.le), ENNReal.ofReal_rpow_of_nonneg hb.le hr.le,
          ← ENNReal.ofReal_mul (by have := hb.trans ht; positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact congrArg ENNReal.ofReal (by ring)
      rw [setLIntegral_congr_fun measurableSet_Ioi hpt, lintegral_const_mul _ (by fun_prop),
        lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hb, sub_add_cancel, neg_div, ← div_neg,
        neg_sub]
    have hbr : b ^ r * b ^ (p - r) = b ^ p := by rw [← Real.rpow_add hb, add_sub_cancel]
    rw [← Ioc_union_Ioi_eq_Ioi hb.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      hlow, hhigh, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg hb.le hp.le,
      ← ENNReal.ofReal_mul (div_pos hr (sub_pos.2 hpr)).le]
    congr 1
    rw [← hbr]
    field_simp
    ring

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ≥0∞} {W : ℝ≥0∞} {l : ℝ}

/-! ### Weak-type input -/

/-- **The moment of the part above a truncation, for weak-type input.** If the superlevel sets
of `g` above the height `l > 0` decay like `μ {g > t} ≤ t ^ (-p) W`, then for `0 < s < p`

`∫ (g - l)₊ ^ s dμ ≤ Γ(s + 1) Γ(p - s) / Γ(p) · l ^ (s - p) · W`.

No measurability of `g` is needed. -/
theorem lintegral_tsub_rpow_le_of_measure_lt_le (hs : 0 < s) (hsp : s < p) (hl : 0 < l)
    (h : ∀ t, l < t → μ {x | ENNReal.ofReal t < g x} ≤ ENNReal.ofReal (t ^ (-p)) * W) :
    ∫⁻ x, (g x - ENNReal.ofReal l) ^ s ∂μ ≤
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * l ^ (s - p)) *
        W := by
  have hlevel : ∀ t ∈ Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < g x - ENNReal.ofReal l} *
      ENNReal.ofReal (t ^ (s - 1)) ≤
        ENNReal.ofReal ((l + t) ^ (-p)) * ENNReal.ofReal (t ^ (s - 1)) * W := fun t ht => by
    have ht : 0 < t := ht
    have hset : {x | ENNReal.ofReal t < g x - ENNReal.ofReal l} =
        {x | ENNReal.ofReal (l + t) < g x} := by
      ext x
      rw [mem_ofPred_eq, mem_ofPred_eq, lt_tsub_iff_right, ← ENNReal.ofReal_add ht.le hl.le,
        add_comm t]
    rw [hset, mul_right_comm]
    gcongr
    exact h _ (by linarith)
  calc ∫⁻ x, (g x - ENNReal.ofReal l) ^ s ∂μ
      ≤ ENNReal.ofReal s * ∫⁻ t in Ioi (0 : ℝ),
          μ {x | ENNReal.ofReal t < g x - ENNReal.ofReal l} * ENNReal.ofReal (t ^ (s - 1)) :=
        μ.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul hs
    _ ≤ ENNReal.ofReal s * ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((l + t) ^ (-p)) * ENNReal.ofReal (t ^ (s - 1)) * W := by
        gcongr ENNReal.ofReal s * ?_
        exact setLIntegral_mono' measurableSet_Ioi hlevel
    _ = _ := by
        rw [lintegral_mul_const _ (by fun_prop), lintegral_ofReal_add_rpow_neg_mul_rpow hs hsp hl,
          ← mul_assoc, ← ENNReal.ofReal_mul hs.le]
        congr 2
        rw [← mul_assoc, mul_beta_sub p hs.ne']

/-- **The moment of the part below a truncation, for weak-type input.** If the superlevel sets
of `g` below the height `l ≥ 0` decay like `μ {g > t} ≤ t ^ (-p) W`, then for `p < r` with
`0 < r`

`∫ min(g, l) ^ r dμ ≤ r / (r - p) · l ^ (r - p) · W`.

No measurability of `g` is needed, and the exponent `p` may be any real number below `r`. -/
theorem lintegral_min_rpow_le_of_measure_lt_le (hr : 0 < r) (hpr : p < r) (hl : 0 ≤ l)
    (h : ∀ t, 0 < t → t < l → μ {x | ENNReal.ofReal t < g x} ≤ ENNReal.ofReal (t ^ (-p)) * W) :
    ∫⁻ x, min (g x) (ENNReal.ofReal l) ^ r ∂μ ≤ ENNReal.ofReal (r / (r - p) * l ^ (r - p)) * W := by
  have hlevel : ∀ t ∈ Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < min (g x) (ENNReal.ofReal l)} *
      ENNReal.ofReal (t ^ (r - 1)) ≤
        (Iio l).indicator (fun t => ENNReal.ofReal (t ^ (r - p - 1)) * W) t := fun t ht => by
    have ht : 0 < t := ht
    rcases lt_or_ge t l with htl | htl
    · rw [indicator_of_mem htl]
      have hsub : {x | ENNReal.ofReal t < min (g x) (ENNReal.ofReal l)} ⊆
          {x | ENNReal.ofReal t < g x} := fun x hx =>
        mem_ofPred.2 ((mem_ofPred.1 hx).trans_le (min_le_left _ _))
      calc _ ≤ ENNReal.ofReal (t ^ (-p)) * W * ENNReal.ofReal (t ^ (r - 1)) := by
            gcongr
            exact (measure_mono hsub).trans (h t ht htl)
        _ = _ := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht,
              show -p + (r - 1) = r - p - 1 by ring]
    · rw [indicator_of_notMem (not_lt.2 htl)]
      have hempty : {x | ENNReal.ofReal t < min (g x) (ENNReal.ofReal l)} = ∅ :=
        eq_empty_of_forall_notMem fun x hx =>
          (lt_of_lt_of_le hx ((min_le_right _ _).trans (ENNReal.ofReal_le_ofReal htl))).false
      rw [hempty, measure_empty, zero_mul]
  calc ∫⁻ x, min (g x) (ENNReal.ofReal l) ^ r ∂μ
      ≤ ENNReal.ofReal r * ∫⁻ t in Ioi (0 : ℝ),
          μ {x | ENNReal.ofReal t < min (g x) (ENNReal.ofReal l)} * ENNReal.ofReal (t ^ (r - 1)) :=
        μ.lintegral_rpow_le_lintegral_meas_ofReal_lt_mul hr
    _ ≤ ENNReal.ofReal r * ∫⁻ t in Ioi (0 : ℝ),
          (Iio l).indicator (fun t => ENNReal.ofReal (t ^ (r - p - 1)) * W) t := by
        gcongr ENNReal.ofReal r * ?_
        exact setLIntegral_mono' measurableSet_Ioi hlevel
    _ = _ := by
        rw [setLIntegral_indicator measurableSet_Iio, Iio_inter_Ioi, lintegral_mul_const _
          (by fun_prop), lintegral_ofReal_rpow_Ioo (by linarith) hl, ← mul_assoc,
          ← ENNReal.ofReal_mul hr.le, show r - p - 1 + 1 = r - p by ring]
        congr 2
        ring

/-! ### Strong-type input -/

/-- **The layer cake identity for the part above a truncation.** For `0 < s < p` and an
a.e.-measurable `g` on an arbitrary measure space,

`∫₀^∞ p t ^ (p - s - 1) ∫ (g - t)₊ ^ s dμ dt = Γ(s + 1) Γ(p - s) / Γ(p) · ∫ g ^ p dμ`. -/
theorem lintegral_ofReal_mul_lintegral_tsub_rpow (hs : 0 < s) (hsp : s < p)
    (hg : AEMeasurable g μ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - s - 1)) *
        ∫⁻ x, (g x - ENNReal.ofReal t) ^ s ∂μ =
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p) *
        ∫⁻ x, g x ^ p ∂μ := by
  have hp : 0 < p := hs.trans hsp
  have hC := gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp
  rw [← lintegral_lintegral_comp_eq_mul_lintegral_rpow
    (K := fun t y => ENNReal.ofReal (p * t ^ (p - s - 1)) * (y - ENNReal.ofReal t) ^ s)
    (by fun_prop) (fun t a b hab => by dsimp only; gcongr) (fun t => by
      simp [ENNReal.zero_rpow_of_pos hs]) (ENNReal.ofReal_pos.2 hC).ne' hp
    (lintegral_ofReal_mul_tsub_rpow hs hsp) hg]
  exact setLIntegral_congr_fun measurableSet_Ioi fun t _ =>
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

/-- **The layer cake identity for the part below a truncation.** For `0 < p < r` and an
a.e.-measurable `g` on an arbitrary measure space,

`∫₀^∞ p t ^ (p - r - 1) ∫ min(g, t) ^ r dμ dt = r / (r - p) · ∫ g ^ p dμ`. -/
theorem lintegral_ofReal_mul_lintegral_min_rpow (hp : 0 < p) (hpr : p < r)
    (hg : AEMeasurable g μ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - r - 1)) *
        ∫⁻ x, min (g x) (ENNReal.ofReal t) ^ r ∂μ =
      ENNReal.ofReal (r / (r - p)) * ∫⁻ x, g x ^ p ∂μ := by
  have hr : 0 < r := hp.trans hpr
  rw [← lintegral_lintegral_comp_eq_mul_lintegral_rpow
    (K := fun t y => ENNReal.ofReal (p * t ^ (p - r - 1)) * min y (ENNReal.ofReal t) ^ r)
    (by fun_prop) (fun t a b hab => by dsimp only; gcongr) (fun t => by
      simp [ENNReal.zero_rpow_of_pos hr]) (ENNReal.ofReal_pos.2 (div_pos hr (sub_pos.2 hpr))).ne'
    hp (lintegral_ofReal_mul_min_rpow hp hpr) hg]
  exact setLIntegral_congr_fun measurableSet_Ioi fun t _ =>
    (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

/-- The moment `∫ (g - c t) ^ s dμ` of the part above the height `c t` is antitone, hence
measurable, in `t`. -/
theorem measurable_lintegral_tsub_rpow_comp_mul (g : α → ℝ≥0∞) (hs : 0 ≤ s) {c : ℝ}
    (hc : 0 ≤ c) : Measurable fun t => ∫⁻ x, (g x - ENNReal.ofReal (c * t)) ^ s ∂μ :=
  (Antitone.comp_monotone (g := fun l => ∫⁻ x, (g x - ENNReal.ofReal l) ^ s ∂μ)
    (fun _ _ h => lintegral_mono fun _ =>
      ENNReal.rpow_le_rpow (tsub_le_tsub_left (ENNReal.ofReal_le_ofReal h) _) hs)
    (monotone_id.const_mul hc)).measurable

/-- The moment `∫ min(g, c t) ^ r dμ` of the part below the height `c t` is monotone, hence
measurable, in `t`. -/
theorem measurable_lintegral_min_rpow_comp_mul (g : α → ℝ≥0∞) (hr : 0 ≤ r) {c : ℝ}
    (hc : 0 ≤ c) : Measurable fun t => ∫⁻ x, min (g x) (ENNReal.ofReal (c * t)) ^ r ∂μ :=
  (Monotone.comp (g := fun l => ∫⁻ x, min (g x) (ENNReal.ofReal l) ^ r ∂μ)
    (fun _ _ h => lintegral_mono fun _ =>
      ENNReal.rpow_le_rpow (min_le_min_left _ (ENNReal.ofReal_le_ofReal h)) hr)
    (monotone_id.const_mul hc)).measurable

/-- **Rescaling the height in a layer cake identity.** If `∫₀^∞ p t ^ q F(t) dt = C · I`, then
`p ∫₀^∞ F(c t) t ^ q dt = C c ^ (-(q + 1)) · I` for every scale `c > 0`. -/
theorem ofReal_mul_setLIntegral_comp_mul_rpow {F : ℝ → ℝ≥0∞} {q C : ℝ} {I : ℝ≥0∞} (hp : 0 ≤ p)
    (hC : 0 ≤ C) {c : ℝ} (hc : 0 < c)
    (hF : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ q) * F t = ENNReal.ofReal C * I) :
    ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), F (c * t) * ENNReal.ofReal (t ^ q) =
      ENNReal.ofReal (C * c ^ (-(q + 1))) * I := by
  have h : ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), F t * ENNReal.ofReal (t ^ q) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ q) * F t := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [ENNReal.ofReal_mul hp]
    ring
  calc _ = ENNReal.ofReal (c ^ (-(q + 1))) *
        (ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ), F t * ENNReal.ofReal (t ^ q)) := by
        rw [setLIntegral_comp_mul_left_mul_rpow (S := Ioi 0) F hc measurableSet_Ioi
          (fun t => by simp only [mem_Ioi, mul_pos_iff_of_pos_left hc]) Ioi_subset_Ici_self q]
        ring
    _ = _ := by
        rw [h, hF, ENNReal.ofReal_mul hC]
        ring

/-- The layer cake identity for the part above the height `c t`, after rescaling the height:
`p ∫₀^∞ t ^ (p - s - 1) ∫ (g - c t)₊ ^ s dμ dt = a(s, p) c ^ (s - p) ∫ g ^ p dμ` with
`a(s, p) = Γ(s + 1) Γ(p - s) / Γ(p)`. -/
theorem ofReal_mul_setLIntegral_lintegral_tsub_rpow_comp_mul {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) (hs : 0 < s) (hsp : s < p) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ x, (g x - ENNReal.ofReal (c * t)) ^ s ∂μ) * ENNReal.ofReal (t ^ (p - s - 1)) =
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * c ^ (s - p)) *
        ∫⁻ x, g x ^ p ∂μ := by
  rw [show c ^ (s - p) = c ^ (-(p - s - 1 + 1)) by congr 1; ring]
  exact ofReal_mul_setLIntegral_comp_mul_rpow (F := fun l => ∫⁻ x, (g x - ENNReal.ofReal l) ^ s ∂μ)
    (hs.trans hsp).le (gamma_add_one_mul_gamma_sub_div_gamma_pos hs hsp).le hc
    (lintegral_ofReal_mul_lintegral_tsub_rpow hs hsp hg)

/-- The layer cake identity for the part below the height `c t`, after rescaling the height:
`p ∫₀^∞ t ^ (p - r - 1) ∫ min(g, c t) ^ r dμ dt = r / (r - p) c ^ (r - p) ∫ g ^ p dμ`. -/
theorem ofReal_mul_setLIntegral_lintegral_min_rpow_comp_mul {g : α → ℝ≥0∞}
    (hg : AEMeasurable g μ) (hp : 0 < p) (hpr : p < r) {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal p * ∫⁻ t in Ioi (0 : ℝ),
        (∫⁻ x, min (g x) (ENNReal.ofReal (c * t)) ^ r ∂μ) * ENNReal.ofReal (t ^ (p - r - 1)) =
      ENNReal.ofReal (r / (r - p) * c ^ (r - p)) * ∫⁻ x, g x ^ p ∂μ := by
  rw [show c ^ (r - p) = c ^ (-(p - r - 1 + 1)) by congr 1; ring]
  exact ofReal_mul_setLIntegral_comp_mul_rpow
    (F := fun l => ∫⁻ x, min (g x) (ENNReal.ofReal l) ^ r ∂μ) hp.le
    (div_pos (hp.trans hpr) (sub_pos.2 hpr)).le hc
    (lintegral_ofReal_mul_lintegral_min_rpow hp hpr hg)

/-! ### Truncation of Banach-valued functions by the radial retraction -/

section RadialRetraction

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The remainder of the radial retraction of a weak `Lᵖ` function.** For `0 < s < p` and a
radius `l > 0`, the part of `f` that the radial retraction `R_l` removes satisfies

`∫ ‖f - R_l f‖ ^ s dμ ≤ Γ(s + 1) Γ(p - s) / Γ(p) · l ^ (s - p) · ‖f‖_{p, ∞} ^ p`. -/
theorem lintegral_enorm_sub_radialRetraction_rpow_le (hs : 0 < s) (hsp : s < p) (hl : 0 < l)
    (f : α → E) :
    ∫⁻ x, ‖f x - radialRetraction l (f x)‖ₑ ^ s ∂μ ≤
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p * l ^ (s - p)) *
        eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p := by
  simp_rw [enorm_sub_radialRetraction hl.le]
  exact lintegral_tsub_rpow_le_of_measure_lt_le hs hsp hl fun t ht =>
    measure_ofReal_lt_enorm_le_rpow_neg_mul_eLorentzNorm_top (hs.trans hsp) (hl.trans ht)

/-- **The radial retraction of a weak `Lᵖ` function.** For `0 < p < r` and a radius `l ≥ 0`,
the radial retraction `R_l f` satisfies

`∫ ‖R_l f‖ ^ r dμ ≤ r / (r - p) · l ^ (r - p) · ‖f‖_{p, ∞} ^ p`. -/
theorem lintegral_enorm_radialRetraction_rpow_le (hp : 0 < p) (hpr : p < r) (hl : 0 ≤ l)
    (f : α → E) :
    ∫⁻ x, ‖radialRetraction l (f x)‖ₑ ^ r ∂μ ≤
      ENNReal.ofReal (r / (r - p) * l ^ (r - p)) * eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p := by
  simp_rw [enorm_radialRetraction hl]
  exact lintegral_min_rpow_le_of_measure_lt_le (hp.trans hpr) hpr hl fun t ht _ =>
    measure_ofReal_lt_enorm_le_rpow_neg_mul_eLorentzNorm_top hp ht

/-- **The remainder of the radial retraction of a weak `Lᵖ` function lies in `Lˢ`.** For
`0 < s < p` and a radius `l > 0`, the part `f - R_l f` of `f ∈ L^{p, ∞}` that the radial
retraction removes lies in `Lˢ`. -/
theorem MemLorentz.memLp_sub_radialRetraction {f : α → E}
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hs : 0 < s) (hsp : s < p) (hl : 0 < l) :
    MemLp (fun x => f x - radialRetraction l (f x)) (ENNReal.ofReal s) μ := by
  have hmeas : AEStronglyMeasurable (fun x => f x - radialRetraction l (f x)) μ :=
    hf.aestronglyMeasurable.sub ((lipschitzWith_radialRetraction hl.le).continuous
      |>.comp_aestronglyMeasurable hf.aestronglyMeasurable)
  rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hs).ne',
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hs).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hs.le]
  exact (lintegral_enorm_sub_radialRetraction_rpow_le hs hsp hl f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (hs.trans hsp).le hf.eLorentzNorm_ne_top))

/-- **The radial retraction of a weak `Lᵖ` function lies in `Lʳ`.** For `0 < p < r` and a
radius `l ≥ 0`, the radial retraction `R_l f` of `f ∈ L^{p, ∞}` lies in `Lʳ`. -/
theorem MemLorentz.memLp_radialRetraction {f : α → E}
    (hf : MemLorentz f (ENNReal.ofReal p) ∞ μ) (hp : 0 < p) (hpr : p < r) (hl : 0 ≤ l) :
    MemLp (fun x => radialRetraction l (f x)) (ENNReal.ofReal r) μ := by
  have hr : 0 < r := hp.trans hpr
  have hmeas : AEStronglyMeasurable (fun x => radialRetraction l (f x)) μ :=
    (lipschitzWith_radialRetraction hl).continuous.comp_aestronglyMeasurable
      hf.aestronglyMeasurable
  rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.2 hr).ne',
    eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hr).ne'
    ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hr.le]
  exact (lintegral_enorm_radialRetraction_rpow_le hp hpr hl f).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hp.le hf.eLorentzNorm_ne_top))

/-- **The layer cake identity for the remainder of the radial retraction.** For `0 < s < p` and
an a.e. strongly measurable `f`,

`∫₀^∞ p t ^ (p - s - 1) ∫ ‖f - R_t f‖ ^ s dμ dt = Γ(s + 1) Γ(p - s) / Γ(p) · ∫ ‖f‖ ^ p dμ`. -/
theorem lintegral_ofReal_mul_lintegral_enorm_sub_radialRetraction_rpow (hs : 0 < s)
    (hsp : s < p) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - s - 1)) *
        ∫⁻ x, ‖f x - radialRetraction t (f x)‖ₑ ^ s ∂μ =
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [← lintegral_ofReal_mul_lintegral_tsub_rpow hs hsp hf.eNorm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp_rw [enorm_sub_radialRetraction (le_of_lt ht)]

/-- **The layer cake identity for the radial retraction.** For `0 < p < r` and an a.e. strongly
measurable `f`,

`∫₀^∞ p t ^ (p - r - 1) ∫ ‖R_t f‖ ^ r dμ dt = r / (r - p) · ∫ ‖f‖ ^ p dμ`. -/
theorem lintegral_ofReal_mul_lintegral_enorm_radialRetraction_rpow (hp : 0 < p) (hpr : p < r)
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - r - 1)) *
        ∫⁻ x, ‖radialRetraction t (f x)‖ₑ ^ r ∂μ =
      ENNReal.ofReal (r / (r - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  rw [← lintegral_ofReal_mul_lintegral_min_rpow hp hpr hf.eNorm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  simp_rw [enorm_radialRetraction (le_of_lt ht)]

end RadialRetraction

end TauCeti
