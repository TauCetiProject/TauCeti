/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Ball.Retraction
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Analysis.SpecialFunctions.Pow.Integral
public import TauCeti.MeasureTheory.Function.Lorentz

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
  `TauCeti.eLorentzNorm f p ∞ μ` supplies this hypothesis with `W = ‖f‖_{p, ∞} ^ p`.
* **Strong-type input.** Integrating the two moments in the height against `p t ^ (p - s - 1)`
  and `p t ^ (p - r - 1)` recovers `a(s, p) ∫ g ^ p dμ` and `b(r, p) ∫ g ^ p dμ` exactly, on an
  arbitrary measure space.

In the strong-type identities the pointwise height integrals are beta integrals
(`TauCeti.lintegral_ofReal_mul_tsub_rpow`, `TauCeti.lintegral_ofReal_mul_min_rpow`), and Tonelli's
theorem exchanges the two integrals on the σ-finite part of `μ` carried by `{g > 0}`. In the
weak-type bounds the layer cake formula reduces the remainder to Euler's second beta integral
`∫₀^∞ (l + u) ^ (-p) u ^ (s - 1) du = Β(s, p - s) l ^ (s - p)`, and the truncated part to the
integral of `t ^ (r - p - 1)` over `(0, l)`.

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
* `TauCeti.enorm_sub_radialRetraction`, `TauCeti.enorm_radialRetraction`: the two parts of the
  radial retraction.
* `TauCeti.lintegral_enorm_sub_radialRetraction_rpow_le`,
  `TauCeti.lintegral_enorm_radialRetraction_rpow_le`,
  `TauCeti.lintegral_ofReal_mul_lintegral_enorm_sub_radialRetraction_rpow`,
  `TauCeti.lintegral_ofReal_mul_lintegral_enorm_radialRetraction_rpow`: the same statements for
  the radial retraction of a Banach-valued function, with the weak `Lᵖ` gauge.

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

/-- The coefficient `Γ(s + 1) Γ(p - s) / Γ(p)` is positive for `0 < s < p`. -/
private theorem gamma_mul_gamma_div_gamma_pos (hs : 0 < s) (hsp : s < p) :
    0 < Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p :=
  div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (hs.trans hsp))

/-- The coefficient `p Β(p - s, s + 1)` is `Γ(s + 1) Γ(p - s) / Γ(p)`. -/
private theorem mul_beta_sub_add_one (hs : 0 < s) (hsp : s < p) :
    p * beta (p - s) (s + 1) = Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p := by
  have hp : 0 < p := hs.trans hsp
  have hΓ : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  rw [beta, show p - s + (s + 1) = p + 1 by ring, Real.Gamma_add_one hp.ne']
  field_simp

/-- **The height integral of the part above the truncation.** For `0 < s < p` and every
`y ∈ [0, ∞]`,

`∫₀^∞ p t ^ (p - s - 1) (y - t)₊ ^ s dt = Γ(s + 1) Γ(p - s) / Γ(p) · y ^ p`.

It is a beta integral over `(0, y)`. -/
theorem lintegral_ofReal_mul_tsub_rpow (hs : 0 < s) (hsp : s < p) (y : ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - s - 1)) * (y - ENNReal.ofReal t) ^ s =
      ENNReal.ofReal (Real.Gamma (s + 1) * Real.Gamma (p - s) / Real.Gamma p) * y ^ p := by
  have hp : 0 < p := hs.trans hsp
  have hC := gamma_mul_gamma_div_gamma_pos hs hsp
  rcases eq_or_ne y ∞ with rfl | hy
  · have htop : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - s - 1)) * (∞ - ENNReal.ofReal t) ^ s = ∞ := fun t ht => by
      rw [ENNReal.top_sub ENNReal.ofReal_ne_top, ENNReal.top_rpow_of_pos hs,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 (by have := mem_Ioi.1 ht; positivity)).ne']
    rw [setLIntegral_congr_fun measurableSet_Ioi htop, setLIntegral_const, Real.volume_Ioi,
      ENNReal.top_rpow_of_pos hp, ENNReal.top_mul_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hC).ne']
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 ≤ b ∧ y = ENNReal.ofReal b :=
    ⟨y.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hy).symm⟩
  rcases hb.eq_or_lt with rfl | hb
  · simp [ENNReal.zero_rpow_of_pos hs, ENNReal.zero_rpow_of_pos hp]
  -- Above `b` the integrand vanishes; on `(0, b)` it is the beta integrand.
  have hzero : ∀ t ∈ Ici b,
      ENNReal.ofReal (p * t ^ (p - s - 1)) * (ENNReal.ofReal b - ENNReal.ofReal t) ^ s = 0 :=
    fun t ht => by
      rw [tsub_eq_zero_of_le (ENNReal.ofReal_le_ofReal (mem_Ici.1 ht)),
        ENNReal.zero_rpow_of_pos hs, mul_zero]
  have hbeta : ∀ t ∈ Ioo 0 b,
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
  rw [← Ioo_union_Ici_eq_Ioi hb,
    lintegral_union measurableSet_Ici ((Iio_disjoint_Ici le_rfl).mono_left Ioo_subset_Iio_self),
    setLIntegral_congr_fun measurableSet_Ici hzero, lintegral_zero, add_zero,
    setLIntegral_congr_fun measurableSet_Ioo hbeta,
    ← ofReal_integral_eq_lintegral_ofReal hint, integral_const_mul,
    integral_Ioo_sub_rpow_mul_sub_rpow (by linarith) (by linarith) hb,
    ENNReal.ofReal_rpow_of_nonneg hb.le hp.le, ← ENNReal.ofReal_mul hC.le, ← mul_assoc,
    mul_beta_sub_add_one hs hsp, sub_zero, show p - s + (s + 1) - 1 = p by ring]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have := ht.1
    have := ht.2
    simp only [sub_zero, add_sub_cancel_right]
    exact mul_nonneg hp.le (mul_nonneg (by positivity)
      (Real.rpow_nonneg (sub_nonneg.2 ht.2.le) _))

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
        ENNReal.ofReal p * ENNReal.ofReal (t ^ (p - 1)) := fun t ht => by
    have ht : 0 < t := ht
    rw [ENNReal.ofReal_rpow_of_nonneg ht.le hr.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hp.le, mul_assoc, ← Real.rpow_add ht, show p - r - 1 + r = p - 1 by ring]
  rcases eq_or_ne y ∞ with rfl | hy
  · rw [setLIntegral_congr_fun measurableSet_Ioi fun t ht => by
        rw [min_eq_right le_top, hbelow t ht], lintegral_const_mul _ (by fun_prop),
      lintegral_ofReal_rpow_Ioi, ENNReal.top_rpow_of_pos hp,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hp).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (div_pos hr (sub_pos.2 hpr))).ne']
  obtain ⟨b, hb, rfl⟩ : ∃ b : ℝ, 0 ≤ b ∧ y = ENNReal.ofReal b :=
    ⟨y.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hy).symm⟩
  rcases hb.eq_or_lt with rfl | hb
  · simp [ENNReal.zero_rpow_of_pos hr, ENNReal.zero_rpow_of_pos hp]
  have hlow : ∀ t ∈ Ioc 0 b,
      ENNReal.ofReal (p * t ^ (p - r - 1)) * min (ENNReal.ofReal b) (ENNReal.ofReal t) ^ r =
        ENNReal.ofReal p * ENNReal.ofReal (t ^ (p - 1)) := fun t ht => by
    rw [min_eq_right (ENNReal.ofReal_le_ofReal ht.2), hbelow t ht.1]
  have hhigh : ∀ t ∈ Ioi b,
      ENNReal.ofReal (p * t ^ (p - r - 1)) * min (ENNReal.ofReal b) (ENNReal.ofReal t) ^ r =
        ENNReal.ofReal (p * b ^ r) * ENNReal.ofReal (t ^ (p - r - 1)) := fun t ht => by
    have ht : b < t := ht
    rw [min_eq_left (ENNReal.ofReal_le_ofReal ht.le), ENNReal.ofReal_rpow_of_nonneg hb.le hr.le,
      ← ENNReal.ofReal_mul (by have := hb.trans ht; positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  have h₂ : ∫⁻ t in Ioi b, ENNReal.ofReal (t ^ (p - r - 1)) =
      ENNReal.ofReal (b ^ (p - r) / (r - p)) := by
    rw [lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hb, sub_add_cancel, neg_div,
      ← div_neg, neg_sub]
  have hbr : b ^ r * b ^ (p - r) = b ^ p := by rw [← Real.rpow_add hb, add_sub_cancel]
  rw [← Ioc_union_Ioi_eq_Ioi hb.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
    setLIntegral_congr_fun measurableSet_Ioc hlow, setLIntegral_congr_fun measurableSet_Ioi hhigh,
    lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm, lintegral_ofReal_rpow_Ioo (by linarith) hb.le,
    sub_add_cancel, h₂,
    ENNReal.ofReal_rpow_of_nonneg hb.le hp.le, ← ENNReal.ofReal_mul hp.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (div_pos hr (sub_pos.2 hpr)).le]
  congr 1
  rw [← hbr]
  field_simp
  ring

/-- Euler's second beta integral at scale `l`:
`∫₀^∞ (l + t) ^ (-p) t ^ (s - 1) dt = Β(s, p - s) l ^ (s - p)`. -/
private theorem lintegral_ofReal_add_rpow_neg_mul_rpow (hs : 0 < s) (hsp : s < p) {l : ℝ}
    (hl : 0 < l) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((l + t) ^ (-p)) * ENNReal.ofReal (t ^ (s - 1)) =
      ENNReal.ofReal (beta s (p - s) * l ^ (s - p)) := by
  have hunit : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 + x) ^ (-p)) * ENNReal.ofReal (x ^ (s - 1)) =
      ENNReal.ofReal (beta s (p - s)) := by
    have hint := integrableOn_rpow_mul_one_add_rpow hs (sub_pos.2 hsp)
    rw [add_sub_cancel] at hint
    rw [← integral_rpow_mul_one_add_rpow hs (sub_pos.2 hsp), add_sub_cancel,
      ofReal_integral_eq_lintegral_ofReal hint]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
      have hx : 0 < x := hx
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx : 0 < x := hx
      positivity
  have hscale := setLIntegral_comp_mul_left_mul_rpow (fun t => ENNReal.ofReal ((l + t) ^ (-p))) hl
    (S := Ioi 0) (T := Ioi 0) measurableSet_Ioi (fun x => by simp [mul_pos_iff_of_pos_left hl])
    Ioi_subset_Ici_self (s - 1)
  have hleft : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((l + l * x) ^ (-p)) *
      ENNReal.ofReal (x ^ (s - 1)) =
        ENNReal.ofReal (l ^ (-p)) * ENNReal.ofReal (beta s (p - s)) := by
    rw [← hunit, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx : 0 < x := hx
    rw [show l + l * x = l * (1 + x) by ring, Real.mul_rpow hl.le (by positivity),
      ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [hleft, sub_add_cancel] at hscale
  have hinv : ENNReal.ofReal (l ^ s) * ENNReal.ofReal (l ^ (-s)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hl]
    simp
  calc _ = ENNReal.ofReal (l ^ s) * (ENNReal.ofReal (l ^ (-s)) *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((l + t) ^ (-p)) * ENNReal.ofReal (t ^ (s - 1))) := by
        rw [← mul_assoc, hinv, one_mul]
    _ = _ := by
      rw [← hscale, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [sub_eq_add_neg s p, Real.rpow_add hl]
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
        rw [beta, add_sub_cancel, Real.Gamma_add_one hs.ne']
        ring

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
            rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add ht]
            ring_nf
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

/-- If no superlevel set `{g > 1 / (n + 1)}` has infinite measure, then `μ` restricted to
`{g > 0}` is σ-finite. -/
private theorem sigmaFinite_restrict_pos_of_measure_lt_ne_top (hg : Measurable g)
    (h : ∀ n : ℕ, μ {x | ((n : ℝ≥0∞) + 1)⁻¹ < g x} ≠ ∞) :
    SigmaFinite (μ.restrict {x | 0 < g x}) := by
  have hs : MeasurableSet {x | 0 < g x} := measurableSet_lt measurable_const hg
  refine ⟨⟨⟨fun n => {x | ((n : ℝ≥0∞) + 1)⁻¹ < g x} ∪ {x | 0 < g x}ᶜ,
    fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · rw [Measure.restrict_apply' hs]
    refine (measure_mono ?_).trans_lt (lt_top_iff_ne_top.2 (h n))
    rintro x ⟨hx | hx, hx'⟩
    exacts [hx, absurd hx' hx]
  · refine eq_univ_of_forall fun x => ?_
    rcases eq_or_ne (g x) 0 with hx | hx
    · exact mem_iUnion.2 ⟨0, mem_union_right _ (by simp [hx])⟩
    · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
      exact mem_iUnion.2
        ⟨n, mem_union_left _ ((ENNReal.inv_le_inv' le_self_add).trans_lt hn)⟩

/-- Integrating a monotone kernel `K t` of `g` in the height `t`: if
`∫₀^∞ K t y dt = C y ^ p` for every `y` and `K t 0 = 0`, then
`∫₀^∞ ∫ K t (g x) dμ dt = C ∫ g ^ p dμ` for every measure `μ`. Only the part of `μ` carried by
`{g > 0}` enters; when it is σ-finite this is Tonelli's theorem, and otherwise some superlevel set
`{g > c}` with `c > 0` has infinite measure, which makes both sides infinite. -/
private theorem lintegral_lintegral_comp_eq_mul_lintegral_rpow {K : ℝ → ℝ≥0∞ → ℝ≥0∞}
    (hK : Measurable (Function.uncurry K)) (hmono : ∀ t, Monotone (K t)) (hK0 : ∀ t, K t 0 = 0)
    {C : ℝ≥0∞} (hC : C ≠ 0) (hp : 0 < p) (hKy : ∀ y, ∫⁻ t in Ioi (0 : ℝ), K t y = C * y ^ p)
    (hg : AEMeasurable g μ) :
    ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K t (g x) ∂μ = C * ∫⁻ x, g x ^ p ∂μ := by
  have hae := hg.ae_eq_mk
  have h₁ : ∀ t, ∫⁻ x, K t (g x) ∂μ = ∫⁻ x, K t (hg.mk g x) ∂μ := fun t =>
    lintegral_congr_ae (hae.mono fun x hx => by simp only [hx])
  have h₂ : ∫⁻ x, g x ^ p ∂μ = ∫⁻ x, hg.mk g x ^ p ∂μ :=
    lintegral_congr_ae (hae.mono fun x hx => by simp only [hx])
  simp_rw [h₁, h₂]
  have hf : Measurable (hg.mk g) := hg.measurable_mk
  generalize hg.mk g = f at hf ⊢
  by_cases hlev : ∀ n : ℕ, μ {x | ((n : ℝ≥0∞) + 1)⁻¹ < f x} ≠ ∞
  · -- Tonelli's theorem on the σ-finite part of `μ` carried by `{f > 0}`.
    have := sigmaFinite_restrict_pos_of_measure_lt_ne_top hf hlev
    have hrestrict : ∀ t, ∫⁻ x, K t (f x) ∂μ = ∫⁻ x, K t (f x) ∂(μ.restrict {x | 0 < f x}) :=
      fun t => (setLIntegral_eq_of_support_subset <| Function.support_subset_iff'.2 fun x hx => by
        have hx0 : f x = 0 := nonpos_iff_eq_zero.1 (not_lt.1 (mt mem_ofPred.2 hx))
        rw [hx0, hK0]).symm
    simp_rw [hrestrict]
    rw [← lintegral_rpow_restrict_pos (μ := μ) hf hp]
    have hKf : Measurable (Function.uncurry fun (t : ℝ) (x : α) => K t (f x)) :=
      hK.comp (measurable_fst.prodMk (hf.comp measurable_snd))
    rw [lintegral_lintegral_swap hKf.aemeasurable]
    simp_rw [hKy]
    exact lintegral_const_mul _ (hf.pow_const p)
  · -- A superlevel set of infinite measure makes both sides infinite.
    obtain ⟨n, hn⟩ := not_forall.1 hlev
    rw [not_not] at hn
    set c : ℝ≥0∞ := ((n : ℝ≥0∞) + 1)⁻¹
    have hcp : c ^ p ≠ 0 := (ENNReal.rpow_pos (by simp [c]) (by simp [c])).ne'
    have hlower : ∀ F : ℝ≥0∞ → ℝ≥0∞, Monotone F → F c * ∞ ≤ ∫⁻ x, F (f x) ∂μ := fun F hF =>
      calc F c * ∞ = ∫⁻ _ in {x | c < f x}, F c ∂μ := by rw [setLIntegral_const, hn]
        _ ≤ ∫⁻ x in {x | c < f x}, F (f x) ∂μ :=
          setLIntegral_mono' (measurableSet_lt measurable_const hf) fun x hx => hF hx.le
        _ ≤ ∫⁻ x, F (f x) ∂μ := setLIntegral_le_lintegral _ _
    have hR : ∫⁻ x, f x ^ p ∂μ = ∞ :=
      top_le_iff.1 <| (ENNReal.mul_top hcp).symm.le.trans
        (hlower (· ^ p) fun _ _ hab => ENNReal.rpow_le_rpow hab hp.le)
    have hL : ∫⁻ t in Ioi (0 : ℝ), ∫⁻ x, K t (f x) ∂μ = ∞ := by
      refine top_le_iff.1 ?_
      calc ∞ = C * c ^ p * ∞ := (ENNReal.mul_top (mul_ne_zero hC hcp)).symm
        _ = ∫⁻ t in Ioi (0 : ℝ), K t c * ∞ := by
          rw [lintegral_mul_const _ hK.of_uncurry_right, hKy]
        _ ≤ _ := lintegral_mono fun t => hlower (K t) (hmono t)
    rw [hL, hR, ENNReal.mul_top hC]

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
  have hC := gamma_mul_gamma_div_gamma_pos hs hsp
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

/-! ### Truncation of Banach-valued functions by the radial retraction -/

section RadialRetraction

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a nonnegative radius `l`, what the radial retraction removes from `x` has extended norm
`(‖x‖ₑ - l)₊`. -/
theorem enorm_sub_radialRetraction (hl : 0 ≤ l) (x : E) :
    ‖x - radialRetraction l x‖ₑ = ‖x‖ₑ - ENNReal.ofReal l := by
  simp only [← ofReal_norm]
  rw [norm_sub_radialRetraction hl, ENNReal.ofReal_max, ENNReal.ofReal_zero,
    max_eq_left (by simp), ENNReal.ofReal_sub _ hl]

/-- For a nonnegative radius `l`, the radial retraction of `x` has extended norm
`min ‖x‖ₑ l`. -/
@[simp]
theorem enorm_radialRetraction (hl : 0 ≤ l) (x : E) :
    ‖radialRetraction l x‖ₑ = min ‖x‖ₑ (ENNReal.ofReal l) := by
  simp only [← ofReal_norm]
  rw [norm_radialRetraction hl, ENNReal.ofReal_min]

omit [NormedSpace ℝ E] in
/-- Chebyshev's inequality for weak `Lᵖ` at a real height `t > 0`:
`μ {‖f‖ > t} ≤ t ^ (-p) ‖f‖_{p, ∞} ^ p`. -/
private theorem measure_ofReal_lt_enorm_le (hp : 0 < p) {t : ℝ} (ht : 0 < t) (f : α → E) :
    μ {x | ENNReal.ofReal t < ‖f x‖ₑ} ≤
      ENNReal.ofReal (t ^ (-p)) * eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p := by
  have h := measure_gt_le_eLorentzNorm_top_div_rpow (μ := μ) (f := f)
    (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 ht).ne'
    ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal hp.le, div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    mul_comm, ← ENNReal.ofReal_inv_of_pos ht,
    ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 ht.le) hp.le, Real.inv_rpow ht.le,
    ← Real.rpow_neg ht.le] at h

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
    measure_ofReal_lt_enorm_le (hs.trans hsp) (hl.trans ht) f

/-- **The radial retraction of a weak `Lᵖ` function.** For `0 < p < r` and a radius `l ≥ 0`,
the radial retraction `R_l f` satisfies

`∫ ‖R_l f‖ ^ r dμ ≤ r / (r - p) · l ^ (r - p) · ‖f‖_{p, ∞} ^ p`. -/
theorem lintegral_enorm_radialRetraction_rpow_le (hp : 0 < p) (hpr : p < r) (hl : 0 ≤ l)
    (f : α → E) :
    ∫⁻ x, ‖radialRetraction l (f x)‖ₑ ^ r ∂μ ≤
      ENNReal.ofReal (r / (r - p) * l ^ (r - p)) * eLorentzNorm f (ENNReal.ofReal p) ∞ μ ^ p := by
  simp_rw [enorm_radialRetraction hl]
  exact lintegral_min_rpow_le_of_measure_lt_le (hp.trans hpr) hpr hl fun t ht _ =>
    measure_ofReal_lt_enorm_le hp ht f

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
