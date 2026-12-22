/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Iterated
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Riesz.Basic
import TauCeti.Analysis.Complex.Coordinates
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.LSeries.Continuity
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Perron–Riesz inversion for Dirichlet series

On any pole-free vertical line `Re s = c` (`c ≠ 0` and `c ≠ 1`), for `0 ≤ x`, the Perron–Riesz
kernel

`TauCeti.perronRieszKernel x c t = x ^ (c + i t) / ((c + i t) * (c + i t - 1))`

is continuous and absolutely integrable over `t ∈ ℝ` (being
`O((min |c| |c - 1|)² + t²)⁻¹`), and at every non-pole height decomposes by partial fractions as
`x * perronIntegrand x (c - 1) t - perronIntegrand x c t`. For `0 ≤ x` and `c > 1`, shifting `c` by
`1` and applying order one of `TauCeti.integral_cpow_div_ascPochhammer` yields

`((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, perronRieszKernel x c t = if 1 ≤ x then x - 1 else 0`.

For `0 ≤ y` and `c > 1`, summing termwise against an absolutely convergent Dirichlet series
`LSeriesSummable a (c : ℂ)` via `MeasureTheory.integral_tsum` gives the absolutely convergent
inversion formula for the first Riesz sum:

`((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, LSeries a (c + i t) * perronRieszKernel y c t =`
`  TauCeti.rieszSum a y`.

The same termwise integration against the kernel `x ^ (s + j) / (s (s + 1) ⋯ (s + j))` of
`TauCeti.integral_cpow_div_ascPochhammer` gives Landau's iterated Perron identity: for `1 ≤ j`,
`0 ≤ x`, `0 < c` and `LSeriesSummable a (c : ℂ)`, with `s = c + i t`,

`((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, LSeries a s * (x ^ (s + j) / (s (s + 1) ⋯ (s + j))) =`
`  TauCeti.iteratedPerronSum a j x`,

the `j`-fold iterated integral of the partial sums of `a`, equivalently
`(1 / j!) ∑_{n ≤ x} a n (x - n) ^ j`.

## Main definitions

* `TauCeti.perronRieszKernel`: the Perron–Riesz kernel
  `x ^ (c + i t) / ((c + i t) * (c + i t - 1))`.
* `TauCeti.iteratedPerronKernel`: the order-`j` kernel `x ^ s / (s * (s - 1) * ... * (s - j))`,
  with `s = c + i t`.

## Main results

* `TauCeti.perronRieszKernel_eq_sub`: partial-fraction decomposition into `TauCeti.perronIntegrand`.
* `TauCeti.norm_perronRieszKernel_le`: quadratic decay bound in height `t` for `0 ≤ x`.
* `TauCeti.norm_perronRieszKernel_mul_one_add_sub_le`: the change of the kernel from ratio `z` to
  `z * (1 + η)` on a line `Re s = σ` with `0 < σ < 1` is at most `η z ^ σ / |σ + i t - 1|`.
* `TauCeti.integrable_perronRieszKernel`, `TauCeti.inv_mul_integral_perronRieszKernel`: full-line
  integrability for `0 ≤ x`, `c ≠ 0`, `c ≠ 1` and evaluation against `if 1 ≤ x then x - 1 else 0`
  for `0 ≤ x`, `1 < c`.
* `TauCeti.iteratedPerronKernel_succ`: the shifted-difference recurrence for consecutive orders.
* `TauCeti.integrable_iteratedPerronKernel`, `TauCeti.inv_mul_integral_iteratedPerronKernel`:
  full-line integrability for `0 ≤ x`, `1 ≤ j` on lines avoiding `0, ..., j`,
  and evaluation for `0 ≤ x`, `1 ≤ j < c` as `if 1 ≤ x then (x - 1)^j / j! else 0`.
* `TauCeti.integrable_LSeries_mul_of_integrable`,
  `TauCeti.integral_LSeries_mul_eq_tsum_integral`: a Dirichlet series along a vertical line times
  an integrable kernel is integrable, and integrates term by term where the series converges
  absolutely.
* `TauCeti.integrable_LSeries_mul_perronRieszKernel`,
  `TauCeti.inv_mul_integral_LSeries_mul_perronRieszKernel_eq_rieszSum`:
  absolute integrability along pole-free lines (`0 ≤ y`, `c ≠ 0`, `c ≠ 1`) and the Perron–Riesz
  inversion formula (`0 ≤ y`, `1 < c`).
* `TauCeti.integrable_LSeries_mul_cpow_add_div_ascPochhammer`,
  `TauCeti.inv_mul_integral_LSeries_mul_cpow_add_div_ascPochhammer_eq_iteratedPerronSum`:
  absolute convergence (`1 ≤ j`, `0 ≤ x`, `0 < c`) and Landau's iterated Perron identity.

## References

* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, Chapter 5.
* K. S. Kedlaya, *Notes on analytic number theory*, §1.6, Exercise 6.
* E. Landau, *Handbuch der Lehre von der Verteilung der Primzahlen*, §17.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, §3.12 and §9.
* Alex Kontorovich, Terence Tao et al., *Prime Number Theorem and more*,
  `PrimeNumberTheoremAnd/PerronFormula.lean` (`Perron.formulaLtOne`, `Perron.formulaGtOne`) as
  the cutoff precedent; order one of `TauCeti.integral_cpow_div_ascPochhammer` gives the
  first-order cutoff directly via Mellin inversion rather than contour shifts.
-/

public section

open Complex Filter MeasureTheory
open scoped Real Topology

namespace TauCeti

/-- The **Perron–Riesz kernel** at ratio `x`, abscissa `c`, and height `t`:
`x ^ (c + i t) / ((c + i t) * (c + i t - 1))`. -/
noncomputable def perronRieszKernel (x c t : ℝ) : ℂ :=
  (x : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I - 1))

/-- Defining equation of `TauCeti.perronRieszKernel`. -/
theorem perronRieszKernel_def (x c t : ℝ) :
    perronRieszKernel x c t =
      (x : ℂ) ^ ((c : ℂ) + t * I) / (((c : ℂ) + t * I) * ((c : ℂ) + t * I - 1)) :=
  (rfl)

/-- At ratio zero, the Perron–Riesz kernel vanishes. -/
@[simp]
theorem perronRieszKernel_zero (c t : ℝ) : perronRieszKernel 0 c t = 0 := by
  by_cases hline : (c : ℂ) + t * I = 0
  · simp [perronRieszKernel_def, hline]
  · rw [perronRieszKernel_def, Complex.ofReal_zero, Complex.zero_cpow hline, zero_div]

/-- At ratio one, the Perron–Riesz kernel equals `((c + i t) * (c + i t - 1))⁻¹`. -/
@[simp]
theorem perronRieszKernel_one (c t : ℝ) :
    perronRieszKernel 1 c t = (((c : ℂ) + t * I) * ((c : ℂ) + t * I - 1))⁻¹ := by
  rw [perronRieszKernel_def, Complex.ofReal_one, Complex.one_cpow, one_div]

private theorem perronRieszKernel_eq_mul_shifted (x c t : ℝ) :
    perronRieszKernel x c t = (x : ℂ) * ((x : ℂ) ^ (((c - 1 : ℝ) : ℂ) + t * I) /
      ((((c - 1 : ℝ) : ℂ) + t * I) * ((((c - 1 : ℝ) : ℂ) + t * I) + 1))) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [perronRieszKernel_def, mul_div_assoc', ← Complex.ofReal_add_mul_I_sub_one c t,
      Complex.mul_cpow_sub_one (Complex.ofReal_ne_zero.mpr hx)]
    congr 1
    ring

/-- Partial-fraction decomposition of the Perron–Riesz kernel in terms of `TauCeti.perronIntegrand`
away from the two poles `0` and `1`. -/
theorem perronRieszKernel_eq_sub (x c t : ℝ) (h0 : (c : ℂ) + t * I ≠ 0)
    (h1 : (c : ℂ) + t * I ≠ 1) :
    perronRieszKernel x c t = (x : ℂ) * perronIntegrand x (c - 1) t - perronIntegrand x c t := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have h1' : (c : ℂ) + t * I - 1 ≠ 0 := sub_ne_zero.mpr h1
    rw [perronRieszKernel_def, perronIntegrand_def, perronIntegrand_def, mul_div_assoc',
      ← Complex.ofReal_add_mul_I_sub_one c t,
      Complex.mul_cpow_sub_one (Complex.ofReal_ne_zero.mpr hx)]
    field_simp
    ring

/-- Pointwise quadratic decay of the Perron–Riesz kernel for `0 ≤ x`:
`‖perronRieszKernel x c t‖ ≤ x ^ c / ((min |c| |c - 1|) ^ 2 + t ^ 2)`. -/
theorem norm_perronRieszKernel_le {x : ℝ} (hx : 0 ≤ x) (c t : ℝ) :
    ‖perronRieszKernel x c t‖ ≤ x ^ c / ((min |c| |c - 1|) ^ 2 + t ^ 2) := by
  set δ : ℝ := min |c| |c - 1|
  have hδ : 0 ≤ δ := le_min (abs_nonneg c) (abs_nonneg (c - 1))
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [perronRieszKernel_zero c t, norm_zero]
    exact div_nonneg (Real.rpow_nonneg hx c) (by positivity)
  · rcases eq_or_lt_of_le (show 0 ≤ δ ^ 2 + t ^ 2 by positivity) with h0 | hpos
    · have ht : t = 0 := by nlinarith [sq_nonneg δ, sq_nonneg t]
      have hδ0 : δ = 0 := by nlinarith [sq_nonneg δ, sq_nonneg t]
      subst ht
      have hker : perronRieszKernel x c 0 = 0 := by
        rcases min_choice |c| |c - 1| with hmin | hmin
        · have hc : c = 0 := abs_eq_zero.mp (hmin ▸ hδ0)
          simp [perronRieszKernel_def, hc]
        · have hc : c = 1 := sub_eq_zero.mp (abs_eq_zero.mp (hmin ▸ hδ0))
          simp [perronRieszKernel_def, hc]
      rw [hker, norm_zero, ← h0, div_zero]
    · have hnum : ‖(x : ℂ) ^ ((c : ℂ) + t * I)‖ = x ^ c := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
        simp
      have hn1 : Real.sqrt (δ ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + t * I‖ :=
        Complex.sqrt_sq_add_sq_le_norm_add_mul_I hδ (min_le_left _ _)
      have hn2 : Real.sqrt (δ ^ 2 + t ^ 2) ≤ ‖(c : ℂ) + t * I - 1‖ := by
        rw [Complex.ofReal_add_mul_I_sub_one c t]
        exact Complex.sqrt_sq_add_sq_le_norm_add_mul_I hδ (min_le_right _ _)
      have hden : δ ^ 2 + t ^ 2 ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I - 1‖ := by
        calc δ ^ 2 + t ^ 2
            = Real.sqrt (δ ^ 2 + t ^ 2) * Real.sqrt (δ ^ 2 + t ^ 2) :=
              (Real.mul_self_sqrt (by positivity)).symm
          _ ≤ ‖(c : ℂ) + t * I‖ * ‖(c : ℂ) + t * I - 1‖ :=
              mul_le_mul hn1 hn2 (Real.sqrt_nonneg _) (norm_nonneg _)
      rw [perronRieszKernel_def, norm_div, norm_mul, hnum]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hx c) hpos hden

/-- Change of the Perron–Riesz kernel in the ratio, to the left of the pole at one: for `0 < z`,
`0 ≤ η` and `0 < σ < 1`,
`‖perronRieszKernel (z * (1 + η)) σ t - perronRieszKernel z σ t‖ ≤ η z ^ σ / |σ + i t - 1|`. -/
theorem norm_perronRieszKernel_mul_one_add_sub_le {z η σ : ℝ} (hz : 0 < z) (hη : 0 ≤ η)
    (hσ : 0 < σ) (hσ₁ : σ < 1) (t : ℝ) :
    ‖perronRieszKernel (z * (1 + η)) σ t - perronRieszKernel z σ t‖ ≤
      η * z ^ σ / ‖(σ : ℂ) + t * I - 1‖ := by
  rcases hη.eq_or_lt with rfl | hη
  · simp
  let s : ℂ := σ + t * I
  have hs : s.re = σ := by simp [s]
  have hs₀ : ‖s‖ ≠ 0 := norm_ne_zero_iff.mpr (ofReal_add_mul_I_ne_zero hσ.ne' t)
  have hbase : 0 < z * η := mul_pos hz hη
  have hM := norm_ofReal_add_one_cpow_neg_sub_le (w := -s)
    (y := η⁻¹) (by simp [hs]; linarith) (inv_pos.mpr hη)
  have hscale : ((z * (1 + η) : ℝ) : ℂ) ^ s - (z : ℂ) ^ s =
      ((z * η : ℝ) : ℂ) ^ s * (((η⁻¹ : ℝ) : ℂ) + 1) ^ s -
        ((z * η : ℝ) : ℂ) ^ s * ((η⁻¹ : ℝ) : ℂ) ^ s := by
    have h₁ : z * η * (η⁻¹ + 1) = z * (1 + η) := by field_simp
    have h₂ : z * η * η⁻¹ = z := by simp [hη.ne']
    congr 1
    · rw [← h₁, ofReal_mul, ofReal_mul_cpow hbase.le, ofReal_add, ofReal_one]
    · conv_lhs => rw [← h₂, ofReal_mul, ofReal_mul_cpow hbase.le]
  rw [perronRieszKernel_def, perronRieszKernel_def, ← sub_div, hscale, ← mul_sub,
    norm_div, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hbase, hs]
  have hM' : ‖(((η⁻¹ : ℝ) : ℂ) + 1) ^ s - ((η⁻¹ : ℝ) : ℂ) ^ s‖ ≤
      ‖s‖ * (η⁻¹) ^ (σ - 1) := by simpa only [neg_neg, norm_neg, neg_re, hs] using hM
  -- The exponents of `η` combine to `η ^ σ * η ^ (1 - σ) = η`.
  have hexp : η ^ σ * (η⁻¹) ^ (σ - 1) = η := by
    rw [Real.inv_rpow hη.le, ← div_eq_mul_inv, ← Real.rpow_sub hη, sub_sub_cancel, Real.rpow_one]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM' (by positivity))
    (by positivity)).trans_eq ?_
  calc
    _ = z ^ σ * (η ^ σ * (η⁻¹) ^ (σ - 1)) * ‖s‖ / (‖s - 1‖ * ‖s‖) := by
      rw [Real.mul_rpow hz.le hη.le]; ring
    _ = _ := by rw [hexp, mul_div_mul_right _ _ hs₀]; ring

/-- The Perron–Riesz kernel is continuous in the height `t` on any pole-free line `c ≠ 0, c ≠ 1`. -/
theorem continuous_perronRieszKernel (x : ℝ) {c : ℝ} (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    Continuous (perronRieszKernel x c) := by
  rcases eq_or_ne x 0 with rfl | hx
  · have : perronRieszKernel 0 c = 0 := funext fun t ↦ perronRieszKernel_zero c t
    rw [this]
    exact continuous_const
  · have hsub : perronRieszKernel x c =
        fun t : ℝ ↦ (x : ℂ) * perronIntegrand x (c - 1) t - perronIntegrand x c t :=
      funext fun t ↦ perronRieszKernel_eq_sub x c t (Complex.ofReal_add_mul_I_ne_zero hc0 t)
        (fun h ↦ Complex.ofReal_add_mul_I_sub_one_ne_zero hc1 t (sub_eq_zero.mpr h))
    rw [hsub]
    exact (continuous_const.mul (continuous_perronIntegrand hx (sub_ne_zero.mpr hc1))).sub
      (continuous_perronIntegrand hx hc0)

/-- The Perron–Riesz kernel `t ↦ perronRieszKernel x c t` is integrable over `ℝ` for `0 ≤ x` on
any pole-free line `c ≠ 0, c ≠ 1`. -/
theorem integrable_perronRieszKernel {x c : ℝ} (hx : 0 ≤ x) (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    Integrable (perronRieszKernel x c) := by
  have hc1' : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have hint := (TauCeti.integrable_and_integral_norm_cpow_div_ascPochhammer_le 1 le_rfl
    (c := c - 1) hx (abs_pos.mpr hc1') (abs_pos.mpr hc0) le_rfl (by simp)
    (by intro k hk hk1; omega)).1.const_mul (x : ℂ)
  refine hint.congr (.of_forall fun t ↦ ?_)
  rw [perronRieszKernel_eq_mul_shifted x c t]
  simp [ascPochhammer_succ_eval]

/-- **Evaluation of the Perron–Riesz kernel**: for `0 ≤ x` and `1 < c`,
`((2 * π)⁻¹) * ∫ t : ℝ, perronRieszKernel x c t = if 1 ≤ x then x - 1 else 0`. -/
theorem inv_mul_integral_perronRieszKernel {x c : ℝ} (hx : 0 ≤ x) (hc : 1 < c) :
    ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, perronRieszKernel x c t =
      if 1 ≤ x then (x : ℂ) - 1 else 0 := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · have hshift : (fun t : ℝ ↦ perronRieszKernel x c t) = fun t : ℝ ↦
        (x : ℂ) * ((x : ℂ) ^ (((c - 1 : ℝ) : ℂ) + t * I) /
          ((((c - 1 : ℝ) : ℂ) + t * I) * ((((c - 1 : ℝ) : ℂ) + t * I) + 1))) :=
      funext fun t ↦ perronRieszKernel_eq_mul_shifted x c t
    have hint := integral_cpow_div_ascPochhammer 1 le_rfl (sub_pos.mpr hc) hxpos.le
    simp only [ite_eq_right hxpos.ne', ascPochhammer_succ_eval, ascPochhammer_one,
      Polynomial.eval_X, Nat.cast_one, pow_one, Nat.factorial_one, div_one] at hint
    rw [hshift, integral_const_mul, hint]
    have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hcancel : ((2 * π : ℝ) : ℂ)⁻¹ * (x : ℂ) *
        (((2 * π : ℝ) : ℂ) * ((max (1 - x⁻¹) 0 : ℝ) : ℂ)) =
        (x : ℂ) * ((max (1 - x⁻¹) 0 : ℝ) : ℂ) := by
      field_simp
    rw [← mul_assoc, hcancel]
    by_cases hx1 : 1 ≤ x
    · have hnn : 0 ≤ 1 - x⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hx1)
      have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
      simp only [hx1, ↓reduceIte, max_eq_left hnn, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_inv]
      field_simp
    · have hle : 1 - x⁻¹ ≤ 0 := sub_nonpos.mpr ((one_le_inv₀ hxpos).mpr (not_le.mp hx1).le)
      simp [hx1, max_eq_right hle]

/-- The order-`j` Perron kernel at ratio `x` on the line `s = c + it`:
`x ^ s` divided by the falling factorial `s * (s - 1) * ... * (s - j)`. -/
noncomputable def iteratedPerronKernel (j : ℕ) (x c t : ℝ) : ℂ :=
  (x : ℂ) ^ ((c : ℂ) + t * I) / (descPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)

/-- Defining equation of `TauCeti.iteratedPerronKernel`. -/
theorem iteratedPerronKernel_def (j : ℕ) (x c t : ℝ) :
    iteratedPerronKernel j x c t =
      (x : ℂ) ^ ((c : ℂ) + t * I) / (descPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) :=
  (rfl)

/-- At ratio zero, the iterated Perron kernel vanishes at every order. -/
@[simp] theorem iteratedPerronKernel_zero (j : ℕ) (c t : ℝ) : iteratedPerronKernel j 0 c t = 0 := by
  by_cases hs : (c : ℂ) + t * I = 0
  · rw [iteratedPerronKernel_def, hs, descPochhammer_eval_zero]
    simp
  · rw [iteratedPerronKernel_def, Complex.ofReal_zero, Complex.zero_cpow hs, zero_div]

/-- At ratio one, the iterated Perron kernel is the reciprocal of its falling factorial. -/
@[simp] theorem iteratedPerronKernel_one (j : ℕ) (c t : ℝ) :
    iteratedPerronKernel j 1 c t =
      ((descPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I))⁻¹ := by
  rw [iteratedPerronKernel_def, Complex.ofReal_one, Complex.one_cpow, one_div]

/-- The order-one iterated kernel is the first Perron–Riesz kernel. -/
@[simp] theorem iteratedPerronKernel_order_one (x c : ℝ) :
    iteratedPerronKernel 1 x c = perronRieszKernel x c := by
  funext t
  rw [iteratedPerronKernel_def, perronRieszKernel_def]
  rw [descPochhammer_succ_eval, descPochhammer_one, Polynomial.eval_X, Nat.cast_one]

/-- The next iterated Perron kernel is a shifted difference divided by the new order.
Only the two endpoint abscissae need to be excluded for this identity. -/
theorem iteratedPerronKernel_succ (j : ℕ) (x : ℝ) {c : ℝ}
    (hc0 : c ≠ 0) (hcj : c ≠ (j : ℝ) + 1) :
    iteratedPerronKernel (j + 1) x c =
      fun t ↦ ((j : ℂ) + 1)⁻¹ *
        ((x : ℂ) * iteratedPerronKernel j x (c - 1) t - iteratedPerronKernel j x c t) := by
  funext t
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  let s : ℂ := (c : ℂ) + t * I
  have h0 : s ≠ 0 := Complex.ofReal_add_mul_I_ne_zero hc0 t
  have hj : s - ((j : ℂ) + 1) ≠ 0 := fun h ↦
    hcj (by simpa [s] using congrArg Complex.re (sub_eq_zero.mp h))
  have hn : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
  have hshift : (x : ℂ) * iteratedPerronKernel j x (c - 1) t =
      (x : ℂ) ^ s / (descPochhammer ℂ (j + 1)).eval (s - 1) := by
    rw [iteratedPerronKernel_def, mul_div_assoc', ← Complex.ofReal_add_mul_I_sub_one,
      Complex.mul_cpow_sub_one (Complex.ofReal_ne_zero.mpr hx)]
  let d := (descPochhammer ℂ (j + 1 + 1)).eval s
  have hleft : (descPochhammer ℂ (j + 1)).eval (s - 1) = d / s := by
    apply (eq_div_iff h0).mpr
    simpa only [sub_add_cancel, mul_comm, d] using
      (descPochhammer_succ_eval_add_one (j + 1) (s - 1)).symm
  have hright : (descPochhammer ℂ (j + 1)).eval s = d / (s - ((j : ℂ) + 1)) := by
    rw [eq_div_iff hj]
    simpa only [d, Nat.cast_add, Nat.cast_one] using (descPochhammer_succ_eval (j + 1) s).symm
  rw [hshift, iteratedPerronKernel_def, iteratedPerronKernel_def, hleft, hright]
  simp only [s, div_div_eq_mul_div, ← sub_div, ← mul_sub, sub_sub_cancel]
  rw [← mul_div_assoc, mul_left_comm, inv_mul_cancel₀ hn, mul_one]

/-- At a nonnegative ratio, the iterated Perron kernel of order `j ≥ 1` is integrable
on every line whose abscissa avoids the integers from `0` to `j`. -/
theorem integrable_iteratedPerronKernel {j : ℕ} (hj : 1 ≤ j) {x c : ℝ} (hx : 0 ≤ x)
    (hc : ∀ k : ℕ, k ≤ j → c ≠ k) : Integrable (iteratedPerronKernel j x c) := by
  induction j, hj using Nat.le_induction generalizing c with
  | base =>
    rw [iteratedPerronKernel_order_one]
    exact integrable_perronRieszKernel hx (by simpa using hc 0 (by decide))
      (by simpa using hc 1 le_rfl)
  | succ j _ ih =>
    have hshift : Integrable (iteratedPerronKernel j x (c - 1)) :=
      ih fun k hk h ↦ hc (k + 1) (Nat.succ_le_succ hk) (by push_cast; linarith)
    have hbase : Integrable (iteratedPerronKernel j x c) :=
      ih fun k hk ↦ hc k (Nat.le_succ_of_le hk)
    rw [iteratedPerronKernel_succ j x (by simpa using hc 0 (Nat.zero_le _))
      (by simpa using hc (j + 1) le_rfl)]
    exact ((hshift.const_mul (x : ℂ)).sub hbase).const_mul _

/-- For `1 ≤ j` on a line `j < c`, the normalized integral of the order-`j` Perron
kernel at a nonnegative ratio is `(x - 1)^j / j!` for `1 ≤ x` and zero otherwise.
This is the kernel evaluation in Kedlaya, *Notes on analytic number theory*, §1.6, Exercise 6. -/
theorem inv_mul_integral_iteratedPerronKernel {j : ℕ} (hj : 1 ≤ j) {x c : ℝ}
    (hx : 0 ≤ x) (hc : (j : ℝ) < c) :
    ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, iteratedPerronKernel j x c t =
      if 1 ≤ x then ((x : ℂ) - 1) ^ j / (j.factorial : ℂ) else 0 := by
  induction j, hj using Nat.le_induction generalizing c with
  | base => simpa using inv_mul_integral_perronRieszKernel hx (by simpa using hc)
  | succ j hj ih =>
    have hc' : (j : ℝ) + 1 < c := by exact_mod_cast hc
    have hshift : (j : ℝ) < c - 1 := by linarith
    have hbase : (j : ℝ) < c := by linarith
    have hInt {d : ℝ} (hd : (j : ℝ) < d) : Integrable (iteratedPerronKernel j x d) :=
      integrable_iteratedPerronKernel hj hx fun k hk ↦ ne_of_gt
        ((Nat.cast_le.mpr hk).trans_lt hd)
    have hc0 : 0 < c := (Nat.cast_nonneg j).trans_lt hbase
    rw [iteratedPerronKernel_succ j x hc0.ne' hc'.ne', integral_const_mul,
      integral_sub ((hInt hshift).const_mul (x : ℂ)) (hInt hbase), integral_const_mul]
    calc
      _ = ((j : ℂ) + 1)⁻¹ *
          ((x : ℂ) * (((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, iteratedPerronKernel j x (c - 1) t) -
            ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, iteratedPerronKernel j x c t) := by ring
      _ = _ := by
        rw [ih hshift, ih hbase]
        split_ifs
        · rw [pow_succ, Nat.factorial_succ]
          push_cast
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
        · simp

/-- Collecting the `n`-th `L`-series term into `TauCeti.perronRieszKernel`. -/
theorem term_mul_perronRieszKernel (y c : ℝ) (a : ℕ → ℂ) (n : ℕ) (t : ℝ) :
    LSeries.term a ((c : ℂ) + t * I) n * perronRieszKernel y c t =
      a n * perronRieszKernel (y / n) c t := by
  rcases eq_or_ne n 0 with rfl | hn
  · by_cases h0 : (c : ℂ) + t * I = 0 <;> simp [perronRieszKernel_def, h0]
  · rw [LSeries.term_of_ne_zero hn, perronRieszKernel_def, perronRieszKernel_def,
      Complex.ofReal_div, div_ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    ring

/-- The termwise lower integrals of `‖term a (s + i t) n * K t‖` have finite total sum for an
integrable kernel `K`, where the `L`-series converges absolutely at `s`. This is the `L¹`
hypothesis of `MeasureTheory.integral_tsum`. -/
private theorem lintegral_norm_term_mul_ne_top {a : ℕ → ℂ} {s : ℂ} {K : ℝ → ℂ}
    (hK : Integrable K) (h : LSeriesSummable a s) :
    ∑' n : ℕ, ∫⁻ t : ℝ, ‖LSeries.term a (s + t * I) n * K t‖ₑ ≠ ⊤ := by
  set I0 : ENNReal := ∫⁻ t : ℝ, ‖K t‖ₑ
  have hI0 : I0 < ⊤ := hK.hasFiniteIntegral
  have hstep : ∀ n : ℕ, ∫⁻ t : ℝ, ‖LSeries.term a (s + t * I) n * K t‖ₑ ≤
      ‖LSeries.term a s n‖ₑ * I0 := by
    intro n
    have hle : ∀ t : ℝ, ‖LSeries.term a (s + t * I) n * K t‖ₑ ≤
        ‖LSeries.term a s n‖ₑ * ‖K t‖ₑ := fun t ↦ by
      rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm]
      refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) (by positivity)
      exact LSeries.norm_term_le_of_re_le_re a (by simp) n
    calc ∫⁻ t : ℝ, ‖LSeries.term a (s + t * I) n * K t‖ₑ
        ≤ ∫⁻ t : ℝ, ‖LSeries.term a s n‖ₑ * ‖K t‖ₑ := lintegral_mono hle
      _ = ‖LSeries.term a s n‖ₑ * I0 :=
          lintegral_const_mul'' _ hK.aestronglyMeasurable.eNorm
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ hI0
  have hfin : ∑' n : ℕ, ‖LSeries.term a s n‖ₑ =
      ENNReal.ofReal (∑' n : ℕ, ‖LSeries.term a s n‖) := by
    simp_rw [← ofReal_norm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) h.norm).symm
  rw [hfin]
  exact ENNReal.ofReal_lt_top

/-- Against an integrable kernel `K`, a Dirichlet series along the vertical line `s + i t` gives
an integrable function of the height `t`. No summability hypothesis is needed: when
`LSeriesSummable a s` fails, `LSeries a` vanishes along the whole line. -/
theorem integrable_LSeries_mul_of_integrable (a : ℕ → ℂ) (s : ℂ) {K : ℝ → ℂ}
    (hK : Integrable K) :
    Integrable fun t : ℝ ↦ LSeries a (s + t * I) * K t := by
  by_cases h : LSeriesSummable a s
  · exact hK.bdd_mul (TauCeti.LSeries.continuous_vertical a s).aestronglyMeasurable
      (.of_forall fun t ↦ h.norm_LSeries_le (by simp))
  · have hzero : (fun t : ℝ ↦ LSeries a (s + t * I) * K t) = 0 := by
      ext t
      have hz : LSeries a (s + t * I) = 0 :=
        LSeries.eq_zero_of_not_LSeriesSummable _ _ fun hs ↦
          h ((LSeriesSummable_iff_of_re_eq_re (by simp)).mp hs)
      simp [hz]
    rw [hzero]
    exact integrable_zero ℝ ℂ volume

/-- **Termwise integration along a vertical line**: if `LSeriesSummable a s` and `K` is
integrable, then integrating `LSeries a (s + i t) * K t` over the height `t` is the same as
integrating term by term. -/
theorem integral_LSeries_mul_eq_tsum_integral {a : ℕ → ℂ} {s : ℂ} {K : ℝ → ℂ}
    (hK : Integrable K) (h : LSeriesSummable a s) :
    ∫ t : ℝ, LSeries a (s + t * I) * K t =
      ∑' n : ℕ, ∫ t : ℝ, LSeries.term a (s + t * I) n * K t := by
  have htsum : ∀ t : ℝ, LSeries a (s + t * I) * K t =
      ∑' n : ℕ, LSeries.term a (s + t * I) n * K t :=
    fun t ↦ tsum_mul_right.symm
  simp_rw [htsum]
  exact MeasureTheory.integral_tsum (fun n ↦
    (TauCeti.LSeries.continuous_term_vertical a s n).aestronglyMeasurable.mul
      hK.aestronglyMeasurable) (lintegral_norm_term_mul_ne_top hK h)

/-- **Integrability in Perron–Riesz inversion**: for `0 ≤ y` on any pole-free line `c ≠ 0, c ≠ 1`,
`t ↦ LSeries a (c + i t) * perronRieszKernel y c t` is integrable on `ℝ` (when `LSeriesSummable`
fails at `c`, `LSeries` vanishes along the line so the integrand is zero). -/
theorem integrable_LSeries_mul_perronRieszKernel (a : ℕ → ℂ) {y c : ℝ} (hy : 0 ≤ y)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) :
    Integrable fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I) * perronRieszKernel y c t :=
  integrable_LSeries_mul_of_integrable a (c : ℂ) (integrable_perronRieszKernel hy hc0 hc1)

/-- **Perron–Riesz inversion formula**: for `1 < c`, `0 ≤ y`, and
`LSeriesSummable a (c : ℂ)`,
`((2 * π)⁻¹) * ∫ t : ℝ, LSeries a (c + i t) * perronRieszKernel y c t = TauCeti.rieszSum a y`. -/
theorem inv_mul_integral_LSeries_mul_perronRieszKernel_eq_rieszSum {a : ℕ → ℂ} {y c : ℝ}
    (hy : 0 ≤ y) (hc : 1 < c) (h : LSeriesSummable a (c : ℂ)) :
    ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * perronRieszKernel y c t =
      rieszSum a y := by
  rw [integral_LSeries_mul_eq_tsum_integral
    (integrable_perronRieszKernel hy (by linarith) (by linarith)) h, ← tsum_mul_left]
  have hterm : ∀ n : ℕ, ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, LSeries.term a ((c : ℂ) + t * I) n * perronRieszKernel y c t =
      if 1 ≤ n ∧ (n : ℝ) ≤ y then a n * ((y : ℂ) / n - 1) else 0 := by
    intro n
    simp_rw [term_mul_perronRieszKernel y c a n]
    rw [integral_const_mul, mul_left_comm,
      inv_mul_integral_perronRieszKernel (div_nonneg hy (Nat.cast_nonneg n)) hc]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      simp only [hn1, true_and, one_le_div hnpos]
      split_ifs <;> simp [Complex.ofReal_div]
  simp_rw [hterm]
  exact tsum_ite_mul_div_sub_one_eq_rieszSum a y

/-! ### Landau's iterated Perron identity -/

/-- For `0 ≤ x`, `1 ≤ j` and `s + j ≠ 0`, the kernel `x ^ (s + j) / (s (s + 1) ⋯ (s + j))` of
Landau's identity is `x ^ j` times the kernel `x ^ s / (s (s + 1) ⋯ (s + j))` of
`TauCeti.integral_cpow_div_ascPochhammer`. -/
private theorem cpow_add_natCast_div_ascPochhammer {j : ℕ} (hj : 1 ≤ j) {x : ℝ} (hx : 0 ≤ x)
    {s : ℂ} (hs : s + j ≠ 0) :
    (x : ℂ) ^ (s + j) / (ascPochhammer ℂ (j + 1)).eval s =
      (x : ℂ) ^ j * ((x : ℂ) ^ s / (ascPochhammer ℂ (j + 1)).eval s) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [Complex.zero_cpow hs, zero_pow (Nat.one_le_iff_ne_zero.mp hj)]
  · rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.cpow_natCast]
    ring

/-- The kernel `x ^ (s + j) / (s (s + 1) ⋯ (s + j))` of Landau's identity on the line
`s = c + i t` is the order-`j` kernel `TauCeti.iteratedPerronKernel` on the shifted line
`Re s = c + j`. -/
private theorem cpow_add_natCast_div_ascPochhammer_eq_iteratedPerronKernel (j : ℕ) (x c t : ℝ) :
    (x : ℂ) ^ ((c : ℂ) + t * I + j) / (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) =
      iteratedPerronKernel j x (c + j) t := by
  have hline : (((c + j : ℝ) : ℂ) + t * I) = (c : ℂ) + t * I + j := by push_cast; ring
  rw [iteratedPerronKernel_def, hline, descPochhammer_eval_eq_ascPochhammer]
  congr 2
  push_cast
  ring

/-- For `1 ≤ j` and `0 ≤ x`, the kernel `x ^ (s + j) / (s (s + 1) ⋯ (s + j))` of Landau's
identity is integrable along every line `Re s = c` avoiding its poles `0, -1, …, -j`. -/
private theorem integrable_cpow_add_natCast_div_ascPochhammer {j : ℕ} (hj : 1 ≤ j) {x c : ℝ}
    (hx : 0 ≤ x) (hc : ∀ k : ℕ, k ≤ j → c ≠ -k) :
    Integrable fun t : ℝ ↦
      (x : ℂ) ^ ((c : ℂ) + t * I + j) / (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I) := by
  simp_rw [cpow_add_natCast_div_ascPochhammer_eq_iteratedPerronKernel]
  refine integrable_iteratedPerronKernel hj hx fun k hk h ↦ ?_
  exact hc (j - k) (Nat.sub_le j k) (by rw [Nat.cast_sub hk]; linarith)

/-- **Absolute convergence in Landau's iterated Perron identity**: for `1 ≤ j` and `0 ≤ x`, on
every line `Re s = c` avoiding the poles `0, -1, …, -j`, the function
`t ↦ LSeries a s * x ^ (s + j) / (s (s + 1) ⋯ (s + j))` with `s = c + i t` is integrable on `ℝ`
(when `LSeriesSummable` fails at `c`, `LSeries` vanishes along the line so the integrand is
zero). -/
theorem integrable_LSeries_mul_cpow_add_div_ascPochhammer (a : ℕ → ℂ) {j : ℕ} (hj : 1 ≤ j)
    {x c : ℝ} (hx : 0 ≤ x) (hc : ∀ k : ℕ, k ≤ j → c ≠ -k) :
    Integrable fun t : ℝ ↦ LSeries a ((c : ℂ) + t * I) *
      ((x : ℂ) ^ ((c : ℂ) + t * I + j) / (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) :=
  integrable_LSeries_mul_of_integrable a (c : ℂ)
    (integrable_cpow_add_natCast_div_ascPochhammer hj hx hc)

/-- The `n`-th term of Landau's identity: for `1 ≤ j`, `0 ≤ x` and `0 < c`, the normalized
integral of `LSeries.term a s n * x ^ (s + j) / (s (s + 1) ⋯ (s + j))` along `Re s = c` is
`max (x - n) 0 ^ j / j! * a n` for `n ≥ 1`, and `0` for `n = 0`. -/
private theorem inv_mul_integral_term_mul_cpow_add_div_ascPochhammer (a : ℕ → ℂ) {j : ℕ}
    (hj : 1 ≤ j) {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (n : ℕ) :
    ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, LSeries.term a ((c : ℂ) + t * I) n *
      ((x : ℂ) ^ ((c : ℂ) + t * I + j) / (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) =
      if n = 0 then 0 else ((max (x - n) 0 ^ j / j.factorial : ℝ) : ℂ) * a n := by
  have hπ : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hcj : 0 < c + j := by positivity
  have hsj (t : ℝ) : (c : ℂ) + t * I + j ≠ 0 := ne_zero_of_re_pos (by simpa using hcj)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [hn, Complex.zero_cpow (hsj _), zero_pow (Nat.one_le_iff_ne_zero.mp hj)]
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  -- Collect `n ^ (-s)` into the ratio `x / n`, leaving the kernel of
  -- `TauCeti.integral_cpow_div_ascPochhammer`.
  have hcollect (t : ℝ) : LSeries.term a ((c : ℂ) + t * I) n *
      ((x : ℂ) ^ ((c : ℂ) + t * I + j) / (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) =
      a n * (x : ℂ) ^ j * (((x / n : ℝ) : ℂ) ^ ((c : ℂ) + t * I) /
        (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) := by
    rw [LSeries.term_of_ne_zero hn, cpow_add_natCast_div_ascPochhammer hj hx (hsj t),
      Complex.ofReal_div, div_ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast]
    ring
  simp_rw [hcollect]
  rw [integral_const_mul, integral_cpow_div_ascPochhammer j hj hc (div_pos hxpos hnpos).le,
    ite_eq_right (div_pos hxpos hnpos).ne', ite_eq_right hn]
  have hmax : x * max (1 - (x / n)⁻¹) 0 = max (x - n) 0 := by
    rw [inv_div, mul_max_of_nonneg _ _ hxpos.le, mul_zero, mul_sub, mul_one,
      mul_div_cancel₀ _ hxpos.ne']
  have hpow : (x : ℂ) ^ j * ((max (1 - (x / n)⁻¹) 0 ^ j / j.factorial : ℝ) : ℂ) =
      ((max (x - n) 0 ^ j / j.factorial : ℝ) : ℂ) := by
    rw [← hmax, mul_pow]
    push_cast
    ring
  rw [← hpow]
  field_simp

/-- **Landau's iterated Perron identity**: for `1 ≤ j`, `0 ≤ x`, `0 < c` and
`LSeriesSummable a (c : ℂ)`,
`(1 / 2πi) ∫_{(c)} LSeries a s * x ^ (s + j) / (s (s + 1) ⋯ (s + j)) ds` is the `j`-fold
iterated integral `TauCeti.iteratedPerronSum a j x` of the partial sums of `a`, which is
`(1 / j!) ∑_{n ≤ x} a n (x - n) ^ j` by `TauCeti.iteratedPerronSum_eq_weighted_sum`. The integral
converges absolutely by `TauCeti.integrable_LSeries_mul_cpow_add_div_ascPochhammer`. -/
theorem inv_mul_integral_LSeries_mul_cpow_add_div_ascPochhammer_eq_iteratedPerronSum
    {a : ℕ → ℂ} {j : ℕ} (hj : 1 ≤ j) {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c)
    (h : LSeriesSummable a (c : ℂ)) :
    ((2 * π : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) *
      ((x : ℂ) ^ ((c : ℂ) + t * I + j) / (ascPochhammer ℂ (j + 1)).eval ((c : ℂ) + t * I)) =
      iteratedPerronSum a j x := by
  have hK := integrable_cpow_add_natCast_div_ascPochhammer hj hx (c := c) fun k _ ↦ by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  simp_rw [integral_LSeries_mul_eq_tsum_integral hK h, ← tsum_mul_left,
    inv_mul_integral_term_mul_cpow_add_div_ascPochhammer a hj hx hc,
    iteratedPerronSum_eq_weighted_sum]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.mp hn
    have hnx' : (n : ℝ) ≤ x := (Nat.le_floor_iff hx).mp hnx
    rw [ite_eq_right (Nat.one_le_iff_ne_zero.mp hn1), max_eq_left (sub_nonneg.mpr hnx'),
      Complex.real_smul]
  · intro n hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hxn : x < n := by
        by_contra hle
        exact hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0,
          Nat.le_floor (not_lt.mp hle)⟩)
      rw [ite_eq_right hn0, max_eq_right (sub_nonpos.mpr hxn.le),
        zero_pow (Nat.one_le_iff_ne_zero.mp hj)]
      simp

end TauCeti
