/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Periodized powers of the sinc function

For a real exponent `r` and `t ∈ ℝ` this file studies the periodic sum
`H_r(t) = ∑_{m ∈ ℤ} |sinc (π (t + m))| ^ r` (`TauCeti.sincPeriodicSum`) and its infimum
`C_r = inf_{0 ≤ t ≤ 1} H_r(t)` over a period (`TauCeti.sincLower`). These weights appear when
functions on the torus `ℝ / ℤ` are compared with functions on `ℝ` that are constant on the cells
of a lattice: the Fourier transform of the indicator of `[0, 1]` has modulus `|sinc (π ξ)|`, and
summing its `r`-th power over the translates `ξ = t + m` gives `H_r(t)`.

## Main results

* `Real.fourierCoeffOn_exp`: the Fourier coefficients on `[0, 1]` of `s ↦ exp (2π i t s)` are
  `exp (π i (t - m)) sinc (π (t - m))`.
* `Real.hasSum_sinc_pi_mul_add_intCast_sq`: Parseval's identity for this function gives
  `∑_{m ∈ ℤ} sinc (π (t + m)) ^ 2 = 1`, that is, `H₂ = 1` (`TauCeti.sincPeriodicSum_two`).
* `Real.summable_abs_sinc_pi_mul_add_intCast_rpow`: the series defining `H_r(t)` converges for
  every `r > 1`.
* `TauCeti.two_div_pi_rpow_le_sincPeriodicSum`, `TauCeti.sincPeriodicSum_le_one`: for `r > 1` the
  term with `|t + m| ≤ 1 / 2` gives `(2 / π) ^ r ≤ H_r(t)` by Jordan's inequality
  (`Real.two_div_pi_le_sinc`), and for `r ≥ 2` the bound `|sinc| ≤ 1` gives `H_r(t) ≤ H₂(t) = 1`.
* `TauCeti.sincPeriodicSum_zero`: `H_r(0) = 1` for every `r ≠ 0`, since `sinc` vanishes at the
  nonzero multiples of `π`.
* `TauCeti.two_div_pi_rpow_le_sincLower`, `TauCeti.sincLower_le_one`: hence
  `(2 / π) ^ r ≤ C_r ≤ 1` for every `r > 1`, so `C_r > 0` (`TauCeti.sincLower_pos`), and
  `C₂ = 1` (`TauCeti.sincLower_two`).
* `TauCeti.sincPeriodicSum_periodic`, `TauCeti.sincPeriodicSum_neg`: `H_r` is `1`-periodic and
  even, so `C_r` is also the infimum of `H_r` over all of `ℝ` (`TauCeti.sincLower_eq_iInf`).
* `TauCeti.sincPeriodicSum_one_half`: at the half period,
  `H_r(1 / 2) = 2 (2 / π) ^ r ∑_{n ≥ 0} (2 n + 1) ^ (-r)`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Chapter 2, on Fourier type and the passage between `ℝᵈ` and the torus.
-/

public section

open Complex Real Set Filter Function
open scoped Real

namespace Real

/-- The integral of `x ↦ exp (2 θ i x)` over `[0, 1]` is `exp (θ i) sinc θ`. -/
theorem integral_exp_two_mul_mul_I (θ : ℝ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * θ * I * x) = Complex.exp (θ * I) * sinc θ := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp
  have hc : (2 * θ * I : ℂ) ≠ 0 := by simp [hθ]
  rw [integral_exp_mul_complex hc, sinc_of_ne_zero hθ]
  have h2 : Complex.exp (2 * θ * I * 1) = Complex.exp (θ * I) * Complex.exp (θ * I) := by
    rw [← Complex.exp_add]; ring_nf
  have hneg : Complex.exp (θ * I) * Complex.exp (-θ * I) = 1 := by
    rw [← Complex.exp_add]; simp
  rw [Complex.ofReal_one, Complex.ofReal_zero, h2, Complex.ofReal_div, Complex.ofReal_sin,
    Complex.sin, mul_zero, Complex.exp_zero]
  have hθ' : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ
  field_simp
  simp only [neg_mul] at hneg ⊢
  linear_combination hneg +
    (Complex.exp (θ * I) ^ 2 - Complex.exp (θ * I) * Complex.exp (-(θ * I))) * I_sq

/-- The Fourier coefficients on `[0, 1]` of `s ↦ exp (2π i t s)`: the `m`-th one is
`exp (π i (t - m)) sinc (π (t - m))`. -/
theorem fourierCoeffOn_exp (t : ℝ) (m : ℤ) :
    AddCircle.fourierCoeffOn zero_lt_one (fun s : ℝ ↦ Complex.exp (2 * π * I * t * s)) m =
      Complex.exp (π * (t - m) * I) * sinc (π * (t - m)) := by
  rw [AddCircle.fourierCoeffOn_eq_integral,
    show (π : ℂ) * (t - m) = ((π * (t - m) : ℝ) : ℂ) by push_cast; ring,
    ← integral_exp_two_mul_mul_I]
  simp only [sub_zero, div_one, one_smul, AddCircle.fourier_coe_apply, smul_eq_mul,
    ← Complex.exp_add]
  congr 1
  ext x
  congr 1
  push_cast
  ring

/-- **Parseval's identity** for `s ↦ exp (2π i t s)` on `[0, 1]`:
`∑_{m ∈ ℤ} sinc (π (t + m)) ^ 2 = 1`. -/
theorem hasSum_sinc_pi_mul_add_intCast_sq (t : ℝ) :
    HasSum (fun m : ℤ ↦ sinc (π * (t + m)) ^ 2) 1 := by
  have hnorm (s : ℝ) : ‖Complex.exp (2 * π * I * t * s)‖ = 1 := by
    simp [Complex.norm_exp]
  have hL2 : MeasureTheory.MemLp (fun s : ℝ ↦ Complex.exp (2 * π * I * t * s)) 2
      (MeasureTheory.volume.restrict (Ioc 0 1)) :=
    .of_bound (by fun_prop : Continuous fun s : ℝ ↦
      Complex.exp (2 * π * I * t * s)).aestronglyMeasurable 1 (.of_forall fun s ↦ (hnorm s).le)
  have h := AddCircle.hasSum_sq_fourierCoeffOn zero_lt_one hL2
  simp only [fourierCoeffOn_exp, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm, one_pow,
    sub_zero, inv_one, intervalIntegral.integral_const, smul_eq_mul, mul_one] at h
  rw [← (Equiv.neg ℤ).hasSum_iff]
  convert h using 2 with m
  simp [sub_eq_add_neg, Complex.norm_exp]

/-- For `r > 1` the series `∑_{m ∈ ℤ} |sinc (π (t + m))| ^ r` converges, since its terms are
bounded by `|m + t| ^ (-r)` away from the at most one index with `m + t = 0`. -/
theorem summable_abs_sinc_pi_mul_add_intCast_rpow {r : ℝ} (hr : 1 < r) (t : ℝ) :
    Summable fun m : ℤ ↦ |sinc (π * (t + m))| ^ r := by
  have key (m : ℤ) (hm : (m : ℝ) + t ≠ 0) :
      ‖|sinc (π * (t + m))| ^ r‖ ≤ 1 / |(m : ℝ) + t| ^ r := by
    have hx : 0 < |(m : ℝ) + t| := abs_pos.mpr hm
    have hsinc : |sinc (π * (t + m))| ≤ 1 / |(m : ℝ) + t| := by
      rw [add_comm t, sinc_of_ne_zero (mul_ne_zero pi_ne_zero hm), abs_div, abs_mul,
        abs_of_pos pi_pos, div_le_div_iff₀ (by positivity) hx]
      nlinarith [abs_sin_le_one (π * (m + t)), two_le_pi]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← one_rpow r, ← div_rpow zero_le_one hx.le]
    exact rpow_le_rpow (abs_nonneg _) hsinc (by linarith)
  refine Summable.of_norm_bounded_eventually ((summable_one_div_int_add_rpow t r).mpr hr) ?_
  refine eventually_cofinite.mpr (Set.Subsingleton.finite fun a ha b hb ↦ ?_)
  have ha' : (a : ℝ) + t = 0 := by_contra fun h ↦ ha (key a h)
  have hb' : (b : ℝ) + t = 0 := by_contra fun h ↦ hb (key b h)
  exact_mod_cast (show (a : ℝ) = b by linarith)

end Real

namespace TauCeti

/-- The periodized `r`-th power of `sinc`, `H_r(t) = ∑_{m ∈ ℤ} |sinc (π (t + m))| ^ r`. The series
converges for every `r > 1` (`Real.summable_abs_sinc_pi_mul_add_intCast_rpow`). -/
noncomputable def sincPeriodicSum (r t : ℝ) : ℝ :=
  ∑' m : ℤ, |sinc (π * (t + m))| ^ r

theorem sincPeriodicSum_def (r t : ℝ) :
    sincPeriodicSum r t = ∑' m : ℤ, |sinc (π * (t + m))| ^ r :=
  (rfl)

/-- For `r > 1` the series defining `H_r(t)` converges to it. -/
theorem hasSum_sincPeriodicSum {r : ℝ} (hr : 1 < r) (t : ℝ) :
    HasSum (fun m : ℤ ↦ |sinc (π * (t + m))| ^ r) (sincPeriodicSum r t) :=
  (summable_abs_sinc_pi_mul_add_intCast_rpow hr t).hasSum

theorem sincPeriodicSum_nonneg (r t : ℝ) : 0 ≤ sincPeriodicSum r t :=
  tsum_nonneg fun _ ↦ by positivity

/-- `H₂ = 1`: this is Parseval's identity for `s ↦ exp (2π i t s)` on `[0, 1]`. -/
@[simp]
theorem sincPeriodicSum_two (t : ℝ) : sincPeriodicSum 2 t = 1 := by
  simpa [sincPeriodicSum_def, rpow_two, sq_abs] using (hasSum_sinc_pi_mul_add_intCast_sq t).tsum_eq

/-- `H_r` has period `1`. -/
theorem sincPeriodicSum_periodic (r : ℝ) : Periodic (sincPeriodicSum r) 1 := by
  intro t
  rw [sincPeriodicSum_def, sincPeriodicSum_def,
    ← (Equiv.addRight (1 : ℤ)).tsum_eq (fun m : ℤ ↦ |sinc (π * (t + m))| ^ r)]
  congr! 4 with m
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  ring_nf

/-- `H_r` is even. -/
theorem sincPeriodicSum_neg (r t : ℝ) : sincPeriodicSum r (-t) = sincPeriodicSum r t := by
  rw [sincPeriodicSum_def, sincPeriodicSum_def,
    ← (Equiv.neg ℤ).tsum_eq (fun m : ℤ ↦ |sinc (π * (t + m))| ^ r)]
  congr! 3 with m
  simp only [Equiv.neg_apply, Int.cast_neg]
  rw [← sinc_neg]
  ring_nf

/-- For `r ≥ 2`, `H_r ≤ H₂ = 1`, since `|sinc| ≤ 1`. -/
theorem sincPeriodicSum_le_one {r : ℝ} (hr : 2 ≤ r) (t : ℝ) : sincPeriodicSum r t ≤ 1 := by
  rw [← sincPeriodicSum_two t, sincPeriodicSum_def, sincPeriodicSum_def]
  exact Summable.tsum_le_tsum
    (fun m ↦ rpow_le_rpow_of_exponent_ge' (abs_nonneg _) (abs_sinc_le_one _) zero_le_two hr)
    (summable_abs_sinc_pi_mul_add_intCast_rpow (by linarith) t)
    (summable_abs_sinc_pi_mul_add_intCast_rpow one_lt_two t)

/-- `H_r(0) = 1` for every `r ≠ 0`: the term `m = 0` is `sinc 0 = 1` and every other term
vanishes, since `sinc` is zero at the nonzero multiples of `π`. -/
theorem sincPeriodicSum_zero {r : ℝ} (hr : r ≠ 0) : sincPeriodicSum r 0 = 1 := by
  rw [sincPeriodicSum_def, tsum_eq_single 0 fun m hm ↦ ?_]
  · simp
  · rw [zero_add, sinc_of_ne_zero (mul_ne_zero pi_ne_zero (Int.cast_ne_zero.mpr hm)), mul_comm,
      Real.sin_int_mul_pi, zero_div, abs_zero, zero_rpow hr]

/-- For `r > 1`, `(2 / π) ^ r ≤ H_r(t)`: the term of the integer nearest to `-t` is at least
`(2 / π) ^ r` by Jordan's inequality. -/
theorem two_div_pi_rpow_le_sincPeriodicSum {r : ℝ} (hr : 1 < r) (t : ℝ) :
    (2 / π) ^ r ≤ sincPeriodicSum r t := by
  have hm : |t + ((-round t : ℤ) : ℝ)| ≤ 1 / 2 := by
    simpa [sub_eq_add_neg] using abs_sub_round t
  have h1 : 2 / π ≤ |sinc (π * (t + ((-round t : ℤ) : ℝ)))| := by
    refine (two_div_pi_le_sinc ?_).trans (le_abs_self _)
    rw [abs_mul, abs_of_pos pi_pos]
    nlinarith [pi_pos]
  calc (2 / π) ^ r ≤ |sinc (π * (t + ((-round t : ℤ) : ℝ)))| ^ r :=
        rpow_le_rpow (by positivity) h1 (by linarith)
    _ ≤ sincPeriodicSum r t :=
        (summable_abs_sinc_pi_mul_add_intCast_rpow hr t).le_tsum _ fun _ _ ↦ by positivity

/-- At the half period, `|sinc (π (1 / 2 + m))| = (2 / π) |2 m + 1|⁻¹`. -/
private theorem abs_sinc_pi_mul_one_half_add_intCast (m : ℤ) :
    |sinc (π * (1 / 2 + m))| = 2 / π * |2 * (m : ℝ) + 1|⁻¹ := by
  have h2m : 2 * (m : ℝ) + 1 ≠ 0 := by
    have : 2 * m + 1 ≠ 0 := by omega
    exact_mod_cast this
  rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero fun h ↦ h2m (by linarith)),
    show π * (1 / 2 + m) = π / 2 + m * π by ring, sin_add_int_mul_pi, Real.sin_pi_div_two,
    show π / 2 + m * π = π / 2 * (2 * m + 1) by ring]
  simp [abs_mul, abs_of_pos pi_pos, div_eq_mul_inv, mul_comm]

/-- The value at the half period: `H_r(1 / 2) = 2 (2 / π) ^ r ∑_{n ≥ 0} (2 n + 1) ^ (-r)`. Both
sides vanish when the series diverge, so this holds for every real `r`. -/
theorem sincPeriodicSum_one_half (r : ℝ) :
    sincPeriodicSum r (1 / 2) = 2 * (2 / π) ^ r * ∑' n : ℕ, ((2 * n + 1 : ℝ) ^ r)⁻¹ := by
  have hpos : (2 / π) ^ r ≠ 0 := (rpow_pos_of_pos (div_pos two_pos pi_pos) r).ne'
  have hterm (m : ℤ) :
      |sinc (π * (1 / 2 + m))| ^ r = (2 / π) ^ r * (|2 * (m : ℝ) + 1| ^ r)⁻¹ := by
    rw [abs_sinc_pi_mul_one_half_add_intCast,
      mul_rpow (div_pos two_pos pi_pos).le (inv_nonneg.mpr (abs_nonneg _)),
      inv_rpow (abs_nonneg _)]
  have hnat (n : ℕ) : |sinc (π * (1 / 2 + ((n : ℤ) : ℝ)))| ^ r =
      (2 / π) ^ r * ((2 * n + 1 : ℝ) ^ r)⁻¹ := by
    rw [hterm]
    push_cast
    rw [abs_of_pos (by positivity)]
  have hneg (n : ℕ) : |sinc (π * (1 / 2 + ((-((n : ℤ) + 1) : ℤ) : ℝ)))| ^ r =
      (2 / π) ^ r * ((2 * n + 1 : ℝ) ^ r)⁻¹ := by
    rw [hterm]
    push_cast
    rw [show 2 * (-((n : ℝ) + 1)) + 1 = -(2 * n + 1) by ring, abs_neg, abs_of_pos (by positivity)]
  rw [sincPeriodicSum_def]
  by_cases hsum : Summable fun n : ℕ ↦ ((2 * n + 1 : ℝ) ^ r)⁻¹
  · rw [tsum_of_nat_of_neg_add_one (by simpa only [hnat] using hsum.mul_left ((2 / π) ^ r))
      (by simpa only [hneg] using hsum.mul_left ((2 / π) ^ r))]
    simp only [hnat, hneg, tsum_mul_left]
    ring
  · have : ¬Summable fun m : ℤ ↦ |sinc (π * (1 / 2 + m))| ^ r := by
      rw [summable_int_iff_summable_nat_and_neg]
      rintro ⟨h, -⟩
      simp only [hnat, summable_mul_left_iff hpos] at h
      exact hsum h
    rw [tsum_eq_zero_of_not_summable this, tsum_eq_zero_of_not_summable hsum, mul_zero]

/-- The infimum `C_r = inf_{0 ≤ t ≤ 1} H_r(t)` of the periodized `r`-th power of `sinc` over a
period. -/
noncomputable def sincLower (r : ℝ) : ℝ :=
  ⨅ t : Icc (0 : ℝ) 1, sincPeriodicSum r t

theorem sincLower_def (r : ℝ) : sincLower r = ⨅ t : Icc (0 : ℝ) 1, sincPeriodicSum r t :=
  (rfl)

/-- `C_r ≤ H_r(t)` for every real `t`, by periodicity. -/
theorem sincLower_le_sincPeriodicSum (r t : ℝ) : sincLower r ≤ sincPeriodicSum r t := by
  have hfract : sincPeriodicSum r (Int.fract t) = sincPeriodicSum r t := by
    rw [Int.fract, ← mul_one (⌊t⌋ : ℝ)]
    exact (sincPeriodicSum_periodic r).sub_int_mul_eq _
  rw [← hfract, sincLower_def]
  exact ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact sincPeriodicSum_nonneg r s⟩
    (⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩ : Icc (0 : ℝ) 1)

/-- `C_r` is the infimum of `H_r` over all of `ℝ`. -/
theorem sincLower_eq_iInf (r : ℝ) : sincLower r = ⨅ t : ℝ, sincPeriodicSum r t := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  refine le_antisymm (le_ciInf (sincLower_le_sincPeriodicSum r)) ?_
  rw [sincLower_def]
  exact le_ciInf fun t ↦
    ciInf_le ⟨0, by rintro _ ⟨s, rfl⟩; exact sincPeriodicSum_nonneg r s⟩ (t : ℝ)

/-- For `r > 1`, `(2 / π) ^ r ≤ C_r`. -/
theorem two_div_pi_rpow_le_sincLower {r : ℝ} (hr : 1 < r) : (2 / π) ^ r ≤ sincLower r := by
  rw [sincLower_eq_iInf]
  exact le_ciInf (two_div_pi_rpow_le_sincPeriodicSum hr)

/-- For `r > 1`, `C_r` is positive. -/
theorem sincLower_pos {r : ℝ} (hr : 1 < r) : 0 < sincLower r :=
  (rpow_pos_of_pos (div_pos two_pos pi_pos) r).trans_le (two_div_pi_rpow_le_sincLower hr)

/-- For `r ≠ 0`, `C_r ≤ H_r(0) = 1`. -/
theorem sincLower_le_one {r : ℝ} (hr : r ≠ 0) : sincLower r ≤ 1 :=
  (sincLower_le_sincPeriodicSum r 0).trans (sincPeriodicSum_zero hr).le

/-- `C₂ = 1`, since `H₂` is identically one. -/
@[simp]
theorem sincLower_two : sincLower 2 = 1 := by
  simp [sincLower_eq_iInf]

end TauCeti
