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
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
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

* `Real.integral_exp_mul_mul_I_eq_sinc`: `∫_{-r}^{r} exp (b i x) dx = 2 r sinc (r b)`.
* `Real.fourierCoeffOn_exp`: the Fourier coefficients on `[0, 1]` of `s ↦ exp (2π i t s)` are
  `exp (π i (t - m)) sinc (π (t - m))`.
* `Real.hasSum_sinc_pi_mul_add_intCast_sq`: Parseval's identity for this function gives
  `∑_{m ∈ ℤ} sinc (π (t + m)) ^ 2 = 1`, that is, `H₂ = 1` (`TauCeti.sincPeriodicSum_two`).
* `Real.summable_abs_sinc_pi_mul_add_intCast_rpow`: the series defining `H_r(t)` converges for
  every `r > 1`.
* `TauCeti.two_div_pi_rpow_le_sincPeriodicSum`, `TauCeti.sincPeriodicSum_le_one`: for `r > 1` the
  term with `|t + m| ≤ 1 / 2` gives `(2 / π) ^ r ≤ H_r(t)` by Jordan's inequality
  (`Real.two_div_pi_le_sinc`), and for `r ≥ 2` the bound `|sinc| ≤ 1` gives `H_r(t) ≤ H₂(t) = 1`.
* `TauCeti.sincPeriodicSum_zero_right`: `H_r(0) = 1` for every `r ≠ 0`, since `sinc` vanishes at the
  nonzero multiples of `π`.
* `TauCeti.two_div_pi_rpow_le_sincLower`, `TauCeti.sincLower_le_one`: hence
  `(2 / π) ^ r ≤ C_r ≤ 1` for every `r > 1`, so `C_r > 0` (`TauCeti.sincLower_pos`), and
  `C₂ = 1` (`TauCeti.sincLower_two`).
* `TauCeti.sincPeriodicSum_periodic`, `TauCeti.sincPeriodicSum_neg_right`: `H_r` is `1`-periodic and
  even, so `C_r` is also the infimum of `H_r` over all of `ℝ` (`TauCeti.sincLower_eq_iInf`).
* `TauCeti.sincPeriodicSum_one_half_right`: at the half period,
  `H_r(1 / 2) = 2 (2 / π) ^ r ∑_{n ≥ 0} (2 n + 1) ^ (-r)`.
* `TauCeti.sincPeriodicSum_one_half_right_le`,
  `TauCeti.sincLower_eq_sincPeriodicSum_one_half_right`: for every real `r ≥ 2`, `H_r` is smallest
  at the half period, so `C_r = H_r(1 / 2)`. The proof reduces `t` to `[0, 1]` by periodicity and
  pairs the index `m` with `-(m + 1)`: for `m ≥ 1` and `t ∈ [0, 1]` the pair sums of `H₂` are
  largest at `t = 1 / 2`, while all of them add up to `H₂ = 1`, and the tangent lines of
  `x ↦ x ^ (r / 2)` turn this into the comparison of the `H_r`. This follows Gijswijt and
  van Neerven.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Chapter 2, on Fourier type and the passage between `ℝᵈ` and the torus.
* D. Gijswijt and J. van Neerven, *The paper ‘On the constant in a transference inequality for
  the vector-valued Fourier transform’ revisited*, arXiv:2601.15454, for the minimum of `H_r` at
  the half period (Proposition 0.1 and Lemma 1.4).
-/

public section

open Complex Real Set Filter Function
open scoped Real

namespace Real

/-- The integral of `x ↦ exp (b i x)` over `[-r, r]` is `2 r sinc (r b)`. -/
theorem integral_exp_mul_mul_I_eq_sinc (b r : ℝ) :
    ∫ x in (-r)..r, Complex.exp (b * x * I) = 2 * r * sinc (r * b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [two_mul]
  have h := intervalIntegral.smul_integral_comp_mul_left (f := fun t : ℝ ↦ Complex.exp (t * I))
    (a := -r) (b := r) b
  rw [mul_neg, integral_exp_mul_I_eq_sinc, real_smul, mul_comm b r] at h
  refine mul_left_cancel₀ (ofReal_ne_zero.2 hb) ?_
  push_cast at h ⊢
  rw [h]
  ring

/-- The integral of `x ↦ exp (2 θ i x)` over `[0, 1]` is `exp (θ i) sinc θ`. -/
theorem integral_exp_two_mul_mul_I_eq_exp_mul_sinc (θ : ℝ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * θ * I * x) = Complex.exp (θ * I) * sinc θ := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp
  have hsplit (x : ℝ) : Complex.exp (2 * θ * I * x) =
      Complex.exp (θ * I) * Complex.exp (((2 * θ * x - θ : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [hsplit]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_sub
      (fun x : ℝ ↦ Complex.exp (x * I)) (mul_ne_zero two_ne_zero hθ) θ]
  have hθ' : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ
  simp only [mul_zero, zero_sub, mul_one, two_mul, add_sub_cancel_right,
    integral_exp_mul_I_eq_sinc, Complex.real_smul]
  push_cast
  field_simp

/-- The Fourier coefficients on `[0, 1]` of `s ↦ exp (2π i t s)`: the `m`-th one is
`exp (π i (t - m)) sinc (π (t - m))`. -/
theorem fourierCoeffOn_exp (t : ℝ) (m : ℤ) :
    AddCircle.fourierCoeffOn zero_lt_one (fun s : ℝ ↦ Complex.exp (2 * π * I * t * s)) m =
      Complex.exp (π * (t - m) * I) * sinc (π * (t - m)) := by
  rw [AddCircle.fourierCoeffOn_eq_integral,
    show (π : ℂ) * (t - m) = ((π * (t - m) : ℝ) : ℂ) by push_cast; ring,
    ← integral_exp_two_mul_mul_I_eq_exp_mul_sinc]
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
    have hy : π * (t + m) ≠ 0 := mul_ne_zero pi_ne_zero (by rwa [add_comm])
    have hsinc : |sinc (π * (t + m))| ≤ 1 / |(m : ℝ) + t| := calc
      |sinc (π * (t + m))| = |sin (π * (t + m))| / |π * (t + m)| := by
        rw [sinc_of_ne_zero hy, abs_div]
      _ ≤ 1 / |π * (t + m)| := by gcongr; exact abs_sin_le_one _
      _ ≤ 1 / |(m : ℝ) + t| := by
        refine one_div_le_one_div_of_le hx ?_
        rw [abs_mul, abs_of_pos pi_pos, add_comm t]
        exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [two_le_pi])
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

/-- `H_r` is bounded below, by `0`. -/
theorem bddBelow_range_sincPeriodicSum (r : ℝ) : BddBelow (range (sincPeriodicSum r)) :=
  ⟨0, by rintro _ ⟨t, rfl⟩; exact sincPeriodicSum_nonneg r t⟩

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
@[simp]
theorem sincPeriodicSum_neg_right (r t : ℝ) : sincPeriodicSum r (-t) = sincPeriodicSum r t := by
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
theorem sincPeriodicSum_zero_right {r : ℝ} (hr : r ≠ 0) : sincPeriodicSum r 0 = 1 := by
  rw [sincPeriodicSum_def, tsum_eq_single 0 fun m hm ↦ ?_]
  · simp
  · simp [sinc_pi_mul_intCast hm, zero_rpow hr]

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

/-- The value at the half period: `H_r(1 / 2) = 2 (2 / π) ^ r ∑_{n ≥ 0} (2 n + 1) ^ (-r)`. Both
sides vanish when the series diverge, so this holds for every real `r`. -/
theorem sincPeriodicSum_one_half_right (r : ℝ) :
    sincPeriodicSum r (1 / 2) = 2 * (2 / π) ^ r * ∑' n : ℕ, ((2 * n + 1 : ℝ) ^ r)⁻¹ := by
  have hpos : (2 / π) ^ r ≠ 0 := (rpow_pos_of_pos (div_pos two_pos pi_pos) r).ne'
  have hterm (m : ℤ) :
      |sinc (π * (1 / 2 + m))| ^ r = (2 / π) ^ r * (|2 * (m : ℝ) + 1| ^ r)⁻¹ := by
    rw [Real.abs_sinc_pi_mul_one_half_add_intCast,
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
  obtain ⟨y, hy, hty⟩ := (sincPeriodicSum_periodic r).exists_mem_Ico₀ one_pos t
  rw [hty, sincLower_def]
  exact ciInf_le ((bddBelow_range_sincPeriodicSum r).mono (range_comp_subset_range _ _))
    (⟨y, Ico_subset_Icc_self hy⟩ : Icc (0 : ℝ) 1)

/-- `C_r` is the infimum of `H_r` over all of `ℝ`. -/
theorem sincLower_eq_iInf (r : ℝ) : sincLower r = ⨅ t : ℝ, sincPeriodicSum r t := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  refine le_antisymm (le_ciInf (sincLower_le_sincPeriodicSum r)) ?_
  rw [sincLower_def]
  exact le_ciInf fun t ↦ ciInf_le (bddBelow_range_sincPeriodicSum r) (t : ℝ)

/-- `c ≤ C_r` if and only if `c ≤ H_r(t)` for every real `t`. -/
theorem le_sincLower_iff {r c : ℝ} : c ≤ sincLower r ↔ ∀ t, c ≤ sincPeriodicSum r t := by
  rw [sincLower_eq_iInf]
  exact le_ciInf_iff (bddBelow_range_sincPeriodicSum r)

/-- For `r > 1`, `(2 / π) ^ r ≤ C_r`. -/
theorem two_div_pi_rpow_le_sincLower {r : ℝ} (hr : 1 < r) : (2 / π) ^ r ≤ sincLower r :=
  le_sincLower_iff.2 (two_div_pi_rpow_le_sincPeriodicSum hr)

/-- For `r > 1`, `C_r` is positive. -/
theorem sincLower_pos {r : ℝ} (hr : 1 < r) : 0 < sincLower r :=
  (rpow_pos_of_pos (div_pos two_pos pi_pos) r).trans_le (two_div_pi_rpow_le_sincLower hr)

/-- For `r ≠ 0`, `C_r ≤ H_r(0) = 1`. -/
theorem sincLower_le_one {r : ℝ} (hr : r ≠ 0) : sincLower r ≤ 1 :=
  (sincLower_le_sincPeriodicSum r 0).trans (sincPeriodicSum_zero_right hr).le

/-- `C₂ = 1`, since `H₂` is identically one. -/
@[simp]
theorem sincLower_two : sincLower 2 = 1 := by
  simp [sincLower_eq_iInf]

/-! ### The minimum at the half period

For `r ≥ 2` the infimum `C_r` is attained at `t = 1 / 2`. Write `h(y) = sinc (π y) ^ 2` and pair
the index `m ≥ 0` with `-(m + 1)`. The pair sums `s_m(t) = h(t + m) + h(t - (m + 1))` add up to
`H₂(t) = 1`, and for `m ≥ 1` each `s_m` is largest at `t = 1 / 2` on `[0, 1]`. At `t = 1 / 2` both
members of a pair equal `c_m = h(1 / 2 + m)`, and `c_m ≤ c_0`. With `ρ = r / 2 ≥ 1`, the tangent
line of `x ↦ x ^ ρ` at `c_m` gives
`h(t + m) ^ ρ + h(t - (m + 1)) ^ ρ ≥ 2 c_m ^ ρ + ρ c_m ^ (ρ - 1) (s_m(t) - 2 c_m)`. Replacing the
slope by `ρ c_0 ^ (ρ - 1)` only lowers the right side, since `s_m(t) ≤ 2 c_m` for `m ≥ 1`, and the
replaced terms sum to `ρ c_0 ^ (ρ - 1) (H₂(t) - H₂(1 / 2)) = 0`.
-/

/-- The polynomial inequality behind `sinc_pi_mul_add_sq_add_sinc_pi_mul_sub_sq_le`: for `m ≥ 1`,
`8 (t + m)² (m + 1 - t)² - 4 t (1 - t) ((t + m)² + (m + 1 - t)²) (2 m + 1)²` is `8 (t - 1 / 2)²`
times a nonnegative factor. -/
private theorem four_mul_mul_one_sub_mul_le {m : ℝ} (hm : 1 ≤ m) (t : ℝ) :
    4 * t * (1 - t) * ((t + m) ^ 2 + (m + 1 - t) ^ 2) * (2 * m + 1) ^ 2 ≤
      8 * (t + m) ^ 2 * (m + 1 - t) ^ 2 := by
  have hE : 0 ≤ 4 * (m + 1 / 2) ^ 4 - 3 * (m + 1 / 2) ^ 2 := by
    have : 9 / 4 ≤ (m + 1 / 2) ^ 2 := by nlinarith
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (m + 1 / 2) ^ 2)
      (by linarith : (0 : ℝ) ≤ 4 * (m + 1 / 2) ^ 2 - 3)]
  have key : 0 ≤ 8 * (t - 1 / 2) ^ 2 * (4 * (m + 1 / 2) ^ 4 - 3 * (m + 1 / 2) ^ 2 +
      4 * (t - 1 / 2) ^ 2 * (m + 1 / 2) ^ 2 + (t - 1 / 2) ^ 2) :=
    mul_nonneg (by positivity) (add_nonneg (add_nonneg hE (by positivity)) (by positivity))
  linear_combination key

/-- For `m ≥ 1` and `t ∈ [0, 1]`, the pair sum `h(t + m) + h(t - (m + 1))` is at most its value
`2 h(1 / 2 + m)` at the half period. -/
private theorem sinc_pi_mul_add_sq_add_sinc_pi_mul_sub_sq_le {m : ℕ} (hm : m ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    sinc (π * (t + m)) ^ 2 + sinc (π * (t - (m + 1))) ^ 2 ≤ 2 * sinc (π * (1 / 2 + m)) ^ 2 := by
  obtain ⟨ht₀, ht₁⟩ := ht
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have ha : 0 < t + m := by linarith
  have hb : 0 < m + 1 - t := by linarith
  have hb' : t - (m + 1) ≠ 0 := by linarith
  -- Both sines are `± sin (π t)`.
  have hsa : Real.sin (π * (t + m)) ^ 2 = Real.sin (π * t) ^ 2 := by
    rw [show π * (t + m) = π * t + m * π by ring, Real.sin_add_nat_mul_pi]
    simp [mul_pow, ← pow_mul]
  have hsb : Real.sin (π * (t - (m + 1))) ^ 2 = Real.sin (π * t) ^ 2 := by
    rw [show π * (t - (m + 1)) = π * t - ((m + 1 : ℕ) : ℝ) * π by push_cast; ring,
      Real.sin_sub_nat_mul_pi]
    simp [mul_pow, ← pow_mul]
  have hc := sinc_pi_mul_one_half_add_intCast_sq m
  push_cast at hc
  rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero ha.ne'),
    sinc_of_ne_zero (mul_ne_zero pi_ne_zero hb'), div_pow, div_pow,
    hsa, hsb, hc]
  -- Bound `sin (π t) ^ 2` by `4 t (1 - t)`, then clear the denominators.
  have h := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (sin_pi_mul_sq_le_four_mul_mul_one_sub ht₀ ht₁) (by positivity)) (by positivity)).trans
    (four_mul_mul_one_sub_mul_le hm₁ t)
  field_simp
  rw [div_le_iff₀ (by positivity)]
  linear_combination h

/-- The comparison of the `m`-th pair at `t ∈ [0, 1]` with the pair at the half period, for
`ρ ≥ 1`: the tangent lines of `x ↦ x ^ ρ` at `c_m = h(1 / 2 + m)`, with the common slope
`ρ c_0 ^ (ρ - 1)`, stay below `h(t + m) ^ ρ + h(t - (m + 1)) ^ ρ`. -/
private theorem pair_rpow_add_mul_sub_le {ρ : ℝ} (hρ : 1 ≤ ρ) (m : ℕ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (sinc (π * (1 / 2 + m)) ^ 2) ^ ρ + (sinc (π * (1 / 2 - (m + 1))) ^ 2) ^ ρ +
        ρ * ((2 / π) ^ 2) ^ (ρ - 1) *
          ((sinc (π * (t + m)) ^ 2 + sinc (π * (t - (m + 1))) ^ 2) -
            (sinc (π * (1 / 2 + m)) ^ 2 + sinc (π * (1 / 2 - (m + 1))) ^ 2)) ≤
      (sinc (π * (t + m)) ^ 2) ^ ρ + (sinc (π * (t - (m + 1))) ^ 2) ^ ρ := by
  -- Both members of the pair at the half period are `(2 / π) ^ 2 / (2 m + 1) ^ 2`.
  have hc : sinc (π * (1 / 2 + m)) ^ 2 = (2 / π) ^ 2 / (2 * m + 1) ^ 2 := by
    simpa using sinc_pi_mul_one_half_add_intCast_sq m
  have hc' : sinc (π * (1 / 2 - (m + 1))) ^ 2 = sinc (π * (1 / 2 + m)) ^ 2 := by
    rw [hc]
    convert sinc_pi_mul_one_half_add_intCast_sq (-(m + 1)) using 2 <;> push_cast
    · rw [sub_eq_add_neg]
    · ring
  rw [hc']
  set c := sinc (π * (1 / 2 + m)) ^ 2
  set a := sinc (π * (t + m)) ^ 2
  set b := sinc (π * (t - (m + 1))) ^ 2
  have hc₀ : 0 < c := by rw [hc]; positivity
  have ha := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hρ (sq_nonneg _) hc₀.le (u := a)
  have hb := Real.rpow_add_mul_rpow_sub_one_mul_sub_le_rpow hρ (sq_nonneg _) hc₀.le (u := b)
  -- Raising the slope from `ρ c_m ^ (ρ - 1)` to the larger `ρ c_0 ^ (ρ - 1)` only lowers the
  -- tangent sum, since it multiplies the nonpositive pair deficit; for `m = 0` the slopes agree.
  have hslope : ρ * ((2 / π) ^ 2) ^ (ρ - 1) * (a + b - (c + c)) ≤
      ρ * c ^ (ρ - 1) * (a + b - (c + c)) := by
    rcases eq_or_ne m 0 with rfl | hm
    · rw [hc]
      norm_num
    have hab : a + b - (c + c) ≤ 0 := by
      have := sinc_pi_mul_add_sq_add_sinc_pi_mul_sub_sq_le hm ht
      linarith
    have hcc : c ^ (ρ - 1) ≤ ((2 / π) ^ 2) ^ (ρ - 1) := by
      refine Real.rpow_le_rpow hc₀.le ?_ (by linarith)
      rw [hc]
      refine div_le_self (by positivity) (one_le_pow₀ ?_)
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith
    exact mul_le_mul_of_nonpos_right
      (mul_le_mul_of_nonneg_left hcc (by linarith)) hab
  linarith

/-- **The half-period minimum.** For `r ≥ 2` the periodized sum `H_r` is smallest at the half
period: `H_r(1 / 2) ≤ H_r(t)` for every real `t`. -/
theorem sincPeriodicSum_one_half_right_le {r : ℝ} (hr : 2 ≤ r) (t : ℝ) :
    sincPeriodicSum r (1 / 2) ≤ sincPeriodicSum r t := by
  obtain ⟨y, ⟨hy₀, hy₁⟩, hty⟩ := (sincPeriodicSum_periodic r).exists_mem_Ico₀ one_pos t
  rw [hty]
  set ρ := r / 2 with hρ_def
  have hρ : 1 ≤ ρ := by linarith
  have hpow (x : ℝ) : |x| ^ r = (x ^ 2) ^ ρ := by
    simpa only [sq_abs, hρ_def] using (Real.sq_rpow_div_two (abs_nonneg x) r).symm
  -- Pair the index `m` with `-(m + 1)` in the series of `H_r` and of `H₂ = 1`.
  have hH (s : ℝ) : HasSum (fun m : ℕ ↦ (sinc (π * (s + m)) ^ 2) ^ ρ +
      (sinc (π * (s - (m + 1))) ^ 2) ^ ρ) (sincPeriodicSum r s) := by
    convert (hasSum_sincPeriodicSum (r := r) (by linarith) s).nat_add_neg_add_one using 2 with m
    simp only [hpow, Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one, sub_eq_add_neg]
  have hP (s : ℝ) : HasSum (fun m : ℕ ↦ sinc (π * (s + m)) ^ 2 +
      sinc (π * (s - (m + 1))) ^ 2) 1 := by
    convert (hasSum_sinc_pi_mul_add_intCast_sq s).nat_add_neg_add_one using 2 with m
    simp only [Int.cast_natCast, Int.cast_neg, Int.cast_add, Int.cast_one, sub_eq_add_neg]
  have h := ((hH (1 / 2)).add (((hP y).sub (hP (1 / 2))).mul_left
    (ρ * ((2 / π) ^ 2) ^ (ρ - 1))))
  rw [sub_self, mul_zero, add_zero] at h
  exact hasSum_le (fun m ↦ pair_rpow_add_mul_sub_le hρ m ⟨hy₀, hy₁.le⟩) h (hH y)

/-- For `r ≥ 2` the infimum `C_r` of the periodized sum is its value at the half period,
`C_r = H_r(1 / 2) = 2 (2 / π) ^ r ∑_{n ≥ 0} (2 n + 1) ^ (-r)`
(see `TauCeti.sincPeriodicSum_one_half_right`). -/
theorem sincLower_eq_sincPeriodicSum_one_half_right {r : ℝ} (hr : 2 ≤ r) :
    sincLower r = sincPeriodicSum r (1 / 2) :=
  le_antisymm (sincLower_le_sincPeriodicSum r _)
    (le_sincLower_iff.2 (sincPeriodicSum_one_half_right_le hr))

end TauCeti
