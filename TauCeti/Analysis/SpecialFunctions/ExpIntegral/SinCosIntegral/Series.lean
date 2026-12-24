/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ei
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.SinCosIntegral.Basic
import TauCeti.Analysis.Complex.Inner

/-!
# Series, integral representations and interrelations of the sine and cosine integrals

The power series of the sine and cosine integrals (DLMF 6.6.5–6.6.6) and of their hyperbolic
analogues, their expansions at the origin, the integrals over a quarter period DLMF 6.7.9–6.7.11,
and the expressions of `Shi` and `Chi` through the exponential integrals `Ei` and `E₁` on the
positive real axis (DLMF 6.5.3–6.5.4).

The series are the odd and even parts of the series `Ein(z) = ∑_{n ≥ 1} (−1)^{n−1} zⁿ/(n n!)`
(DLMF 6.6.4) at `±iz`, through `Si(z) = (Ein(iz) − Ein(−iz))/(2i)` and
`Cin(z) = (Ein(iz) + Ein(−iz))/2`; those of `Shi` and `Chi` follow from `Shi(z) = −i Si(iz)` and
`Chi(z) = γ + ln z − Cin(iz)`. The expansions at the origin bound the tails of these series.
DLMF 6.7.9–6.7.10 come from integrating `Ein′(w) = (1 − e^{−w})/w` along the quarter circles
`w = z e^{±it}`, `0 ≤ t ≤ π/2`, which gives
`∫₀^{π/2} e^{−z e^{±it}} dt = π/2 ± i (Ein(±iz) − Ein(z))`.

## Main results

* `TauCeti.hasSum_sinIntegral`, `TauCeti.hasSum_cosIntegralCin`: DLMF 6.6.5 and the series of
  `Cin`, `Si(z) = ∑_{n ≥ 0} (−1)ⁿ z^{2n+1}/((2n+1) (2n+1)!)` and
  `Cin(z) = ∑_{n ≥ 0} (−1)ⁿ z^{2n+2}/((2n+2) (2n+2)!)`, for every `z`.
* `TauCeti.cosIntegral_eq_add_tsum`: DLMF 6.6.6,
  `Ci(z) = γ + ln z + ∑_{n ≥ 1} (−1)ⁿ z^{2n}/((2n) (2n)!)`.
* `TauCeti.hasSum_sinhIntegral`, `TauCeti.coshIntegral_eq_add_tsum`: the hyperbolic analogues
  `Shi(z) = ∑_{n ≥ 0} z^{2n+1}/((2n+1) (2n+1)!)` and
  `Chi(z) = γ + ln z + ∑_{n ≥ 1} z^{2n}/((2n) (2n)!)`.
* `TauCeti.sinIntegral_sub_isBigO_pow`, `TauCeti.cosIntegralCin_sub_isBigO_pow`,
  `TauCeti.sinhIntegral_sub_isBigO_pow`, `TauCeti.coshIntegral_sub_isBigO_pow`: as `z → 0`,
  `Si(z) = z − z³/18 + O(z⁵)`, `Cin(z) = z²/4 + O(z⁴)`, `Shi(z) = z + z³/18 + O(z⁵)` and
  `Chi(z) = γ + ln z + z²/4 + O(z⁴)`; and `TauCeti.cosIntegral_sub_isBigO_pow`:
  `Ci(z) = γ + ln z + O(z²)`.
* `TauCeti.sinIntegralTail_eq_neg_integral`, `TauCeti.expIntegralEin_sub_cosIntegralCin`:
  DLMF 6.7.9–6.7.10, `si(z) = −∫₀^{π/2} e^{−z cos t} cos(z sin t) dt` and
  `Ein(z) − Cin(z) = ∫₀^{π/2} e^{−z cos t} sin(z sin t) dt`, for every `z`.
* `TauCeti.integral_one_sub_exp_neg_mul_cos_mul_div`: DLMF 6.7.11,
  `∫₀¹ (1 − e^{−at}) cos(bt)/t dt = Re Ein(a + ib) − Cin(b)` for real `a`, `b`.
* `TauCeti.sinhIntegral_ofReal_eq_expIntegralEi_add_expIntegralE`,
  `TauCeti.coshIntegral_ofReal_eq_expIntegralEi_sub_expIntegralE`: DLMF 6.5.3–6.5.4,
  `Shi(x) = (Ei(x) + E₁(x))/2` and `Chi(x) = (Ei(x) − E₁(x))/2` for `x > 0`; on all of
  `slitPlane`, `Chi(z) − Shi(z) = −E₁(z)` (`TauCeti.coshIntegral_sub_sinhIntegral`).

## References

* NIST *Digital Library of Mathematical Functions*, §6.5, §6.6 and §6.7(ii),
  <https://dlmf.nist.gov/6.6>.
-/

public section

noncomputable section

open Complex Filter Asymptotics MeasureTheory Set
open scoped Nat Real Topology ComplexConjugate

namespace TauCeti

/-! ### Power series -/

/-- **DLMF 6.6.5**: `Si(z) = ∑_{n ≥ 0} (−1)ⁿ z^{2n+1}/((2n+1) (2n+1)!)` for every `z`. -/
theorem hasSum_sinIntegral (z : ℂ) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * z ^ (2 * n + 1) / ((2 * n + 1) * (2 * n + 1)!))
      (sinIntegral z) := by
  have h := ((hasSum_expIntegralEin (I * z)).sub
    (hasSum_expIntegralEin (-I * z))).div_const (2 * I)
  rw [← sinIntegral_eq_expIntegralEin] at h
  -- the terms of odd index `k = 2n + 1` cancel, those of even index `k = 2n` are doubled
  refine ((Function.Injective.hasSum_iff (mul_right_injective₀ two_ne_zero) fun k hk ↦ ?_).2
    h).congr_fun fun n ↦ ?_
  · obtain ⟨n, rfl⟩ := (Nat.even_or_odd k).resolve_left fun ⟨m, hm⟩ ↦
      hk ⟨m, by beta_reduce; omega⟩
    rw [neg_mul, Even.neg_pow (⟨n + 1, by ring⟩ : Even (2 * n + 1 + 1)) (I * z), sub_self,
      zero_div]
  · have hI : I ^ (2 * n + 1) = (-1) ^ n * I := by rw [pow_succ, pow_mul, I_sq]
    rw [Function.comp_apply, neg_mul, Odd.neg_pow (odd_two_mul_add_one n),
      Even.neg_one_pow (even_two_mul n), mul_pow, hI]
    push_cast
    field_simp
    ring

/-- The series `Cin(z) = ∑_{n ≥ 0} (−1)ⁿ z^{2n+2}/((2n+2) (2n+2)!)` for every `z`, the entire
part of DLMF 6.6.6. -/
theorem hasSum_cosIntegralCin (z : ℂ) :
    HasSum (fun n : ℕ ↦ (-1) ^ n * z ^ (2 * n + 2) / ((2 * n + 2) * (2 * n + 2)!))
      (cosIntegralCin z) := by
  have h := ((hasSum_expIntegralEin (I * z)).add (hasSum_expIntegralEin (-I * z))).div_const 2
  rw [← cosIntegralCin_eq_expIntegralEin] at h
  -- the terms of even index `k = 2n` cancel, those of odd index `k = 2n + 1` are doubled
  refine ((Function.Injective.hasSum_iff (g := fun n ↦ 2 * n + 1)
    (fun a b hab ↦ by beta_reduce at hab; omega) fun k hk ↦ ?_).2 h).congr_fun fun n ↦ ?_
  · obtain ⟨n, rfl⟩ := (Nat.even_or_odd k).resolve_right fun ⟨m, hm⟩ ↦
      hk ⟨m, by beta_reduce; omega⟩
    rw [neg_mul, Odd.neg_pow (⟨n, by ring⟩ : Odd (n + n + 1)) (I * z)]
    ring
  · have hI : I ^ (2 * n + 1 + 1) = -(-1) ^ n := by
      rw [show 2 * n + 1 + 1 = 2 * (n + 1) by ring, pow_mul, I_sq, pow_succ, mul_neg_one]
    rw [Function.comp_apply, neg_mul, Even.neg_pow (⟨n + 1, by ring⟩ : Even (2 * n + 1 + 1)),
      Odd.neg_one_pow (odd_two_mul_add_one n), mul_pow, hI, show 2 * n + 1 + 1 = 2 * n + 2 by ring]
    push_cast
    ring

/-- **DLMF 6.6.6**: `Ci(z) = γ + ln z + ∑_{n ≥ 1} (−1)ⁿ z^{2n}/((2n) (2n)!)` for every `z`, written
with `n = k + 1`; at `z = 0` both sides take the junk value `γ`. -/
theorem cosIntegral_eq_add_tsum (z : ℂ) :
    cosIntegral z = Real.eulerMascheroniConstant + log z +
      ∑' k : ℕ, (-1) ^ (k + 1) * z ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2)!) := by
  have h : ∑' k : ℕ, (-1) ^ (k + 1) * z ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2)!) =
      -cosIntegralCin z := by
    rw [← (hasSum_cosIntegralCin z).tsum_eq, ← tsum_neg]
    congr 1 with k
    ring
  rw [h, cosIntegral_def]
  ring

/-- The series `Shi(z) = ∑_{n ≥ 0} z^{2n+1}/((2n+1) (2n+1)!)` for every `z`. -/
theorem hasSum_sinhIntegral (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ (2 * n + 1) / ((2 * n + 1) * (2 * n + 1)!)) (sinhIntegral z) := by
  rw [sinhIntegral_eq_neg_I_mul_sinIntegral]
  refine ((hasSum_sinIntegral (I * z)).mul_left (-I)).congr_fun fun n ↦ ?_
  have hI : I ^ (2 * n + 1) = (-1) ^ n * I := by rw [pow_succ, pow_mul, I_sq]
  have h1 : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
  rw [mul_pow, hI]
  linear_combination (((-1) ^ n) ^ 2 * I_sq - h1) * z ^ (2 * n + 1) / ((2 * n + 1) * (2 * n + 1)!)

/-- The series `Chi(z) = γ + ln z + ∑_{n ≥ 1} z^{2n}/((2n) (2n)!)` for every `z`, written with
`n = k + 1`; at `z = 0` both sides take the junk value `γ`. -/
theorem coshIntegral_eq_add_tsum (z : ℂ) :
    coshIntegral z = Real.eulerMascheroniConstant + log z +
      ∑' k : ℕ, z ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2)!) := by
  have h : ∑' k : ℕ, z ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2)!) =
      -cosIntegralCin (I * z) := by
    rw [← (hasSum_cosIntegralCin (I * z)).tsum_eq, ← tsum_neg]
    congr 1 with k
    have hI : I ^ (2 * k + 2) = -(-1) ^ k := by
      rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, I_sq, pow_succ, mul_neg_one]
    have h1 : ((-1 : ℂ) ^ k) ^ 2 = 1 := by rw [← pow_mul, pow_mul', neg_one_sq, one_pow]
    rw [mul_pow, hI]
    linear_combination -z ^ (2 * k + 2) / ((2 * k + 2) * (2 * k + 2)!) * h1
  rw [h, coshIntegral_eq_cosIntegralCin]
  ring

/-! ### Expansions at the origin -/

/-- A series `∑ cₙ z^{2n+k}`, convergent for every `z`, is `O(z^k)` at the origin. -/
private theorem isBigO_pow_of_hasSum {c : ℕ → ℂ} {k : ℕ} {F : ℂ → ℂ}
    (hF : ∀ z, HasSum (fun n ↦ c n * z ^ (2 * n + k)) (F z)) :
    F =O[𝓝 0] fun z ↦ z ^ k := by
  have hc : Summable fun n ↦ ‖c n‖ :=
    summable_norm_iff.2 ((hF 1).summable.congr fun n ↦ by rw [one_pow, mul_one])
  refine IsBigO.of_bound (∑' n, ‖c n‖) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
  rw [mem_closedBall_zero_iff] at hz
  refine (hF z).norm_le_of_bounded (hc.hasSum.mul_right ‖z ^ k‖) fun n ↦ ?_
  rw [norm_mul, pow_add, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)) (norm_nonneg _)

/-- `Si(z) = z − z³/18 + O(z⁵)` as `z → 0`. -/
theorem sinIntegral_sub_isBigO_pow :
    (fun z ↦ sinIntegral z - (z - z ^ 3 / 18)) =O[𝓝 0] fun z ↦ z ^ 5 := by
  refine isBigO_pow_of_hasSum (c := fun n ↦ (-1) ^ n / ((2 * n + 5) * (2 * n + 5)!))
    fun z ↦ ?_
  have h := (hasSum_nat_add_iff' 2).2 (hasSum_sinIntegral z)
  convert h using 1
  · funext n
    rw [show 2 * (n + 2) + 1 = 2 * n + 5 by ring]
    push_cast
    ring
  · simp [Finset.sum_range_succ, Nat.factorial]
    ring

/-- `Cin(z) = z²/4 + O(z⁴)` as `z → 0`. -/
theorem cosIntegralCin_sub_isBigO_pow :
    (fun z ↦ cosIntegralCin z - z ^ 2 / 4) =O[𝓝 0] fun z ↦ z ^ 4 := by
  refine isBigO_pow_of_hasSum (c := fun n ↦ -(-1) ^ n / ((2 * n + 4) * (2 * n + 4)!))
    fun z ↦ ?_
  have h := (hasSum_nat_add_iff' 1).2 (hasSum_cosIntegralCin z)
  convert h using 1
  · funext n
    rw [show 2 * (n + 1) + 2 = 2 * n + 4 by ring]
    push_cast
    ring
  · simp [Nat.factorial]
    ring

/-- `Shi(z) = z + z³/18 + O(z⁵)` as `z → 0`. -/
theorem sinhIntegral_sub_isBigO_pow :
    (fun z ↦ sinhIntegral z - (z + z ^ 3 / 18)) =O[𝓝 0] fun z ↦ z ^ 5 := by
  have hI : Tendsto (fun z : ℂ ↦ I * z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).const_mul I
  refine (((sinIntegral_sub_isBigO_pow.comp_tendsto hI).const_mul_left (-I)).trans
    (IsBigO.of_bound 1 (by simp) : (fun z : ℂ ↦ (I * z) ^ 5) =O[𝓝 0] _)).congr_left fun z ↦ ?_
  simp only [Function.comp_apply, sinhIntegral_eq_neg_I_mul_sinIntegral, mul_pow]
  linear_combination (z - (I ^ 2 - 1) * z ^ 3 / 18) * I_sq

/-- `Chi(z) = γ + ln z + z²/4 + O(z⁴)` as `z → 0`. -/
theorem coshIntegral_sub_isBigO_pow :
    (fun z ↦ coshIntegral z - (Real.eulerMascheroniConstant + log z + z ^ 2 / 4)) =O[𝓝 0]
      fun z ↦ z ^ 4 := by
  have hI : Tendsto (fun z : ℂ ↦ I * z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).const_mul I
  refine ((cosIntegralCin_sub_isBigO_pow.comp_tendsto hI).neg_left.trans
    (IsBigO.of_bound 1 (by simp) : (fun z : ℂ ↦ (I * z) ^ 4) =O[𝓝 0] _)).congr_left fun z ↦ ?_
  simp only [Function.comp_apply, coshIntegral_eq_cosIntegralCin, mul_pow]
  linear_combination z ^ 2 / 4 * I_sq

/-- `Ci(z) = γ + ln z + O(z²)` as `z → 0`. -/
theorem cosIntegral_sub_isBigO_pow :
    (fun z ↦ cosIntegral z - (Real.eulerMascheroniConstant + log z)) =O[𝓝 0]
      fun z ↦ z ^ 2 := by
  refine (isBigO_pow_of_hasSum (c := fun n ↦ (-1) ^ n / ((2 * n + 2) * (2 * n + 2)!))
    fun z ↦ (hasSum_cosIntegralCin z).congr_fun fun n ↦ ?_).neg_left.congr_left fun z ↦ ?_
  · ring
  · rw [cosIntegral_def]
    ring

/-! ### `Shi` and `Chi` through the exponential integrals -/

/-- `Chi(z) − Shi(z) = −E₁(z)` on `slitPlane`. -/
theorem coshIntegral_sub_sinhIntegral {z : ℂ} (hz : z ∈ slitPlane) :
    coshIntegral z - sinhIntegral z = -expIntegralE 1 z := by
  rw [coshIntegral_eq_cosIntegralCin, cosIntegralCin_eq_expIntegralEin,
    sinhIntegral_eq_expIntegralEin, expIntegralE_one hz, neg_mul, I_mul_I_mul, neg_neg]
  ring

/-- **DLMF 6.5.3**: `Shi(x) = (Ei(x) + E₁(x))/2` for `x > 0`. -/
theorem sinhIntegral_ofReal_eq_expIntegralEi_add_expIntegralE {x : ℝ} (hx : 0 < x) :
    sinhIntegral x = (Real.expIntegralEi x + expIntegralE 1 x) / 2 := by
  rw [sinhIntegral_eq_expIntegralEin, Real.ofReal_expIntegralEi,
    expIntegralE_one (ofReal_mem_slitPlane.2 hx), ← ofReal_log hx.le]
  ring

/-- **DLMF 6.5.4**: `Chi(x) = (Ei(x) − E₁(x))/2` for `x > 0`. -/
theorem coshIntegral_ofReal_eq_expIntegralEi_sub_expIntegralE {x : ℝ} (hx : 0 < x) :
    coshIntegral x = (Real.expIntegralEi x - expIntegralE 1 x) / 2 := by
  rw [coshIntegral_eq_cosIntegralCin, cosIntegralCin_eq_expIntegralEin, Real.ofReal_expIntegralEi,
    expIntegralE_one (ofReal_mem_slitPlane.2 hx), ← ofReal_log hx.le, neg_mul, I_mul_I_mul,
    neg_neg]
  ring

/-! ### Integral representations -/

/-- `t ↦ e^{−z e^{ct}}` is integrable on `[0, π/2]`. -/
private theorem intervalIntegrable_exp_neg_mul_exp_mul (z c : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ cexp (-(z * cexp (t * c)))) volume 0 (π / 2) :=
  (by fun_prop : Continuous _).intervalIntegrable _ _

/-- `∫₀^{π/2} e^{−z e^{±it}} dt = π/2 ± i (Ein(±iz) − Ein(z))`, the integral of `Ein′` along the
quarter circle from `z` to `±iz`. -/
private theorem integral_exp_neg_mul_exp_mul {c : ℂ} (hc : c = I ∨ c = -I) (z : ℂ) :
    ∫ t in (0 : ℝ)..π / 2, cexp (-(z * cexp (t * c))) =
      π / 2 + c * (expIntegralEin (c * z) - expIntegralEin z) := by
  have hc2 : c ^ 2 = -1 := by rcases hc with rfl | rfl <;> simp
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hend : cexp ((π / 2 : ℝ) * c) = c := by
    rcases hc with rfl | rfl
    · push_cast
      exact exp_pi_div_two_mul_I
    · rw [show ((π / 2 : ℝ) : ℂ) * -I = -(π / 2 * I) by push_cast; ring, Complex.exp_neg,
        exp_pi_div_two_mul_I, inv_I]
  have hderiv (t : ℝ) : HasDerivAt (fun t : ℝ ↦ expIntegralEin (z * cexp (t * c)))
      (c * (1 - cexp (-(z * cexp (t * c))))) t := by
    have hw : z * cexp (t * c) ≠ 0 := mul_ne_zero hz (Complex.exp_ne_zero _)
    have hp : HasDerivAt (fun t : ℝ ↦ z * cexp (t * c)) (z * (cexp (t * c) * (1 * c))) t :=
      (((hasDerivAt_id t).ofReal_comp.mul_const c).cexp).const_mul z
    refine ((hasDerivAt_expIntegralEin hw).comp t hp).congr_deriv ?_
    field_simp
  have hint := intervalIntegrable_exp_neg_mul_exp_mul z c
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    ((intervalIntegrable_const.sub hint).const_mul c)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub intervalIntegrable_const
    hint, intervalIntegral.integral_const, hend, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    mul_one, mul_comm z c] at h
  simp only [sub_zero, Complex.real_smul, mul_one] at h
  push_cast at h
  generalize (∫ t in (0 : ℝ)..π / 2, cexp (-(z * cexp (t * c)))) = J at h ⊢
  linear_combination c * h + (J - π / 2) * hc2

/-- `e^{−z e^{it}} = e^{−z cos t} e^{−i z sin t}`. -/
private theorem exp_neg_mul_exp_mul_I (z : ℂ) (t : ℝ) :
    cexp (-(z * cexp (t * I))) = cexp (-(z * Real.cos t)) * cexp (-(z * Real.sin t) * I) := by
  rw [← Complex.exp_add, exp_mul_I]
  push_cast
  ring_nf

/-- `e^{−z e^{−it}} = e^{−z cos t} e^{i z sin t}`. -/
private theorem exp_neg_mul_exp_mul_neg_I (z : ℂ) (t : ℝ) :
    cexp (-(z * cexp (t * -I))) = cexp (-(z * Real.cos t)) * cexp (z * Real.sin t * I) := by
  rw [← Complex.exp_add, show (t : ℂ) * -I = (-t : ℝ) * I by push_cast; ring, exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring_nf

/-- **DLMF 6.7.9**: `si(z) = −∫₀^{π/2} e^{−z cos t} cos(z sin t) dt` for every `z`. -/
theorem sinIntegralTail_eq_neg_integral (z : ℂ) :
    sinIntegralTail z =
      -∫ t in (0 : ℝ)..π / 2, cexp (-(z * Real.cos t)) * Complex.cos (z * Real.sin t) := by
  have h : ∫ t in (0 : ℝ)..π / 2, cexp (-(z * Real.cos t)) * Complex.cos (z * Real.sin t) =
      ∫ t in (0 : ℝ)..π / 2, (cexp (-(z * cexp (t * I))) + cexp (-(z * cexp (t * -I)))) / 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [exp_neg_mul_exp_mul_I, exp_neg_mul_exp_mul_neg_I]
    linear_combination cexp (-(z * Real.cos t)) * Complex.two_cos (z * Real.sin t) / 2
  rw [h, intervalIntegral.integral_div, intervalIntegral.integral_add
    (intervalIntegrable_exp_neg_mul_exp_mul z I) (intervalIntegrable_exp_neg_mul_exp_mul z (-I)),
    integral_exp_neg_mul_exp_mul (Or.inl rfl), integral_exp_neg_mul_exp_mul (Or.inr rfl),
    sinIntegralTail_def, sinIntegral_eq_expIntegralEin, mul_comm (2 : ℂ) I, ← div_div, div_I]
  ring

/-- **DLMF 6.7.10**: `Ein(z) − Cin(z) = ∫₀^{π/2} e^{−z cos t} sin(z sin t) dt` for every `z`. -/
theorem expIntegralEin_sub_cosIntegralCin (z : ℂ) :
    expIntegralEin z - cosIntegralCin z =
      ∫ t in (0 : ℝ)..π / 2, cexp (-(z * Real.cos t)) * Complex.sin (z * Real.sin t) := by
  have h : ∫ t in (0 : ℝ)..π / 2, cexp (-(z * Real.cos t)) * Complex.sin (z * Real.sin t) =
      ∫ t in (0 : ℝ)..π / 2,
        (cexp (-(z * cexp (t * I))) - cexp (-(z * cexp (t * -I)))) * I / 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [exp_neg_mul_exp_mul_I, exp_neg_mul_exp_mul_neg_I]
    linear_combination cexp (-(z * Real.cos t)) * Complex.two_sin (z * Real.sin t) / 2
  rw [h, intervalIntegral.integral_div, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (intervalIntegrable_exp_neg_mul_exp_mul z I)
      (intervalIntegrable_exp_neg_mul_exp_mul z (-I)),
    integral_exp_neg_mul_exp_mul (Or.inl rfl), integral_exp_neg_mul_exp_mul (Or.inr rfl),
    cosIntegralCin_eq_expIntegralEin]
  linear_combination (expIntegralEin z - (expIntegralEin (I * z) + expIntegralEin (-I * z)) / 2) *
    I_sq

/-- **DLMF 6.7.11**: `∫₀¹ (1 − e^{−at}) cos(bt)/t dt = Re Ein(a + ib) − Cin(b)` for real `a`
and `b`. -/
theorem integral_one_sub_exp_neg_mul_cos_mul_div (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, (1 - Real.exp (-(a * t))) * Real.cos (b * t) / t =
      (expIntegralEin (a + b * I)).re - (cosIntegralCin b).re := by
  apply Complex.ofReal_injective
  have hre (w : ℂ) : ((w.re : ℝ) : ℂ) = (w + conj w) / 2 := by
    rw [Complex.add_conj]
    push_cast
    ring
  have hconj : conj (expIntegralEin (a + b * I)) = expIntegralEin (a - b * I) := by
    rw [← expIntegralEin_conj, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, ← sub_eq_add_neg]
  have hint (w : ℂ) := (intervalIntegrable_one_sub_exp_neg_mul_div w).const_mul 2⁻¹
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sub, hre, hre, hconj,
    ← cosIntegralCin_conj, Complex.conj_ofReal,
    show (expIntegralEin (a + b * I) + expIntegralEin (a - b * I)) / 2 -
        (cosIntegralCin b + cosIntegralCin b) / 2 =
      (2⁻¹ * expIntegralEin (a + b * I) + 2⁻¹ * expIntegralEin (a - b * I)) -
        (2⁻¹ * expIntegralEin (I * b) + 2⁻¹ * expIntegralEin (-I * b)) by
      rw [cosIntegralCin_eq_expIntegralEin]; ring,
    ← integral_add_expIntegralEin, ← integral_add_expIntegralEin,
    ← intervalIntegral.integral_sub ((hint _).add (hint _)) ((hint _).add (hint _))]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have e₁ : cexp (-((a + b * I) * t)) = cexp (-(a * t)) * cexp (-(b * t) * I) := by
    rw [← Complex.exp_add]
    ring_nf
  have e₂ : cexp (-((a - b * I) * t)) = cexp (-(a * t)) * cexp (b * t * I) := by
    rw [← Complex.exp_add]
    ring_nf
  have e₃ : cexp (-(I * b * t)) = cexp (-(b * t) * I) := by ring_nf
  have e₄ : cexp (-(-I * b * t)) = cexp (b * t * I) := by ring_nf
  push_cast
  rw [e₁, e₂, e₃, e₄]
  linear_combination (1 - cexp (-(a * t))) / (2 * t) * Complex.two_cos (b * t)

end TauCeti
