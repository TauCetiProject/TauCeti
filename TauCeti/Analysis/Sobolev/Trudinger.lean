/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.FiniteMeasure

import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# The borderline Sobolev embedding `p = n` and Trudinger's inequality

Let `E` be a real normed space of dimension `n ≥ 1` with an additive Haar measure `μ`, and let
`ω = μ(B(0, 1))`. The statements on compactly supported `C¹` functions hold for every such `E`; in
those on the Sobolev spaces `W^{1,n}(Ω)` and `W^{1,n}_0(Ω)`, the norm of `E` comes from an inner
product and `Ω` is open. In the borderline case `p = n` of the Sobolev embedding, `W^{1,n}_0(Ω)`
does not
embed in `L^∞(Ω)` once `n ≥ 2`, but on a set `Ω` of finite measure it embeds in `L^q(Ω)` for every
finite `q`, with the explicit bound

`‖u‖_{L^q} ≤ n⁻¹ ω ^ (-1/n) (q (1 - 1/n) + 1) ^ (1 - 1/n + 1/q) μ(Ω) ^ (1/q) ‖Du‖_{Lⁿ}`

for every `q ≥ n`. For `n = 1` the constant is bounded in `q`, in line with the embedding of
`W^{1,1}_0` in `L^∞`. For `n ≥ 2` it grows like `q ^ (1 - 1/n)` as `q → ∞`, and summing these
bounds in the exponential series gives **Trudinger's inequality**

`∫_Ω exp ((|u| / (c ‖Du‖_{Lⁿ})) ^ (n / (n - 1))) ≤ e (nⁿ + 5) μ(Ω)`,
`c = (2e) ^ (1 - 1/n) n⁻¹ ω ^ (-1/n)`.

This inequality in `ℝ≥0∞` needs no finiteness assumption on `μ(Ω)`, and is trivial when
`μ(Ω) = ∞`. When `μ(Ω) < ∞` it makes `|u| ^ (n / (n - 1))` exponentially integrable on `Ω`, so on
sets of finite measure the substitute for the failed embedding in `L^∞` is an embedding in an
exponential Orlicz space.

The proof of the moment bound is that of Gilbarg–Trudinger, Theorem 7.15: the bound is the case
`p = n`, `δ = 1/n - 1/q` of the Sobolev inequality on sets of finite measure,
`TauCeti.eLpNorm_le_mul_measure_rpow_mul_eLpNorm_fderiv_of_lt`, which rests on the Riesz potential
of `‖Du‖` of order one, and on `W^{1,n}_0(Ω)` it is the same case of
`TauCeti.W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt`.

For Trudinger's inequality, the moment bound at `q = n k / (n - 1)`, `k ≥ n - 1`, reads
`∫_Ω (|u| / (c ‖Du‖_{Lⁿ})) ^ (n k / (n - 1)) ≤ (k + 1) ^ (k + 1) (2e) ^ (-k) μ(Ω)`, and
`(k + 1) ^ (k + 1) / k! ≤ (k + 1) e ^ (k + 1)` makes the `k`-th term of the exponential series at
most `e (k + 1) 2 ^ (-k) μ(Ω)`. The finitely many moments with `k < n - 1` are bounded by `μ(Ω)`
plus the moment `k = n - 1`, using `t ^ k ≤ 1 + t ^ (n - 1)`.

## Main declarations

The bounds are for `q ≥ n`, and the results on exponential integrability for `n ≥ 2`.

* `TauCeti.eLpNorm_le_mul_measure_rpow_mul_eLpNorm_fderiv`: the bound for compactly supported
  `C¹` functions.
* `TauCeti.W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient`: the bound on
  `W^{1,n}_0(Ω)`, for `μ(Ω) < ∞`.
* `TauCeti.setLIntegral_exp_norm_div_rpow_le`: Trudinger's inequality for compactly supported
  `C¹` functions, and `TauCeti.setLIntegral_exp_norm_div_rpow_le_of_eLpNorm_fderiv_le`, its form
  with an upper bound for `‖Du‖_{Lⁿ}` in place of the norm itself.
* `TauCeti.W1p.setLIntegral_exp_abs_value_div_rpow_le`: Trudinger's inequality on
  `W^{1,n}_0(Ω)`.
* `TauCeti.W1p.integrableOn_exp_mul_abs_value`: its local form on `W^{1,n}(Ω)`, without boundary
  condition: `exp (c |u|)` is integrable on every compact subset of `Ω`, for every `c`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorem 7.15 and its proof.
* N. S. Trudinger, *On imbeddings into Orlicz spaces and some applications*, J. Math. Mech. 17
  (1967), 473–483.
-/

public section

noncomputable section

namespace TauCeti

open Function MeasureTheory Metric Set Module TopologicalSpace
open scoped Distributions ENNReal NNReal Nat

/-! ### From the moment bounds to exponential integrability -/

section Exponential

/-- The exponential series bound behind Trudinger's inequality:
`(k + 1) ^ (k + 1) / (k! (2e) ^ k) ≤ e (k + 1) / 2 ^ k`. -/
private theorem add_one_pow_div_factorial_mul_le (k : ℕ) :
    ((k : ℝ) + 1) ^ (k + 1) / (2 * Real.exp 1) ^ k / k ! ≤
      Real.exp 1 * (((k : ℝ) + 1) * (1 / 2) ^ k) := by
  have h := Real.pow_div_factorial_le_exp (x := ((k + 1 : ℕ) : ℝ)) (by positivity) (k + 1)
  rw [← Real.exp_one_pow, Nat.factorial_succ, Nat.cast_mul, div_le_iff₀ (by positivity)] at h
  push_cast at h
  rw [div_div, div_le_iff₀ (by positivity)]
  calc ((k : ℝ) + 1) ^ (k + 1) ≤ Real.exp 1 ^ (k + 1) * (((k : ℝ) + 1) * k !) := h
    _ = _ := by rw [mul_pow, one_div_pow]; field_simp; ring

variable {X F : Type*} [MeasurableSpace X] [NormedAddCommGroup F] {ν : Measure X} {f : X → F}
  {n : ℕ} {S : ℝ≥0∞}

/-- The moment exponent `q = n k / (n - 1)` of Trudinger's inequality satisfies
`q (1 - 1/n) = k`. -/
private theorem div_sub_one_mul_mul_one_sub_inv (hn : (1 : ℝ) < n) (k : ℕ) :
    (n : ℝ) / (n - 1) * k * (1 - (n : ℝ)⁻¹) = k := by
  have : (n : ℝ) - 1 ≠ 0 := by linarith
  field_simp

/-- The constants of the moment bound at `q = r` with `r (1 - 1/n) = k` combine to
`(k + 1) ^ (k + 1) (2e) ^ (-k)`. -/
private theorem add_one_rpow_rpow_mul_rpow_mul_rpow_neg {k : ℕ} {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (hrk : r * (1 - (n : ℝ)⁻¹) = k) :
    (((k : ℝ) + 1) ^ (1 - (n : ℝ)⁻¹ + r⁻¹)) ^ r * s ^ r *
        ((2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) * s) ^ (-r) =
      ((k : ℝ) + 1) ^ (k + 1) / (2 * Real.exp 1) ^ k := by
  have hexp : (1 - (n : ℝ)⁻¹ + r⁻¹) * r = ((k + 1 : ℕ) : ℝ) := by
    push_cast
    rw [add_mul, inv_mul_cancel₀ hr.ne', mul_comm, hrk]
  have hk' : (1 - (n : ℝ)⁻¹) * -r = -(k : ℝ) := by rw [mul_neg, mul_comm, hrk]
  rw [← Real.rpow_mul (by positivity), hexp, Real.rpow_natCast, Real.mul_rpow (by positivity)
    hs.le, ← Real.rpow_mul (by positivity), hk', Real.rpow_neg (by positivity),
    Real.rpow_neg hs.le, Real.rpow_natCast]
  field_simp

/-- The moments behind Trudinger's inequality. If `‖f‖_q ≤ (q (1 - 1/n) + 1) ^ (1 - 1/n + 1/q)
ν(X) ^ (1/q) S` for every `q ≥ n`, then for `c = (2e) ^ (1 - 1/n) S` and `k ≥ n - 1`,
`∫ (‖f‖ / c) ^ (n k / (n - 1)) ≤ (k + 1) ^ (k + 1) (2e) ^ (-k) ν(X)`. -/
private theorem lintegral_ofReal_norm_div_rpow_pow_le (hf : AEStronglyMeasurable f ν)
    (hn : 2 ≤ n) (hS : S ≠ ∞)
    (h : ∀ q : ℝ≥0, (n : ℝ≥0) ≤ q → eLpNorm f q ν ≤
      ENNReal.ofReal ((q * (1 - (n : ℝ)⁻¹) + 1) ^ (1 - (n : ℝ)⁻¹ + (q : ℝ)⁻¹)) *
        ν univ ^ (q : ℝ)⁻¹ * S)
    (hc : 0 < (2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) * S.toReal) {k : ℕ} (hk : n - 1 ≤ k) :
    ∫⁻ x, ENNReal.ofReal (((‖f x‖ / ((2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) * S.toReal)) ^
        ((n : ℝ) / (n - 1))) ^ k) ∂ν ≤
      ENNReal.ofReal (((k : ℝ) + 1) ^ (k + 1) / (2 * Real.exp 1) ^ k) * ν univ := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hk1 : (n : ℝ) - 1 ≤ k := by
    have : ((n - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  -- The exponent `q = n k / (n - 1) ≥ n`.
  set r : ℝ := (n : ℝ) / (n - 1) * k with hr_def
  have hr : (n : ℝ) ≤ r := by
    rw [hr_def, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  have hr0 : 0 < r := by linarith
  set q : ℝ≥0 := ⟨r, hr0.le⟩
  have hqr : (q : ℝ) = r := rfl
  have hq : (n : ℝ≥0) ≤ q := by rw [← NNReal.coe_le_coe, hqr]; exact_mod_cast hr
  have hq0 : q ≠ 0 := by rw [← NNReal.coe_ne_zero, hqr]; exact hr0.ne'
  have hqk : r * (1 - (n : ℝ)⁻¹) = k := div_sub_one_mul_mul_one_sub_inv hn1 k
  -- The integrand is `‖f‖ₑ ^ r c ^ (-r)`.
  have hpt (x : X) : ENNReal.ofReal (((‖f x‖ / ((2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) *
      S.toReal)) ^ ((n : ℝ) / (n - 1))) ^ k) = ‖f x‖ₑ ^ r *
        ENNReal.ofReal (((2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) * S.toReal) ^ (-r)) := by
    rw [← Real.rpow_mul_natCast (by positivity), ← hr_def]
    simp (disch := positivity) [Real.div_rpow, Real.rpow_neg, ENNReal.ofReal_div_of_pos,
      ← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg _ hr0.le, ENNReal.ofReal_inv_of_pos,
      ← div_eq_mul_inv]
  simp_rw [hpt]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ← hqr,
    ← eLpNorm_nnreal_pow_eq_lintegral hq0 hf, hqr]
  have hkey := h q hq
  rw [hqr, hqk] at hkey
  calc eLpNorm f q ν ^ r * ENNReal.ofReal (((2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) * S.toReal) ^ (-r))
      ≤ (ENNReal.ofReal (((k : ℝ) + 1) ^ (1 - (n : ℝ)⁻¹ + r⁻¹)) * ν univ ^ r⁻¹ *
          ENNReal.ofReal S.toReal) ^ r *
          ENNReal.ofReal (((2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) * S.toReal) ^ (-r)) := by
        rw [ENNReal.ofReal_toReal hS]; gcongr
    _ = _ := by
      rw [← add_one_rpow_rpow_mul_rpow_mul_rpow_neg hr0 (pos_of_mul_pos_right hc (by positivity))
        hqk]
      simp (disch := positivity) [ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
        ENNReal.rpow_inv_rpow hr0.ne', ENNReal.ofReal_mul, ENNReal.ofReal_rpow_of_nonneg _ hr0.le]
      ring

/-- The terms of the exponential series in Trudinger's inequality: under the moment bounds,
`(∫ (‖f‖ / c) ^ (n k / (n - 1))) / k! ≤ ((1 + nⁿ) / k! + e (k + 1) / 2ᵏ) ν(X)`. The first term
covers `k < n - 1`, where `t ^ k ≤ 1 + t ^ (n - 1)`, and the second covers `k ≥ n - 1`. -/
private theorem lintegral_ofReal_norm_div_rpow_pow_mul_le (hf : AEStronglyMeasurable f ν)
    (hn : 2 ≤ n) (hS : S ≠ ∞)
    (h : ∀ q : ℝ≥0, (n : ℝ≥0) ≤ q → eLpNorm f q ν ≤
      ENNReal.ofReal ((q * (1 - (n : ℝ)⁻¹) + 1) ^ (1 - (n : ℝ)⁻¹ + (q : ℝ)⁻¹)) *
        ν univ ^ (q : ℝ)⁻¹ * S)
    (hc : 0 < (2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) * S.toReal) (k : ℕ) :
    (∫⁻ x, ENNReal.ofReal (((‖f x‖ / ((2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) * S.toReal)) ^
        ((n : ℝ) / (n - 1))) ^ k) ∂ν) * ENNReal.ofReal (k ! : ℝ)⁻¹ ≤
      ENNReal.ofReal ((1 + (n : ℝ) ^ n) / k ! + Real.exp 1 * (((k : ℝ) + 1) * (1 / 2) ^ k)) *
        ν univ := by
  set T : X → ℝ := fun x => (‖f x‖ / ((2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) * S.toReal)) ^
    ((n : ℝ) / (n - 1))
  have hT0 : ∀ x, 0 ≤ T x := fun x => by positivity
  have hmom {j : ℕ} (hj : n - 1 ≤ j) := lintegral_ofReal_norm_div_rpow_pow_le hf hn hS h hc hj
  rcases le_or_gt (n - 1) k with hk | hk
  · -- `k ≥ n - 1`: the moment bound.
    calc (∫⁻ x, ENNReal.ofReal (T x ^ k) ∂ν) * ENNReal.ofReal (k ! : ℝ)⁻¹
        ≤ ENNReal.ofReal (((k : ℝ) + 1) ^ (k + 1) / (2 * Real.exp 1) ^ k) * ν univ *
            ENNReal.ofReal (k ! : ℝ)⁻¹ := by gcongr; exact hmom hk
      _ = ENNReal.ofReal (((k : ℝ) + 1) ^ (k + 1) / (2 * Real.exp 1) ^ k / k !) * ν univ := by
        rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv _ (k ! : ℝ)]
      _ ≤ _ := by
        gcongr
        exact (add_one_pow_div_factorial_mul_le k).trans (le_add_of_nonneg_left (by positivity))
  · -- `k < n - 1`: compare with the `(n - 1)`-th moment, `t ^ k ≤ 1 + t ^ (n - 1)`.
    have hpt : ∀ x, ENNReal.ofReal (T x ^ k) ≤ 1 + ENNReal.ofReal (T x ^ (n - 1)) := fun x => by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases le_total (T x) 1 with h1 | h1
      · exact (pow_le_one₀ (hT0 x) h1).trans (le_add_of_nonneg_right (by positivity))
      · exact (pow_le_pow_right₀ h1 hk.le).trans (le_add_of_nonneg_left zero_le_one)
    have hnn : ((((n - 1 : ℕ) : ℝ) + 1) ^ (n - 1 + 1) / (2 * Real.exp 1) ^ (n - 1)) ≤
        (n : ℝ) ^ n := by
      rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel, Nat.sub_add_cancel (by omega)]
      exact div_le_self (by positivity)
        (one_le_pow₀ (by linarith [Real.add_one_le_exp 1]))
    calc (∫⁻ x, ENNReal.ofReal (T x ^ k) ∂ν) * ENNReal.ofReal (k ! : ℝ)⁻¹
        ≤ (∫⁻ x, (1 + ENNReal.ofReal (T x ^ (n - 1))) ∂ν) * ENNReal.ofReal (k ! : ℝ)⁻¹ := by
          gcongr with x; exact hpt x
      _ ≤ (ν univ + ENNReal.ofReal ((n : ℝ) ^ n) * ν univ) * ENNReal.ofReal (k ! : ℝ)⁻¹ := by
          rw [lintegral_add_left measurable_const, lintegral_one]
          gcongr
          exact (hmom le_rfl).trans (by gcongr)
      _ = ENNReal.ofReal ((1 + (n : ℝ) ^ n) / k !) * ν univ := by
          rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
          ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_right (by positivity)

/-- **Trudinger's inequality from its moment bounds.** If `f` satisfies the bounds
`‖f‖_q ≤ (q (1 - 1/n) + 1) ^ (1 - 1/n + 1/q) ν(X) ^ (1/q) S` for every `q ≥ n`, then
`∫ exp ((‖f‖ / c) ^ (n / (n - 1))) ≤ e (nⁿ + 5) ν(X)` with `c = (2e) ^ (1 - 1/n) S`. -/
private theorem lintegral_exp_norm_div_rpow_le_of_eLpNorm_le (hf : AEStronglyMeasurable f ν)
    (hn : 2 ≤ n)
    (h : ∀ q : ℝ≥0, (n : ℝ≥0) ≤ q → eLpNorm f q ν ≤
      ENNReal.ofReal ((q * (1 - (n : ℝ)⁻¹) + 1) ^ (1 - (n : ℝ)⁻¹ + (q : ℝ)⁻¹)) *
        ν univ ^ (q : ℝ)⁻¹ * S) :
    ∫⁻ x, ENNReal.ofReal (Real.exp ((‖f x‖ / ((2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) * S.toReal)) ^
        ((n : ℝ) / (n - 1)))) ∂ν ≤
      ENNReal.ofReal (Real.exp 1 * (n ^ n + 5)) * ν univ := by
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hβ : 0 < (n : ℝ) / (n - 1) := div_pos (by linarith) (by linarith)
  rcases (show 0 ≤ (2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) * S.toReal by positivity).eq_or_lt
    with hc | hc
  · -- If `S` is `0` or `∞`, the integrand is `1`.
    simp only [← hc, div_zero, Real.zero_rpow hβ.ne', Real.exp_zero, ENNReal.ofReal_one,
      lintegral_one]
    refine le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 ?_)
    nlinarith [Real.add_one_le_exp 1, pow_nonneg (n.cast_nonneg (α := ℝ)) n]
  have hS : S ≠ ∞ := fun hS => by simp [hS] at hc
  set T : X → ℝ := fun x => (‖f x‖ / ((2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) * S.toReal)) ^
    ((n : ℝ) / (n - 1))
  have hT0 : ∀ x, 0 ≤ T x := fun x => by positivity
  have hTm : AEMeasurable T ν := (hf.norm.aemeasurable.div_const _).pow_const _
  -- Expand the exponential in its power series.
  have hexp : ∀ x, ENNReal.ofReal (Real.exp (T x)) =
      ∑' k : ℕ, ENNReal.ofReal (T x ^ k) * ENNReal.ofReal (k ! : ℝ)⁻¹ := fun x => by
    have hs := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (T x)
    rw [← Real.exp_eq_exp_ℝ] at hs
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hs.summable]
    simp_rw [div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg (hT0 x) _)]
  -- The bounding series sums to `(1 + nⁿ) e + 4 e`.
  have hsum : HasSum (fun k : ℕ => (1 + (n : ℝ) ^ n) / k ! +
      Real.exp 1 * (((k : ℝ) + 1) * (1 / 2) ^ k)) (Real.exp 1 * (n ^ n + 5)) := by
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (1 : ℝ)).mul_left (1 + (n : ℝ) ^ n)
    have h2 := ((hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := 1 / 2)
      (by norm_num)).add hasSum_geometric_two).mul_left (Real.exp 1)
    rw [← Real.exp_eq_exp_ℝ] at h1
    convert h1.add h2 using 1
    · ext k
      simp only [one_pow]
      ring
    · norm_num
      ring
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (T x)) ∂ν
      = ∑' k : ℕ, (∫⁻ x, ENNReal.ofReal (T x ^ k) ∂ν) * ENNReal.ofReal (k ! : ℝ)⁻¹ := by
        simp_rw [hexp]
        rw [lintegral_tsum (f := fun k x => ENNReal.ofReal (T x ^ k) * ENNReal.ofReal (k ! : ℝ)⁻¹)
          fun k => (hTm.pow_const k).ennreal_ofReal.mul_const _]
        simp_rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((1 + (n : ℝ) ^ n) / k ! +
          Real.exp 1 * (((k : ℝ) + 1) * (1 / 2) ^ k)) * ν univ :=
        tsum_le_tsum (lintegral_ofReal_norm_div_rpow_pow_mul_le hf hn hS h hc)
    _ = _ := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
          hsum.summable, hsum.tsum_eq]

end Exponential

section CompactSupport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {u : E → F} {Ω : Set E}

/-- **The borderline Sobolev inequality for compactly supported functions.** Let `n` be the
dimension and `ω = μ(B(0, 1))`. If `u` is `C¹` with compact support inside a set `Ω`,
then for every `q ≥ n`,

`‖u‖_{L^q} ≤ n⁻¹ ω ^ (-1/n) (q (1 - 1/n) + 1) ^ (1 - 1/n + 1/q) μ(Ω) ^ (1/q) ‖Du‖_{Lⁿ}`. -/
theorem eLpNorm_le_mul_measure_rpow_mul_eLpNorm_fderiv (hu : ContDiff ℝ 1 u)
    (h2u : HasCompactSupport u) (hsupp : tsupport u ⊆ Ω) {q : ℝ≥0}
    (hq : (finrank ℝ E : ℝ≥0) ≤ q) :
    eLpNorm u q μ ≤
      ENNReal.ofReal ((finrank ℝ E : ℝ)⁻¹ * μ.real (ball 0 1) ^ (-(finrank ℝ E : ℝ)⁻¹) *
        (q * (1 - (finrank ℝ E : ℝ)⁻¹) + 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹ + (q : ℝ)⁻¹)) *
        μ Ω ^ (q : ℝ)⁻¹ * eLpNorm (fderiv ℝ u) (finrank ℝ E) μ := by
  set n := finrank ℝ E
  have hn0 : (n : ℝ) ≠ 0 := by have : 0 < n := finrank_pos; positivity
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (by have : 0 < n := finrank_pos; positivity)
    (by exact_mod_cast hq : (n : ℝ) ≤ q)
  have h := eLpNorm_le_mul_measure_rpow_mul_eLpNorm_fderiv_of_lt (μ := μ) hu h2u hsupp
    (p := n) (by exact_mod_cast finrank_pos) hq (δ := (n : ℝ)⁻¹ - (q : ℝ)⁻¹) (by simp)
    (by linarith [inv_pos.2 hq0])
  -- At `p = n`, `δ = 1/n - 1/q`, so `1/n - δ = 1/q` and `(1 - δ) / (1/n - δ) = q (1 - 1/n) + 1`.
  have hbase : (1 - ((n : ℝ)⁻¹ - (q : ℝ)⁻¹)) / ((n : ℝ)⁻¹ - ((n : ℝ)⁻¹ - (q : ℝ)⁻¹)) =
      q * (1 - (n : ℝ)⁻¹) + 1 := by
    field_simp [hn0]
    ring
  rwa [hbase, sub_sub_cancel, show 1 - ((n : ℝ)⁻¹ - (q : ℝ)⁻¹) = 1 - (n : ℝ)⁻¹ + (q : ℝ)⁻¹ by
    ring, ENNReal.coe_natCast] at h

omit [Nontrivial E] in
/-- **Trudinger's inequality for compactly supported functions.** Let `n ≥ 2` be the dimension
and `ω = μ(B(0, 1))`. If `u` is `C¹` with compact support inside a set `Ω`, then

`∫_Ω exp ((‖u‖ / (c ‖Du‖_{Lⁿ})) ^ (n / (n - 1))) ≤ e (nⁿ + 5) μ(Ω)`,

where `c = (2e) ^ (1 - 1/n) n⁻¹ ω ^ (-1/n)`. -/
theorem setLIntegral_exp_norm_div_rpow_le (hu : ContDiff ℝ 1 u) (h2u : HasCompactSupport u)
    (hsupp : tsupport u ⊆ Ω) (hn : 2 ≤ finrank ℝ E) :
    ∫⁻ x in Ω, ENNReal.ofReal (Real.exp ((‖u x‖ /
        ((2 * Real.exp 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) * (finrank ℝ E : ℝ)⁻¹ *
          μ.real (ball 0 1) ^ (-(finrank ℝ E : ℝ)⁻¹) *
          (eLpNorm (fderiv ℝ u) (finrank ℝ E) μ).toReal)) ^
        ((finrank ℝ E : ℝ) / (finrank ℝ E - 1)))) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 * (finrank ℝ E ^ finrank ℝ E + 5)) * μ Ω := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set K : ℝ := (finrank ℝ E : ℝ)⁻¹ * μ.real (ball 0 1) ^ (-(finrank ℝ E : ℝ)⁻¹)
  have hK : 0 ≤ K := by positivity
  have h := lintegral_exp_norm_div_rpow_le_of_eLpNorm_le (ν := μ.restrict Ω)
    (S := ENNReal.ofReal K * eLpNorm (fderiv ℝ u) (finrank ℝ E) μ)
    hu.continuous.aestronglyMeasurable hn fun q hq => by
      rw [eLpNorm_restrict_eq_of_support_subset hu.continuous.aestronglyMeasurable
        ((subset_tsupport _).trans hsupp), Measure.restrict_apply_univ]
      refine (eLpNorm_le_mul_measure_rpow_mul_eLpNorm_fderiv hu h2u hsupp hq).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      ring
  rw [Measure.restrict_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at h
  simpa only [K, mul_assoc] using h

omit [Nontrivial E] in
/-- **Trudinger's inequality with a bound on the derivative.** Let `n ≥ 2` be the dimension. If
`u` is `C¹` with compact support inside a set `Ω` and `‖Du‖_{Lⁿ} ≤ A` for some `A > 0`, then

`∫_Ω exp ((‖u‖ / (c A)) ^ (n / (n - 1))) ≤ e (nⁿ + 5) μ(Ω)`,

with `c` as in `TauCeti.setLIntegral_exp_norm_div_rpow_le`. Since the bound `A` need not be the
norm of `Du` itself, a single exponent serves a whole family of functions. -/
theorem setLIntegral_exp_norm_div_rpow_le_of_eLpNorm_fderiv_le (hu : ContDiff ℝ 1 u)
    (h2u : HasCompactSupport u) (hsupp : tsupport u ⊆ Ω)
    (hn : 2 ≤ finrank ℝ E) {A : ℝ} (hA : 0 < A)
    (hDu : eLpNorm (fderiv ℝ u) (finrank ℝ E) μ ≤ ENNReal.ofReal A) :
    ∫⁻ x in Ω, ENNReal.ofReal (Real.exp ((‖u x‖ /
        ((2 * Real.exp 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) * (finrank ℝ E : ℝ)⁻¹ *
          μ.real (ball 0 1) ^ (-(finrank ℝ E : ℝ)⁻¹) * A)) ^
        ((finrank ℝ E : ℝ) / (finrank ℝ E - 1)))) ∂μ ≤
      ENNReal.ofReal (Real.exp 1 * (finrank ℝ E ^ finrank ℝ E + 5)) * μ Ω := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hn' : (2 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hn
  set c : ℝ := (2 * Real.exp 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) * (finrank ℝ E : ℝ)⁻¹ *
    μ.real (ball 0 1) ^ (-(finrank ℝ E : ℝ)⁻¹)
  have hc : 0 < c := by
    have : 0 < μ.real (ball 0 1) :=
      Metric.measureReal_ball_pos μ 0 one_pos
    positivity
  have hq : 0 ≤ (finrank ℝ E : ℝ) / (finrank ℝ E - 1) := div_nonneg (by linarith) (by linarith)
  have hSA : (eLpNorm (fderiv ℝ u) (finrank ℝ E) μ).toReal ≤ A :=
    ENNReal.toReal_le_of_le_ofReal hA.le hDu
  refine (lintegral_mono fun x ↦ ?_).trans
    (setLIntegral_exp_norm_div_rpow_le hu h2u hsupp hn)
  gcongr ENNReal.ofReal (Real.exp ?_)
  rcases ENNReal.toReal_nonneg.eq_or_lt with hS0 | hSpos
  · -- If `Du` vanishes in `Lⁿ`, it vanishes identically, so the compactly supported `u` is zero.
    have h0 : eLpNorm (fderiv ℝ u) (finrank ℝ E) μ = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).1 hS0.symm).resolve_right fun h ↦
        ENNReal.ofReal_ne_top (top_le_iff.1 (h ▸ hDu))
    rw [← eLpNorm_norm _ (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable] at h0
    have hD := (Continuous.ae_eq_iff_eq μ (hu.continuous_fderiv one_ne_zero).norm
      continuous_zero).1 ((eLpNorm_eq_zero_iff (by simp; omega)).1 h0)
    obtain ⟨z, hz⟩ := (ne_univ_iff_exists_notMem _).1 h2u.isCompact.ne_univ
    rw [is_const_of_fderiv_eq_zero (hu.differentiable one_ne_zero)
      (fun y ↦ norm_eq_zero.1 (congrFun hD y)) x z, image_eq_zero_of_notMem_tsupport hz]
    simp
  · gcongr

end CompactSupport

section W1p0

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The borderline Sobolev inequality on `W^{1,n}_0(Ω)`.** Let `n` be the dimension and
`ω = μ(B(0, 1))`. If `Ω` has finite measure, then every `u ∈ W^{1,n}_0(Ω)` lies in `L^q(Ω)` for
every finite `q ≥ n`, with

`‖u‖_{L^q} ≤ n⁻¹ ω ^ (-1/n) (q (1 - 1/n) + 1) ^ (1 - 1/n + 1/q) μ(Ω) ^ (1/q) ‖∇u‖_{Lⁿ}`.

No regularity of the open set `Ω` is assumed. -/
theorem W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient (hp : p = finrank ℝ E)
    (hOmega : mu Omega ≠ ∞) {q : ℝ≥0} (hq : (finrank ℝ E : ℝ≥0) ≤ q)
    {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    eLpNorm (W1p.value u : E → ℝ) q (mu.restrict Omega) ≤
      ENNReal.ofReal ((finrank ℝ E : ℝ)⁻¹ * mu.real (ball 0 1) ^ (-(finrank ℝ E : ℝ)⁻¹) *
        (q * (1 - (finrank ℝ E : ℝ)⁻¹) + 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹ + (q : ℝ)⁻¹)) *
        mu Omega ^ (q : ℝ)⁻¹ * ‖W1p.gradient u‖ₑ := by
  have hn : 0 < finrank ℝ E := by
    have h1 : (1 : ℝ≥0∞) ≤ p := Fact.out
    rw [hp] at h1
    exact_mod_cast h1
  set n := finrank ℝ E
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hq0 : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) (by exact_mod_cast hq : (n : ℝ) ≤ q)
  have h := W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient_of_lt
    hOmega (by rw [hp]; exact_mod_cast hq)
    (δ := (n : ℝ)⁻¹ - (q : ℝ)⁻¹) (by simp [hp]) (by linarith [inv_pos.2 hq0]) hu
  -- At `p = n`, `δ = 1/n - 1/q`, so `1/n - δ = 1/q` and `(1 - δ) / (1/n - δ) = q (1 - 1/n) + 1`.
  have hbase : (1 - ((n : ℝ)⁻¹ - (q : ℝ)⁻¹)) / ((n : ℝ)⁻¹ - ((n : ℝ)⁻¹ - (q : ℝ)⁻¹)) =
      q * (1 - (n : ℝ)⁻¹) + 1 := by
    field_simp [hn0]
    ring
  rwa [hbase, sub_sub_cancel, show 1 - ((n : ℝ)⁻¹ - (q : ℝ)⁻¹) = 1 - (n : ℝ)⁻¹ + (q : ℝ)⁻¹ by
    ring] at h

/-- **Trudinger's inequality on `W^{1,n}_0(Ω)`.** Let `n ≥ 2` be the dimension and
`ω = μ(B(0, 1))`. Every `u ∈ W^{1,n}_0(Ω)` satisfies

`∫_Ω exp ((|u| / (c ‖∇u‖_{Lⁿ})) ^ (n / (n - 1))) ≤ e (nⁿ + 5) μ(Ω)`,

where `c = (2e) ^ (1 - 1/n) n⁻¹ ω ^ (-1/n)`. So if `μ(Ω) < ∞` and `∇u ≠ 0`, then
`exp (σ |u| ^ (n / (n - 1)))` is integrable on `Ω` for `σ = (c ‖∇u‖_{Lⁿ}) ^ (-n / (n - 1))`,
although `u` need not be bounded. If `∇u = 0`, the quotient in the inequality is `0` by the
convention for division by `0`. No regularity of the open set `Ω` is assumed. -/
theorem W1p.setLIntegral_exp_abs_value_div_rpow_le (hp : p = finrank ℝ E)
    (hn : 2 ≤ finrank ℝ E) {u : W1p mu Omega p} (hu : u ∈ w1p0Submodule mu Omega p) :
    ∫⁻ x in Omega, ENNReal.ofReal (Real.exp ((|W1p.value u x| /
        ((2 * Real.exp 1) ^ (1 - (finrank ℝ E : ℝ)⁻¹) * (finrank ℝ E : ℝ)⁻¹ *
          mu.real (ball 0 1) ^ (-(finrank ℝ E : ℝ)⁻¹) * ‖W1p.gradient u‖)) ^
        ((finrank ℝ E : ℝ) / (finrank ℝ E - 1)))) ∂mu ≤
      ENNReal.ofReal (Real.exp 1 * (finrank ℝ E ^ finrank ℝ E + 5)) * mu Omega := by
  rcases eq_or_ne (mu Omega) ∞ with hOmega | hOmega
  · rw [hOmega, ENNReal.mul_top (by positivity)]
    exact le_top
  set K : ℝ := (finrank ℝ E : ℝ)⁻¹ * mu.real (ball 0 1) ^ (-(finrank ℝ E : ℝ)⁻¹)
  have hK : 0 ≤ K := by positivity
  have h := lintegral_exp_norm_div_rpow_le_of_eLpNorm_le (ν := mu.restrict Omega)
    (f := (W1p.value u : E → ℝ)) (S := ENNReal.ofReal K * ‖W1p.gradient u‖ₑ)
    (Lp.aestronglyMeasurable _) hn fun q hq => by
      rw [Measure.restrict_apply_univ]
      refine (W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient hp hOmega hq hu).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity)]
      ring
  rw [Measure.restrict_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hK,
    toReal_eNorm] at h
  simpa only [K, Real.norm_eq_abs, mul_assoc] using h

/-- **Local exponential integrability of `W^{1,n}(Ω)`.** Let `n ≥ 2` be the dimension. For every
`u ∈ W^{1,n}(Ω)`, every compact `K ⊆ Ω` and every real `c`, the function `exp (c |u|)` is
integrable on `K`. No boundary condition on `u` and no regularity of the open set `Ω` is assumed.

This is the local form of Trudinger's inequality
`TauCeti.W1p.setLIntegral_exp_abs_value_div_rpow_le`: a cutoff of `u` lies in `W^{1,n}_0(U)` for
an open `U ⊇ K` of finite measure, and by Young's inequality `exp (c |u|)` is bounded by a constant
times `exp ((|u| / A) ^ (n / (n - 1)))` for every rate `c`, because `n / (n - 1) > 1`. -/
theorem W1p.integrableOn_exp_mul_abs_value (hp : p = finrank ℝ E) (hn : 2 ≤ finrank ℝ E)
    (u : W1p mu Omega p) {K : Set E} (hK : IsCompact K) (hKO : K ⊆ Omega) (c : ℝ) :
    IntegrableOn (fun x ↦ Real.exp (c * |W1p.value u x|)) K mu := by
  set n := finrank ℝ E
  have hp' : p ≠ ∞ := hp ▸ ENNReal.natCast_ne_top n
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨U, hU, hKU, T, hT⟩ := W1p.exists_zeroBoundaryLocalization (μ := mu) hp' (V := K)
    (by rwa [hK.isClosed.closure_eq]) (by rwa [hK.isClosed.closure_eq])
  set v : W1p mu U p := (T u : W1p mu U p)
  have hv0 : v ∈ w1p0Submodule mu U p := (T u).property
  have hKU' : mu.restrict K ≤ mu.restrict U := Measure.restrict_mono hKU le_rfl
  have hum : AEStronglyMeasurable (W1p.value u : E → ℝ) (mu.restrict K) :=
    (Lp.aestronglyMeasurable _).mono_measure (Measure.restrict_mono hKO le_rfl)
  refine ⟨Real.continuous_exp.comp_aestronglyMeasurable
    ((continuous_abs.comp_aestronglyMeasurable hum).const_mul c), ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  -- On `K` the value of `u` is that of its cutoff `v ∈ W^{1,n}_0(U)`.
  calc ∫⁻ x in K, ENNReal.ofReal (Real.exp (c * |W1p.value u x|)) ∂mu
      = ∫⁻ x in K, ENNReal.ofReal (Real.exp (c * |W1p.value v x|)) ∂mu :=
        lintegral_congr_ae (hT u |>.mono fun x hx ↦ by simp only [v, hx])
    _ ≤ ∫⁻ x in U, ENNReal.ofReal (Real.exp (c * |W1p.value v x|)) ∂mu :=
        lintegral_mono' hKU' le_rfl
    _ < ∞ := ?_
  rcases (norm_nonneg (W1p.gradient v)).eq_or_lt with hG | hG
  · -- If `∇v = 0`, the borderline Sobolev inequality forces `v = 0`.
    have h0 : eLpNorm (W1p.value v : E → ℝ) (n : ℝ≥0) (mu.restrict U) = 0 := by
      refine le_antisymm ((W1p.eLpNorm_value_le_mul_measure_rpow_mul_enorm_gradient hp hU
        le_rfl hv0).trans_eq ?_) bot_le
      rw [← ofReal_norm, ← hG, ENNReal.ofReal_zero, mul_zero]
    have hv : (W1p.value v : E → ℝ) =ᵐ[mu.restrict U] 0 :=
      (eLpNorm_eq_zero_iff (by simp; omega)).1 h0
    calc ∫⁻ x in U, ENNReal.ofReal (Real.exp (c * |W1p.value v x|)) ∂mu
        = ∫⁻ _ in U, 1 ∂mu := lintegral_congr_ae (hv.mono fun x hx ↦ by simp [hx])
      _ < ∞ := by rw [setLIntegral_one]; exact hU.lt_top
  · -- Otherwise Young's inequality reduces to Trudinger's inequality for `v`.
    set A := (2 * Real.exp 1) ^ (1 - (n : ℝ)⁻¹) * (n : ℝ)⁻¹ * mu.real (ball 0 1) ^ (-(n : ℝ)⁻¹) *
      ‖W1p.gradient v‖
    have hA : 0 < A := by
      have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
      have := measureReal_ball_pos mu (0 : E) one_pos
      positivity
    have hsq : ((n : ℝ) / (n - 1)).HolderConjugate n :=
      (Real.HolderConjugate.conjExponent hn1).symm
    -- Young's inequality: `c t ≤ (t / A) ^ (n / (n - 1)) + (|c| A) ^ n` for `t ≥ 0`.
    have hyoung (t : ℝ) (ht : 0 ≤ t) :
        c * t ≤ (t / A) ^ ((n : ℝ) / (n - 1)) + (|c| * A) ^ (n : ℝ) :=
      calc c * t ≤ |c| * t := mul_le_mul_of_nonneg_right (le_abs_self c) ht
        _ = t / A * (|c| * A) := by field_simp
        _ ≤ (t / A) ^ ((n : ℝ) / (n - 1)) / ((n : ℝ) / (n - 1)) + (|c| * A) ^ (n : ℝ) / n :=
          Real.young_inequality_of_nonneg (by positivity) (by positivity) hsq
        _ ≤ _ := add_le_add (div_le_self (by positivity) hsq.lt.le)
          (div_le_self (by positivity) hsq.symm.lt.le)
    have htr := W1p.setLIntegral_exp_abs_value_div_rpow_le hp hn hv0
    calc ∫⁻ x in U, ENNReal.ofReal (Real.exp (c * |W1p.value v x|)) ∂mu
        ≤ ∫⁻ x in U, ENNReal.ofReal (Real.exp ((|c| * A) ^ (n : ℝ))) *
            ENNReal.ofReal (Real.exp ((|W1p.value v x| / A) ^ ((n : ℝ) / (n - 1)))) ∂mu := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_comm]
          gcongr
          exact hyoung _ (abs_nonneg _)
      _ = ENNReal.ofReal (Real.exp ((|c| * A) ^ (n : ℝ))) *
            ∫⁻ x in U, ENNReal.ofReal (Real.exp ((|W1p.value v x| / A) ^ ((n : ℝ) / (n - 1))))
              ∂mu := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (htr.trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU.lt_top))

end W1p0

end TauCeti
