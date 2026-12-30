/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams, The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.DedekindEta
public import TauCeti.Analysis.Complex.Sqrt
public import TauCeti.Combinatorics.Enumerative.Partition.AnalyticGenFun
import TauCeti.Analysis.Complex.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.DedekindEta.Transformation

/-!
# The modular transformation of the partition generating function

Let `P(q) = ∑ p(n) qⁿ` be the generating function of the partition numbers
(`TauCeti.partitionGenFun`). At `q = e^{-z}` with `Re z > 0` it is the reciprocal of the Dedekind
eta function at `i z / 2π`, up to the factor `e^{-z/24}`, and the transformation of eta under
`τ ↦ -1/τ` becomes

`P(e^{-z}) = √(z / 2π) exp (π² / (6z) - z / 24) P(e^{-4π²/z})`.

As `Re (1 / z) → ∞`, for instance as `z → 0` in a closed cone in `Re z > 0`, the last factor tends
to `1`. This gives the behaviour of `P` at `q = 1`, and
on the real axis an estimate of `log P(e^{-t})` with an exponentially small error.

## Main results

* `TauCeti.eta_mul_partitionGenFun`: `η(i z / 2π) P(e^{-z}) = e^{-z/24}` for `Re z > 0`.
* `TauCeti.partitionGenFun_modular`: the transformation displayed above.
* `TauCeti.tendsto_partitionGenFun_exp_neg_div`: `P(e^{-z}) / (√(z / 2π) e^{π² / (6z)})` tends to
  `1` as `Re (1 / z) → ∞`, hence as `z → 0` in any closed cone in the half-plane `Re z > 0`.
* `TauCeti.tendsto_partitionGenFun_exp_neg_pow_div`: the same for `P(e^{-kz})`, `k ≠ 0`.
* `TauCeti.norm_partitionGenFun_exp_neg`, `TauCeti.log_norm_partitionGenFun_exp_neg`: the
  transformation on the real axis and its logarithmic form.
* `TauCeti.norm_partitionGenFun_exp_neg_le_sqrt_mul_exp`:
  `‖P(e^{-t})‖ ≤ √(t / 2π) e^{π² / (6t)}`.
* `TauCeti.log_partitionGenFun_exp_neg_bounds`: the modular estimate of `log P(e^{-t})`.
* `TauCeti.abs_log_norm_partitionGenFun_exp_neg_sub_le`:
  `log P(e^{-t}) = π² / (6t) + ½ log (t / 2π)` up to an error of at most `t / 24`.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Section VIII.6, equations (67), p. 576, and (70), p. 577.
* NIST Digital Library of Mathematical Functions, 27.14.12–27.14.13,
  <https://dlmf.nist.gov/27.14>.

The substitution in the eta function is adapted from B. Braams, `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>), file `COMB/Asymptotics/HardyRamanujan/EulerProduct.lean`.
The bound on the real axis is proved there in the same way, for `0 < t ≤ 1` and with an extra
constant factor, in `COMB/Asymptotics/HardyRamanujan/MinorArc.lean`
(`COMB.norm_inv_eulerProd_ofReal_le`).
-/

public section

open Complex Filter Topology
open scoped Real

namespace TauCeti

/-- The partition generating function has the value `0` at `e^{-z}` for `Re z ≤ 0`, where its series
diverges. -/
private theorem partitionGenFun_exp_neg_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) :
    partitionGenFun (cexp (-z)) = 0 :=
  partitionGenFun_eq_zero_of_one_le_norm <| by
    rwa [Complex.norm_exp, Real.one_le_exp_iff, neg_re, neg_nonneg]

/-- `Re (4π² / z) = 4π² Re (1 / z)`. -/
private theorem re_four_mul_pi_sq_div (z : ℂ) :
    (4 * (π : ℂ) ^ 2 / z).re = 4 * π ^ 2 * (z⁻¹).re := by
  have h : 4 * (π : ℂ) ^ 2 = ((4 * π ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [div_eq_mul_inv, h, re_ofReal_mul]

/-- **The partition generating function and the Dedekind eta function**:
`η(i z / 2π) P(e^{-z}) = e^{-z/24}` for `Re z > 0`. -/
theorem eta_mul_partitionGenFun {z : ℂ} (hz : 0 < z.re) :
    ModularForm.eta (I * z / (2 * π)) * partitionGenFun (cexp (-z)) = cexp (-z / 24) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hq : ‖cexp (-z)‖ < 1 := by
    rwa [Complex.norm_exp, Real.exp_lt_one_iff, neg_re, neg_lt_zero]
  have h1 : 2 * π * I * (I * z / (2 * π)) = -z := by
    field_simp
    simp
  have heta : ModularForm.eta (I * z / (2 * π)) = cexp (-z / 24) * eulerFunction (cexp (-z)) := by
    rw [ModularForm.eta_eq_exp_mul_tprod, h1, eulerFunction_eq_tprod hq]
  rw [heta, mul_assoc, mul_comm (eulerFunction _), partitionGenFun_mul_eulerFunction hq, mul_one]

/-- **The modular transformation of the partition generating function**:
`P(e^{-z}) = √(z / 2π) exp (π² / (6z) - z / 24) P(e^{-4π²/z})`, with the principal square root. For
`Re z ≤ 0` both values of `P` are `0`. -/
theorem partitionGenFun_modular (z : ℂ) :
    partitionGenFun (cexp (-z)) =
      Complex.sqrt (z / (2 * π)) * cexp (π ^ 2 / (6 * z) - z / 24) *
        partitionGenFun (cexp (-(4 * π ^ 2 / z))) := by
  rcases le_or_gt z.re 0 with hz | hz
  · rw [partitionGenFun_exp_neg_of_re_nonpos hz, partitionGenFun_exp_neg_of_re_nonpos, mul_zero]
    rw [re_four_mul_pi_sq_div]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (not_lt.mp (mt Complex.inv_re_pos.mp (not_lt.mpr hz)))
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hw : 0 < (4 * (π : ℂ) ^ 2 / z).re := by
    rw [re_four_mul_pi_sq_div]
    exact mul_pos (by positivity) (Complex.inv_re_pos.mpr hz)
  have hτ : 0 < (I * z / (2 * π)).im := by
    have h : I * z / (2 * π) = ((2 * π)⁻¹ : ℝ) * (I * z) := by
      push_cast
      ring
    rw [h, im_ofReal_mul, I_mul_im]
    positivity
  -- The inversion law of `η` at `τ = i z / 2π`, where `-1 / τ = i (4π² / z) / 2π`.
  have key := ModularForm.eta_neg_one_div hτ
  have hS : -1 / (I * z / (2 * π)) = I * (4 * π ^ 2 / z) / (2 * π) := by
    field_simp
    linear_combination (-4 : ℂ) * I_sq
  have hI : -I * (I * z / (2 * π)) = z / (2 * π) := by
    linear_combination -(z / (2 * π)) * I_sq
  rw [hS, hI] at key
  have h1 := eta_mul_partitionGenFun hz
  have h2 := eta_mul_partitionGenFun hw
  have hne : ModularForm.eta (I * z / (2 * π)) ≠ 0 :=
    _root_.ModularForm.eta_ne_zero hτ
  have hexp : cexp (π ^ 2 / (6 * z) - z / 24) * cexp (-(4 * π ^ 2 / z) / 24) =
      cexp (-z / 24) := by
    rw [← Complex.exp_add]
    congr 1
    field_simp
    ring
  refine mul_left_cancel₀ hne ?_
  rw [h1, ← hexp, ← h2, key]
  ring

/-! ### The behaviour at `q = 1` -/

/-- **The behaviour of the partition generating function at `q = 1`**:
`P(e^{-z}) / (√(z / 2π) e^{π² / (6z)}) → 1` as `Re (1 / z) → ∞`. In a closed cone
`|z| ≤ c Re z` this is the limit `z → 0`. -/
theorem tendsto_partitionGenFun_exp_neg_div {l : Filter ℂ}
    (hl : Tendsto (fun z ↦ (z⁻¹).re) l atTop) :
    Tendsto (fun z ↦ partitionGenFun (cexp (-z)) /
      (Complex.sqrt (z / (2 * π)) * cexp (π ^ 2 / (6 * z)))) l (𝓝 1) := by
  have hz0 : Tendsto (fun z ↦ z) l (𝓝 0) := by
    have h : Tendsto (fun z : ℂ ↦ ‖z⁻¹‖) l atTop := tendsto_atTop_mono (fun z ↦ re_le_norm _) hl
    simpa only [Function.comp_def, inv_inv] using
      tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.1 h)
  -- The factor `e^{-z/24}` tends to `1`, and so does `P(e^{-4π²/z})`, since `e^{-4π²/z} → 0`.
  have h1 : Tendsto (fun z ↦ cexp (-(z / 24))) l (𝓝 1) := by
    have hc : Continuous fun z : ℂ ↦ cexp (-(z / 24)) := by fun_prop
    simpa [Function.comp_def] using (hc.tendsto 0).comp hz0
  have h2 : Tendsto (fun z ↦ partitionGenFun (cexp (-(4 * π ^ 2 / z)))) l (𝓝 1) := by
    have hq : Tendsto (fun z ↦ cexp (-(4 * π ^ 2 / z))) l (𝓝 0) := by
      refine tendsto_exp_comap_re_atBot.comp (tendsto_comap_iff.2 ?_)
      simp only [Function.comp_def, neg_re, re_four_mul_pi_sq_div]
      exact tendsto_neg_atTop_atBot.comp (hl.const_mul_atTop (by positivity))
    exact tendsto_partitionGenFun_zero.comp hq
  have h3 := h1.mul h2
  rw [one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with z hz
  have hz1 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hs : Complex.sqrt (z / (2 * π)) ≠ 0 := by
    simp [Complex.sqrt_eq_zero_iff, hz1, Real.pi_ne_zero]
  rw [partitionGenFun_modular z, sub_eq_add_neg, Complex.exp_add]
  generalize Complex.sqrt (z / (2 * π)) = a at hs ⊢
  field_simp

/-- The behaviour of `P(qᵏ)` at `q = 1`: for `k ≠ 0`, `P(e^{-kz})` divided by
`√k √(z / 2π) e^{π² / (6kz)}` tends to `1` as `Re (1 / z) → ∞`. The factor `√k` is taken out of the
square root `√(kz / 2π)`, so that the square roots of products of such functions can be
combined. -/
theorem tendsto_partitionGenFun_exp_neg_pow_div {l : Filter ℂ}
    (hl : Tendsto (fun z ↦ (z⁻¹).re) l atTop) {k : ℕ} (hk : k ≠ 0) :
    Tendsto (fun z ↦ partitionGenFun (cexp (-z) ^ k) /
      (√k * Complex.sqrt (z / (2 * π)) * cexp (π ^ 2 / (6 * (k * z))))) l (𝓝 1) := by
  have hl' : Tendsto (fun z ↦ (z⁻¹).re) (map (fun z : ℂ ↦ k * z) l) atTop := by
    refine tendsto_map'_iff.2 ((hl.const_mul_atTop
      (inv_pos.2 (Nat.cast_pos.2 hk.bot_lt : (0 : ℝ) < k))).congr fun z ↦ ?_)
    rw [Function.comp_apply, mul_inv, ← ofReal_natCast, ← ofReal_inv, re_ofReal_mul]
  refine ((tendsto_partitionGenFun_exp_neg_div hl').comp tendsto_map).congr fun z ↦ ?_
  rw [Function.comp_apply, ← Complex.exp_natCast_mul, mul_neg, mul_div_assoc, ← ofReal_natCast,
    sqrt_ofReal_mul k.cast_nonneg, sqrt_ofReal_of_nonneg k.cast_nonneg]

/-! ### The real axis -/

/-- **The modular transformation on the real axis**:
`‖P(e^{-t})‖ = √(t / 2π) e^{π² / (6t) - t / 24} ‖P(e^{-4π²/t})‖`. For `t ≤ 0` both sides are
`0`. -/
theorem norm_partitionGenFun_exp_neg (t : ℝ) :
    ‖partitionGenFun (Real.exp (-t))‖ =
      √(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t) - t / 24) *
        ‖partitionGenFun (Real.exp (-(4 * π ^ 2 / t)))‖ := by
  rcases le_or_gt t 0 with ht | ht
  · have h : partitionGenFun (Real.exp (-t)) = 0 := by
      simpa using partitionGenFun_exp_neg_of_re_nonpos (z := t) (by simpa using ht)
    rw [h, norm_zero, Real.sqrt_eq_zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg ht (by positivity)), zero_mul, zero_mul]
  have h := congrArg norm (partitionGenFun_modular (t : ℂ))
  have hsqrt : ‖Complex.sqrt (t / (2 * π))‖ = √(t / (2 * π)) := by
    have hc : ((t / (2 * π) : ℝ) : ℂ) = t / (2 * π) := by push_cast; ring
    rw [← hc, norm_sqrt, Complex.norm_of_nonneg (by positivity)]
  have hexp : ‖cexp (π ^ 2 / (6 * t) - t / 24)‖ = Real.exp (π ^ 2 / (6 * t) - t / 24) := by
    rw [Complex.norm_exp]
    norm_cast
  rw [norm_mul, norm_mul, hsqrt, hexp] at h
  exact_mod_cast h

/-- **The size of the partition generating function on the real axis**:
`‖P(e^{-t})‖ ≤ √(t / 2π) e^{π² / (6t)}`. The right-hand side is the leading term of `P(e^{-t})` as
`t → 0⁺`. For `t ≤ 0` both sides are `0`. -/
theorem norm_partitionGenFun_exp_neg_le_sqrt_mul_exp (t : ℝ) :
    ‖partitionGenFun (Real.exp (-t))‖ ≤ √(t / (2 * π)) * Real.exp (π ^ 2 / (6 * t)) := by
  -- The elementary bound at `4π² / t` is `e^{t / 24}`, which cancels the factor `e^{-t / 24}`.
  have h : π ^ 2 / (6 * (4 * π ^ 2 / t)) = t / 24 := by
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · field_simp
      norm_num
  have hdual := norm_partitionGenFun_exp_neg_le (4 * π ^ 2 / t)
  rw [h] at hdual
  rw [norm_partitionGenFun_exp_neg, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hdual (Real.exp_nonneg _)).trans ?_)
    (Real.sqrt_nonneg _)
  rw [← Real.exp_add, sub_add_cancel]

/-- **The modular transformation on the real axis**, in logarithmic form: for `t ≥ 0`,
`log P(e^{-t}) = π² / (6t) + ½ log (t / 2π) - t / 24 + log P(e^{-4π²/t})`. -/
theorem log_norm_partitionGenFun_exp_neg {t : ℝ} (ht : 0 ≤ t) :
    Real.log ‖partitionGenFun (Real.exp (-t))‖ =
      π ^ 2 / (6 * t) + Real.log (t / (2 * π)) / 2 - t / 24 +
        Real.log ‖partitionGenFun (Real.exp (-(4 * π ^ 2 / t)))‖ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hs : 0 < 4 * π ^ 2 / t := by positivity
  have hP : ‖partitionGenFun (Real.exp (-(4 * π ^ 2 / t)))‖ ≠ 0 := by
    refine norm_ne_zero_iff.2 (partitionGenFun_ne_zero ?_)
    rwa [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff,
      neg_lt_zero]
  rw [norm_partitionGenFun_exp_neg t, Real.log_mul (by positivity) hP, Real.log_mul (by positivity)
    (Real.exp_ne_zero _), Real.log_exp, Real.log_sqrt (by positivity)]
  ring

/-- **The modular estimate of `log P(e^{-t})`**: for `t ≥ 0` and `s = 4π² / t`, the difference
`log P(e^{-t}) - (π² / (6t) + ½ log (t / 2π) - t / 24)` lies between `0` and
`e^{-s} / (1 - e^{-s})²`. -/
theorem log_partitionGenFun_exp_neg_bounds {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ Real.log ‖partitionGenFun (Real.exp (-t))‖ -
        (π ^ 2 / (6 * t) + Real.log (t / (2 * π)) / 2 - t / 24) ∧
      Real.log ‖partitionGenFun (Real.exp (-t))‖ -
          (π ^ 2 / (6 * t) + Real.log (t / (2 * π)) / 2 - t / 24) ≤
        Real.exp (-(4 * π ^ 2 / t)) / (1 - Real.exp (-(4 * π ^ 2 / t))) ^ 2 := by
  rw [log_norm_partitionGenFun_exp_neg ht, add_sub_cancel_left]
  rcases ht.eq_or_lt with rfl | ht
  · simp [partitionGenFun_eq_zero_of_one_le_norm]
  have hx0 := Real.exp_nonneg (-(4 * π ^ 2 / t))
  have hx1 : Real.exp (-(4 * π ^ 2 / t)) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    positivity
  set x := Real.exp (-(4 * π ^ 2 / t))
  have hnorm : ‖(x : ℂ)‖ = x := Complex.norm_of_nonneg hx0
  have h1 : 1 ≤ ‖partitionGenFun x‖ := (partitionGenFun_ofReal hx0 hx1).2.trans (re_le_norm _)
  refine ⟨Real.log_nonneg h1, (Real.log_le_iff_le_exp (one_pos.trans_le h1)).2 ?_⟩
  have h2 := norm_partitionGenFun_sub_one_le (hnorm.trans_lt hx1)
  rw [hnorm] at h2
  have h3 := norm_le_norm_sub_add (partitionGenFun x) 1
  rw [norm_one] at h3
  linarith

/-- **The size of `log P(e^{-t})` up to `O(t)`**: for `t > 0`, the difference
`log P(e^{-t}) - (π² / (6t) + ½ log (t / 2π))` has absolute value at most `t / 24`. For `t = 0`
every term is `0` by convention. -/
theorem abs_log_norm_partitionGenFun_exp_neg_sub_le {t : ℝ} (ht : 0 ≤ t) :
    |Real.log ‖partitionGenFun (Real.exp (-t))‖ -
      (π ^ 2 / (6 * t) + Real.log (t / (2 * π)) / 2)| ≤ t / 24 := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [partitionGenFun_eq_zero_of_one_le_norm]
  have hP : 0 < ‖partitionGenFun (Real.exp (-t))‖ :=
    norm_pos_iff.2 (partitionGenFun_ne_zero (by simpa [Complex.norm_exp] using ht))
  have hle := Real.log_le_log hP (norm_partitionGenFun_exp_neg_le_sqrt_mul_exp t)
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp,
    Real.log_sqrt (by positivity)] at hle
  rw [abs_le]
  constructor <;> linarith [(log_partitionGenFun_exp_neg_bounds ht.le).1]

end TauCeti
