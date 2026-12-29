/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Erf.Log
import TauCeti.Analysis.SpecialFunctions.Erf.Voigt
import TauCeti.Analysis.SpecialFunctions.Erf.Zeros.Basic

/-!
# Asymptotic expansions of the zeros of `erf` and `erfc`

The zeros of `erf` in the open first quadrant and those of `erfc` in the sector `π/2 < ph z < 3π/4`
have, in order of increasing modulus, the expansions DLMF 7.13.1 and 7.13.3. With the index
`n = 0, 1, 2, …`,

`Re zₙ ∼ ±(λ − (μ/4)λ⁻¹ + ((1 − μ + μ²/2)/16)λ⁻³ − ⋯)`,
`Im zₙ ∼ λ + (μ/4)λ⁻¹ + ((1 − μ + μ²/2)/16)λ⁻³ + ⋯`,

where `λ = √((n + 7/8)π)`. For `erf` the sign is `+` and `μ = log (λ√(2π))`; for `erfc` it is `−`
and `μ = log (2λ√(2π))`. Since `μ` grows with `n`, these are expansions with logarithmic weights:
the remainder after `N` terms is `O((1 + |μ|)^N λ^(1 − 2N))`. DLMF's index is `n + 1`.

Both are cases of one expansion, for the solutions of `erfc z = c` in the open first quadrant with
real `c > 0`: the zeros of `erf` are the case `c = 1`, and `z ↦ −conj z` maps the zeros of `erfc` in
the sector onto the case `c = 2`.

## Main definitions

* `TauCeti.Complex.erfZeroCoeff`: the coefficients `1`, `μ/4`, `(1 − μ + μ²/2)/16`.

## Main results

* `TauCeti.Complex.isBigO_sub_sum_of_range_eq_erfc_eq`: the expansion of the solutions of
  `erfc z = c`.
* `TauCeti.Complex.erf_zero_re_isBigO`, `TauCeti.Complex.erf_zero_im_isBigO`: the zeros of `erf`.
* `TauCeti.Complex.erfc_zero_re_isBigO`, `TauCeti.Complex.erfc_zero_im_isBigO`: the zeros of `erfc`.

## Implementation notes

The `n`-th solution satisfies `logErfc z = log c − 2πi(n + 1)` exactly
(`TauCeti.Complex.logErfc_eq_of_range_eq`), so no zeros have to be counted. For `z = (1 + i)λv` this
equation is `2iλ²(v² − 1) = −μ − log v + log (√π z e^{z²} erfc z)`, and the last term is
`−1/(2z²) + O(|z|⁻⁴)`. Two substitutions of the equation in itself give
`z² = 2iλ² − μ + i(1 − μ)/(4λ²) + O((1 + |μ|)²/λ⁴)`. The three-term approximation of `z` has the
same square up to `O((1 + |μ|)³/λ⁴)`, and dividing by the sum of the two points gives the expansion.

## References

* *NIST Digital Library of Mathematical Functions*, [§7.13(i)–(ii)](https://dlmf.nist.gov/7.13),
  equations 7.13.1–7.13.4.
-/

public section

noncomputable section

open Asymptotics Bornology Complex Filter Set
open scoped ComplexConjugate Real Topology

namespace TauCeti.Complex

/-! ### The coefficients -/

/-- The first three coefficients of the expansions DLMF 7.13.1 and 7.13.3 of the zeros of `erf` and
`erfc`: `1`, `μ/4` and `(1 − μ + μ²/2)/16`, as functions of the logarithm `μ`. The value is `0` for
`j ≥ 3`, where DLMF gives no formula. -/
def erfZeroCoeff (j : ℕ) (m : ℝ) : ℝ :=
  match j with
  | 0 => 1
  | 1 => m / 4
  | 2 => (1 - m + m ^ 2 / 2) / 16
  | _ => 0

@[simp]
theorem erfZeroCoeff_zero (m : ℝ) : erfZeroCoeff 0 m = 1 := (rfl)

@[simp]
theorem erfZeroCoeff_one (m : ℝ) : erfZeroCoeff 1 m = m / 4 := (rfl)

@[simp]
theorem erfZeroCoeff_two (m : ℝ) : erfZeroCoeff 2 m = (1 - m + m ^ 2 / 2) / 16 := (rfl)

@[simp]
theorem erfZeroCoeff_add_three (j : ℕ) (m : ℝ) : erfZeroCoeff (j + 3) m = 0 := (rfl)

/-- The coefficient of index `j` is at most `(1 + |μ|)^j` in absolute value. -/
theorem abs_erfZeroCoeff_le (j : ℕ) (m : ℝ) : |erfZeroCoeff j m| ≤ (1 + |m|) ^ j := by
  have hm := abs_nonneg m
  match j with
  | 0 => simp
  | 1 =>
    rw [erfZeroCoeff_one, abs_div, pow_one, abs_of_pos (four_pos : (0 : ℝ) < 4)]
    linarith
  | 2 =>
    rw [erfZeroCoeff_two, abs_le]
    constructor <;> nlinarith [neg_abs_le m, le_abs_self m, sq_abs m]
  | j + 3 =>
    rw [erfZeroCoeff_add_three, abs_zero]
    positivity

/-! ### The logarithm of `√π z e^{z²} erfc z` -/

/-- `log (√π z e^{z²} erfc z) = −1/(2z²) + O(|z|⁻⁴)` in the closed right half-plane. -/
private theorem isBigO_log_mul_faddeeva_add :
    (fun z : ℂ ↦ log (√π * z * faddeeva (I * z)) + 1 / (2 * z ^ 2))
      =O[cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.re}] fun z ↦ (‖z‖ ^ 4)⁻¹ := by
  set l := cobounded ℂ ⊓ 𝓟 {z : ℂ | 0 ≤ z.re}
  set u : ℂ → ℂ := fun z ↦ √π * z * faddeeva (I * z) - 1 with hu
  have hnorm : Tendsto (fun z : ℂ ↦ ‖z‖) l atTop :=
    tendsto_norm_cobounded_atTop.mono_left inf_le_left
  have h2 : (fun z ↦ u z + 1 / (2 * z ^ 2)) =O[l] fun z ↦ (‖z‖ ^ 4)⁻¹ :=
    (isBigO_mul_faddeeva_I_mul_sub_sum 2).congr_left fun z ↦ by
      simp [hu, Finset.sum_range_succ]
      ring
  have h1 : u =O[l] fun z ↦ (‖z‖ ^ 2)⁻¹ := by
    have h3 : (fun z : ℂ ↦ 1 / (2 * z ^ 2)) =O[l] fun z ↦ (‖z‖ ^ 2)⁻¹ :=
      .of_bound 1 (.of_forall fun z ↦ by
        simp only [norm_mul, norm_pow, norm_ofNat, norm_inv, norm_norm, one_mul, one_div, mul_inv]
        exact mul_le_of_le_one_left (by positivity) (by norm_num))
    have h4 : (fun z : ℂ ↦ (‖z‖ ^ 4)⁻¹) =O[l] fun z ↦ (‖z‖ ^ 2)⁻¹ := .of_bound 1 (by
      filter_upwards [hnorm.eventually_ge_atTop 1] with z hz
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hz (by norm_num)))
    exact ((h2.trans h4).sub h3).congr_left fun z ↦ by ring
  have h0 : Tendsto u l (𝓝 0) := h1.trans_tendsto
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hnorm))
  have hlog : (fun z ↦ log (1 + u z) - u z) =O[l] fun z ↦ (‖z‖ ^ 4)⁻¹ := by
    refine ((log_sub_self_isBigO.comp_tendsto h0).trans (h1.pow 2)).congr_right fun z ↦ ?_
    rw [inv_pow, ← pow_mul]
  refine (hlog.add h2).congr_left fun z ↦ ?_
  simp only [hu, add_sub_cancel]
  ring

/-! ### The expansion of a solution of the transcendental equation -/

section Expansion

variable {ι : Type*} {l : Filter ι} {lam mu : ι → ℝ} {v : ι → ℂ}

/-- `λ⁻² ≤ (1 + |μ|)/λ²`. -/
private theorem isBigO_inv_sq :
    (fun i ↦ (lam i ^ 2)⁻¹) =O[l] fun i ↦ (1 + |mu i|) / lam i ^ 2 :=
  .of_bound 1 (.of_forall fun i ↦ by
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      inv_eq_one_div]
    gcongr
    linarith [abs_nonneg (mu i)])

/-- `(1 + |μ|)/λ² → 0` when `μ = O(λ)` and `λ → ∞`. -/
private theorem tendsto_one_add_abs_div_sq (hlam : Tendsto lam l atTop) (hmu : mu =O[l] lam) :
    Tendsto (fun i ↦ (1 + |mu i|) / lam i ^ 2) l (𝓝 0) := by
  have h1 : (fun i ↦ 1 + |mu i|) =O[l] lam :=
    ((isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp hlam))).isBigO).add hmu.norm_left
  refine (h1.mul (isBigO_refl (fun i ↦ (lam i ^ 2)⁻¹) l)).trans_tendsto
    ((tendsto_inv_atTop_zero.comp hlam).congr' ?_)
  filter_upwards [hlam.eventually_gt_atTop 0] with i hi
  simp only [Function.comp_apply]
  field_simp

private theorem one_add_I_sq : (1 + I) ^ 2 = 2 * I := by linear_combination I_sq

private theorem norm_one_add_I_mul_mul_sq (a : ℝ) (b : ℂ) :
    ‖(1 + I) * a * b‖ ^ 2 = 2 * a ^ 2 * ‖b‖ ^ 2 := by
  rw [← norm_pow, mul_pow, mul_pow, one_add_I_sq]
  simp

/-- If `2iλ²(v² − 1) = −μ − log v + log (√π w e^{w²} erfc w)` for `w = (1 + i)λv`, then `|v|² ≥ 1/2`
eventually as `λ → ∞`, by the imaginary parts of the equation. Hence the point `w` tends to infinity
in the right half-plane. -/
private theorem tendsto_mul_cobounded (hlam : Tendsto lam l atTop)
    (hre : ∀ᶠ i in l, 0 < ((1 + I) * lam i * v i).re)
    (heq : ∀ᶠ i in l, 2 * I * lam i ^ 2 * (v i ^ 2 - 1) = -mu i - log (v i) +
      log (√π * ((1 + I) * lam i * v i) * faddeeva (I * ((1 + I) * lam i * v i)))) :
    (∀ᶠ i in l, 1 / 2 ≤ ‖v i‖ ^ 2) ∧
      Tendsto (fun i ↦ (1 + I) * lam i * v i) l (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.re}) := by
  have hv : ∀ᶠ i in l, 1 / 2 ≤ ‖v i‖ ^ 2 := by
    filter_upwards [heq, hlam.eventually_ge_atTop 4] with i hi hl
    have him := congrArg im hi
    have h1 : (2 * I * lam i ^ 2 * (v i ^ 2 - 1)).im = 2 * lam i ^ 2 * ((v i ^ 2).re - 1) := by
      rw [show 2 * I * (lam i : ℂ) ^ 2 * (v i ^ 2 - 1) =
        ((2 * lam i ^ 2 : ℝ) : ℂ) * (I * (v i ^ 2 - 1)) by push_cast; ring, im_ofReal_mul, I_mul_im,
        sub_re, one_re]
    rw [h1, add_im, sub_im, neg_im, ofReal_im, log_im, log_im] at him
    have h2 := abs_le.1 (abs_arg_le_pi (v i))
    have h3 := abs_le.1 (abs_arg_le_pi
      (√π * ((1 + I) * lam i * v i) * faddeeva (I * ((1 + I) * lam i * v i))))
    have h4 : (v i ^ 2).re ≤ ‖v i‖ ^ 2 := (re_le_norm _).trans_eq (norm_pow _ _)
    nlinarith [Real.pi_lt_four, mul_self_nonneg (lam i - 4)]
  refine ⟨hv, tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_,
    tendsto_principal.2 (hre.mono fun _ ↦ le_of_lt)⟩⟩
  refine tendsto_atTop_mono' _ ?_ hlam
  filter_upwards [hv, hlam.eventually_ge_atTop 0] with i hi _
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_one_add_I_mul_mul_sq]
  nlinarith [sq_nonneg (lam i)]

/-- With `w = (1 + i)λv`, `log (√π w e^{w²} erfc w) = −1/(2w²) + O(λ⁻⁴)`, and both terms are
`O(λ⁻²)`. -/
private theorem isBigO_log_mul_faddeeva_comp (hlam : Tendsto lam l atTop)
    (hv : ∀ᶠ i in l, 1 / 2 ≤ ‖v i‖ ^ 2)
    (hw : Tendsto (fun i ↦ (1 + I) * lam i * v i) l (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.re})) :
    (fun i ↦ log (√π * ((1 + I) * lam i * v i) * faddeeva (I * ((1 + I) * lam i * v i))) +
        1 / (2 * ((1 + I) * lam i * v i) ^ 2)) =O[l] (fun i ↦ (lam i ^ 2)⁻¹ ^ 2) ∧
      (fun i ↦ log (√π * ((1 + I) * lam i * v i) * faddeeva (I * ((1 + I) * lam i * v i))))
        =O[l] fun i ↦ (lam i ^ 2)⁻¹ := by
  have hsq : ∀ᶠ i in l, (‖(1 + I) * lam i * v i‖ ^ 2)⁻¹ ≤ (lam i ^ 2)⁻¹ := by
    filter_upwards [hv, hlam.eventually_gt_atTop 0] with i hi hl
    refine inv_anti₀ (by positivity) ?_
    rw [norm_one_add_I_mul_mul_sq]
    nlinarith [sq_nonneg (lam i)]
  have h1 := (isBigO_log_mul_faddeeva_add.comp_tendsto hw).trans
    (.of_bound 1 (hsq.mono fun i hi ↦ by
      rw [Function.comp_apply, show 4 = 2 * 2 from rfl, pow_mul, ← inv_pow, one_mul,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      gcongr) : _ =O[l] fun i ↦ (lam i ^ 2)⁻¹ ^ 2)
  have h2 : (fun i ↦ 1 / (2 * ((1 + I) * lam i * v i) ^ 2)) =O[l] fun i ↦ (lam i ^ 2)⁻¹ :=
    .of_bound 1 (hsq.mono fun i hi ↦ by
      rw [one_div, mul_inv, norm_mul, norm_inv, norm_inv, norm_pow, norm_ofNat, one_mul,
        Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (by positivity) (by norm_num)).trans hi)
  have h3 : (fun i ↦ (lam i ^ 2)⁻¹ ^ 2) =O[l] fun i ↦ (lam i ^ 2)⁻¹ := by
    refine .of_bound 1 ?_
    filter_upwards [hlam.eventually_ge_atTop 1] with i hi
    rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hi)) two_ne_zero
  exact ⟨h1, ((h1.trans h3).sub h2).congr_left fun i ↦ by simp⟩

/-- The first approximation `v² = 1 + O((1 + |μ|)/λ²)`. -/
private theorem isBigO_sq_sub_one (hlam : Tendsto lam l atTop)
    (hv : ∀ᶠ i in l, 1 / 2 ≤ ‖v i‖ ^ 2) {h : ι → ℂ} (hh : h =O[l] fun i ↦ (lam i ^ 2)⁻¹)
    (heq : ∀ᶠ i in l, 2 * I * lam i ^ 2 * (v i ^ 2 - 1) = -mu i - log (v i) + h i) :
    (fun i ↦ v i ^ 2 - 1) =O[l] fun i ↦ (1 + |mu i|) / lam i ^ 2 := by
  have hh0 : Tendsto h l (𝓝 0) := hh.trans_tendsto
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hlam))
  refine .of_bound 9 ?_
  filter_upwards [hv, heq, hlam.eventually_ge_atTop 1,
    hh0.norm.eventually_le_const (by simp : ‖(0 : ℂ)‖ < 1)] with i hvi hi hl hhi
  have hl2 : 1 ≤ lam i ^ 2 := one_le_pow₀ hl
  have hv2 : 1 / 2 ≤ ‖v i‖ := by nlinarith [norm_nonneg (v i)]
  have hv0 : 0 < ‖v i‖ := one_half_pos.trans_le hv2
  have hlog : ‖log (v i)‖ ≤ ‖v i‖ + 2 + π := by
    refine (norm_le_abs_re_add_abs_im _).trans (add_le_add ?_
      (by rw [log_im]; exact abs_arg_le_pi (v i)))
    rw [log_re, abs_le]
    have h1 := Real.log_le_self (inv_nonneg.2 hv0.le)
    have h2 := inv_anti₀ one_half_pos hv2
    rw [Real.log_inv] at h1
    norm_num at h2
    exact ⟨by linarith, by linarith [Real.log_le_self hv0.le]⟩
  have hvle : ‖v i‖ ≤ ‖v i ^ 2 - 1‖ + 2 := by
    have h1 := norm_sub_norm_le (v i ^ 2) 1
    rw [norm_pow, norm_one] at h1
    nlinarith [sq_nonneg (‖v i‖ - 1)]
  have hmain : 2 * lam i ^ 2 * ‖v i ^ 2 - 1‖ ≤ |mu i| + ‖log (v i)‖ + ‖h i‖ := by
    have h1 := congrArg norm hi
    rw [norm_mul, norm_mul, norm_mul, norm_I, norm_ofNat, norm_pow, norm_real, Real.norm_eq_abs,
      sq_abs, mul_one] at h1
    rw [h1]
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans_eq ?_) _)
    rw [norm_neg, norm_real, Real.norm_eq_abs]
  rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, le_div_iff₀ (by positivity)]
  nlinarith [Real.pi_lt_four, abs_nonneg (mu i), norm_nonneg (v i ^ 2 - 1)]

/-- `v − 1` and `log v` are `O((1 + |μ|)/λ²)`, and they agree up to the square of this error. -/
private theorem isBigO_log_sub (hlam : Tendsto lam l atTop) (hmu : mu =O[l] lam)
    (hvre : ∀ᶠ i in l, 0 < (v i).re)
    (hv : (fun i ↦ v i ^ 2 - 1) =O[l] fun i ↦ (1 + |mu i|) / lam i ^ 2) :
    (fun i ↦ v i - 1) =O[l] (fun i ↦ (1 + |mu i|) / lam i ^ 2) ∧
      (fun i ↦ log (v i)) =O[l] (fun i ↦ (1 + |mu i|) / lam i ^ 2) ∧
      (fun i ↦ log (v i) - (v i - 1)) =O[l] fun i ↦ ((1 + |mu i|) / lam i ^ 2) ^ 2 := by
  have h0 := tendsto_one_add_abs_div_sq hlam hmu
  have h1 : (fun i ↦ v i - 1) =O[l] fun i ↦ (1 + |mu i|) / lam i ^ 2 := by
    refine (IsBigO.of_bound 1 (hvre.mono fun i hi ↦ ?_)).trans hv
    rw [one_mul, show v i ^ 2 - 1 = (v i - 1) * (v i + 1) by ring, norm_mul]
    refine le_mul_of_one_le_right (norm_nonneg _) (le_trans ?_ (re_le_norm _))
    rw [add_re, one_re]
    linarith
  have h2 : (fun i ↦ log (v i) - (v i - 1)) =O[l] fun i ↦ ((1 + |mu i|) / lam i ^ 2) ^ 2 :=
    ((log_sub_self_isBigO.comp_tendsto (h1.trans_tendsto h0)).trans (h1.pow 2)).congr_left
      fun i ↦ by simp
  have h3 : (fun i ↦ ((1 + |mu i|) / lam i ^ 2) ^ 2) =O[l] fun i ↦ (1 + |mu i|) / lam i ^ 2 :=
    ((h0.isBigO_one ℝ).mul (isBigO_refl _ l)).congr (fun _ ↦ (sq _).symm) fun _ ↦ one_mul _
  exact ⟨h1, ((h2.trans h3).add h1).congr_left fun i ↦ by ring, h2⟩

/-- The second approximation: `w = (1 + i)λv` satisfies
`w² = 2iλ² − μ + i(1 − μ)/(4λ²) + O((1 + |μ|)²/λ⁴)`. -/
private theorem isBigO_sq_sub (hlam : Tendsto lam l atTop) (hmu : mu =O[l] lam)
    (hre : ∀ᶠ i in l, 0 < ((1 + I) * lam i * v i).re) (hvre : ∀ᶠ i in l, 0 < (v i).re)
    (heq : ∀ᶠ i in l, 2 * I * lam i ^ 2 * (v i ^ 2 - 1) = -mu i - log (v i) +
      log (√π * ((1 + I) * lam i * v i) * faddeeva (I * ((1 + I) * lam i * v i)))) :
    (fun i ↦ ((1 + I) * lam i * v i) ^ 2 -
        (2 * I * lam i ^ 2 - mu i + I * (1 - mu i) / (4 * lam i ^ 2)))
      =O[l] fun i ↦ ((1 + |mu i|) / lam i ^ 2) ^ 2 := by
  obtain ⟨hv, hw⟩ := tendsto_mul_cobounded hlam hre heq
  obtain ⟨hH2, hH1⟩ := isBigO_log_mul_faddeeva_comp hlam hv hw
  have hb : (fun i ↦ (lam i ^ 2)⁻¹) =O[l] fun i ↦ (1 + |mu i|) / lam i ^ 2 := isBigO_inv_sq
  have hsq := isBigO_sq_sub_one hlam hv hH1 heq
  obtain ⟨hv1, hlog1, hlog⟩ := isBigO_log_sub hlam hmu hvre hsq
  -- `v − 1 = iμ/(4λ²)` up to the square of the first error
  have hA : (fun i ↦ (lam i ^ 2 : ℂ)⁻¹ * (-log (v i) +
      log (√π * ((1 + I) * lam i * v i) * faddeeva (I * ((1 + I) * lam i * v i)))))
      =O[l] fun i ↦ ((1 + |mu i|) / lam i ^ 2) ^ 2 := by
    refine ((isBigO_ofReal_left.2 hb).mul (hlog1.neg_left.add (hH1.trans hb))).congr
      (fun i ↦ by push_cast; rfl) fun i ↦ (sq _).symm
  have hB : (fun i ↦ (lam i ^ 2 : ℂ)⁻¹ * ((v i ^ 2)⁻¹ * (v i ^ 2 - 1)))
      =O[l] fun i ↦ ((1 + |mu i|) / lam i ^ 2) ^ 2 := by
    have hinv : (fun i ↦ (v i ^ 2)⁻¹) =O[l] fun _ ↦ (1 : ℝ) := .of_bound 2 (hv.mono fun i hi ↦ by
      rw [norm_inv, norm_pow, norm_one, mul_one]
      simpa using inv_anti₀ one_half_pos hi)
    refine ((isBigO_ofReal_left.2 hb).mul (hinv.mul hsq)).congr
      (fun i ↦ by push_cast; rfl) fun i ↦ ?_
    rw [one_mul, ← sq]
  refine ((((hlog.neg_left.add ((hv1.pow 2).const_mul_left (1 / 2))).add
    (hA.const_mul_left (I / 4))).add (hH2.trans (hb.pow 2))).add
      (hB.const_mul_left (-I / 4))).congr' ?_ .rfl
  filter_upwards [heq, hv, hlam.eventually_gt_atTop 0] with i hi hvi hl
  have hl0 : (lam i : ℂ) ≠ 0 := ofReal_ne_zero.2 hl.ne'
  have hv0 : v i ≠ 0 := by
    rintro h
    norm_num [h] at hvi
  have hq : 1 / (2 * ((1 + I) * lam i * v i) ^ 2) = -I / (4 * lam i ^ 2 * v i ^ 2) := by
    rw [mul_pow, mul_pow, one_add_I_sq]
    field_simp
    linear_combination 4 * I_sq
  rw [hq, mul_pow, mul_pow, one_add_I_sq]
  set L := log (√π * ((1 + I) * lam i * v i) * faddeeva (I * ((1 + I) * lam i * v i)))
  have hL : L = 2 * I * lam i ^ 2 * (v i ^ 2 - 1) + mu i + log (v i) := by rw [hi]; ring
  rw [hL]
  field_simp
  linear_combination (4 * v i ^ 4 * lam i ^ 2 - 4 * v i ^ 2 * lam i ^ 2) * I_sq

/-- The sum of the first three terms of the expansion, with `λ = a` and `μ = m`. -/
private def erfZeroApprox (a m : ℝ) : ℂ :=
  (1 + I) * a + (-1 + I) * (erfZeroCoeff 1 m / a) + (1 + I) * (erfZeroCoeff 2 m / a ^ 3)

/-- `erfZeroApprox` in the form of the public statements. -/
private theorem erfZeroApprox_eq_sum (a m : ℝ) : erfZeroApprox a m = ∑ j ∈ Finset.range 3,
    ((erfZeroCoeff j m * a ^ (1 - 2 * (j : ℤ)) : ℝ) : ℂ) * ((-1) ^ j + I) := by
  rw [erfZeroApprox, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    erfZeroCoeff_zero, show (1 - 2 * ((0 : ℕ) : ℤ)) = 1 by norm_num,
    show (1 - 2 * ((1 : ℕ) : ℤ)) = -1 by norm_num,
    show (1 - 2 * ((2 : ℕ) : ℤ)) = -(3 : ℕ) by norm_num, zpow_one, zpow_neg_one, zpow_neg,
    zpow_natCast]
  push_cast
  ring

/-- The approximation stays away from the imaginary axis: its real part is at least `λ/2`. -/
private theorem half_le_re_erfZeroApprox {a m : ℝ} (ha : 0 < a) (hm : 1 + |m| ≤ a ^ 2) :
    a / 2 ≤ (erfZeroApprox a m).re := by
  have h1 : (erfZeroApprox a m).re = a - m / 4 / a + (1 - m + m ^ 2 / 2) / 16 / a ^ 3 := by
    simp only [erfZeroApprox, ← ofReal_pow, ← ofReal_div, add_re, re_mul_ofReal, neg_re, one_re,
      I_re, erfZeroCoeff_one, erfZeroCoeff_two]
    ring
  have h2 : 0 ≤ (1 - m + m ^ 2 / 2) / 16 / a ^ 3 := by
    have : 0 ≤ 1 - m + m ^ 2 / 2 := by nlinarith [sq_nonneg (m - 1)]
    positivity
  have h3 : m / 4 / a ≤ a / 2 := by
    rw [div_le_iff₀ ha]
    nlinarith [le_abs_self m]
  linarith

/-- The approximation of `w` with all three coefficients squares to that of `w²`, up to
`O((1 + |μ|)³/λ⁴)`. -/
private theorem norm_sub_sq_le {a m : ℝ} (ha : 0 < a) (hm : 1 + |m| ≤ a ^ 2) :
    ‖(2 * I * a ^ 2 - m + I * (1 - m) / (4 * a ^ 2)) - erfZeroApprox a m ^ 2‖ ≤
      3 * ((1 + |m|) ^ 3 / a ^ 4) := by
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha.ne'
  set A : ℝ := erfZeroCoeff 2 m with hA
  have hAle : |A| ≤ (1 + |m|) ^ 2 := abs_erfZeroCoeff_le 2 m
  have hAc : (A : ℂ) = (1 - m + m ^ 2 / 2) / 16 := by
    rw [hA, erfZeroCoeff_two]
    push_cast
    ring
  have h : (2 * I * a ^ 2 - m + I * (1 - m) / (4 * a ^ 2)) - erfZeroApprox a m ^ 2 =
      ((m * A / a ^ 4 : ℝ) : ℂ) - ((2 * A ^ 2 / a ^ 6 : ℝ) : ℂ) * I := by
    push_cast [erfZeroApprox, erfZeroCoeff_one]
    rw [← hA, hAc]
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  have h1 : |m * A / a ^ 4| ≤ (1 + |m|) ^ 3 / a ^ 4 := by
    rw [abs_div, abs_of_pos (pow_pos ha 4), abs_mul, pow_succ' (1 + |m|)]
    gcongr
    linarith
  have h2 : |2 * A ^ 2 / a ^ 6| ≤ 2 * ((1 + |m|) ^ 3 / a ^ 4) := by
    rw [abs_of_nonneg (by positivity), ← mul_div_assoc, div_le_div_iff₀ (by positivity)
      (by positivity)]
    have h3 : A ^ 2 ≤ ((1 + |m|) ^ 2) ^ 2 := sq_le_sq' (abs_le.1 hAle).1 (abs_le.1 hAle).2
    calc 2 * A ^ 2 * a ^ 4 ≤ 2 * ((1 + |m|) ^ 2) ^ 2 * a ^ 4 := by gcongr
      _ = 2 * (1 + |m|) ^ 3 * a ^ 4 * (1 + |m|) := by ring
      _ ≤ 2 * (1 + |m|) ^ 3 * a ^ 4 * a ^ 2 := by gcongr
      _ = _ := by ring
  rw [h]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

/-- The third approximation: the expansion of `w = (1 + i)λv` itself. -/
private theorem isBigO_sub (hlam : Tendsto lam l atTop) (hmu : mu =O[l] lam)
    (hre : ∀ᶠ i in l, 0 < ((1 + I) * lam i * v i).re)
    (hsq : (fun i ↦ ((1 + I) * lam i * v i) ^ 2 -
        (2 * I * lam i ^ 2 - mu i + I * (1 - mu i) / (4 * lam i ^ 2)))
      =O[l] fun i ↦ ((1 + |mu i|) / lam i ^ 2) ^ 2) :
    (fun i ↦ (1 + I) * lam i * v i - erfZeroApprox (lam i) (mu i))
      =O[l] fun i ↦ (1 + |mu i|) ^ 3 / lam i ^ 5 := by
  set p : ι → ℂ := fun i ↦ erfZeroApprox (lam i) (mu i)
  have hsmall : ∀ᶠ i in l, 1 + |mu i| ≤ lam i ^ 2 := by
    filter_upwards [(tendsto_one_add_abs_div_sq hlam hmu).eventually_le_const one_pos,
      hlam.eventually_gt_atTop 0] with i hi hl
    rwa [div_le_one (by positivity)] at hi
  -- the difference of the squares
  have h1 : (fun i ↦ ((1 + I) * lam i * v i) ^ 2 - p i ^ 2) =O[l]
      fun i ↦ (1 + |mu i|) ^ 3 / lam i ^ 4 := by
    have h2 : (fun i ↦ ((1 + |mu i|) / lam i ^ 2) ^ 2) =O[l]
        fun i ↦ (1 + |mu i|) ^ 3 / lam i ^ 4 := .of_bound 1 (.of_forall fun i ↦ by
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        div_pow, ← pow_mul, show 2 * 2 = 4 from rfl]
      exact div_le_div_of_nonneg_right
        (pow_le_pow_right₀ (by linarith [abs_nonneg (mu i)]) (by norm_num)) (by positivity))
    refine ((hsq.trans h2).add (IsBigO.of_bound 3 ?_ : (fun i ↦ (2 * I * lam i ^ 2 - mu i +
      I * (1 - mu i) / (4 * lam i ^ 2)) - p i ^ 2) =O[l] _)).congr_left fun i ↦ by ring
    filter_upwards [hsmall, hlam.eventually_gt_atTop 0] with i hi hl
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_sub_sq_le hl hi
  -- the sum of the two points is at least `λ/2`
  refine (IsBigO.of_bound 2 ?_ : _ =O[l] fun i ↦ (((lam i)⁻¹ : ℝ) : ℂ) *
    (((1 + I) * lam i * v i) ^ 2 - p i ^ 2)).trans
      (((isBigO_ofReal_left.2 (isBigO_refl (fun i ↦ (lam i)⁻¹) l)).mul h1).trans
      (.of_bound 1 (.of_forall fun i ↦ ?_)))
  · filter_upwards [hre, hsmall, hlam.eventually_gt_atTop 0] with i hi hs hl
    have hpre : lam i / 2 ≤ (p i).re := half_le_re_erfZeroApprox hl hs
    have h6 : lam i / 2 ≤ ‖(1 + I) * lam i * v i + p i‖ := by
      refine le_trans ?_ (re_le_norm _)
      rw [add_re]
      linarith
    rw [sq_sub_sq, norm_mul, norm_mul, norm_real, norm_inv, Real.norm_of_nonneg hl.le,
      ← mul_assoc, ← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [mul_assoc, ← div_eq_inv_mul, ← mul_div_assoc, one_le_div hl]
    linarith
  · rw [one_mul, inv_mul_eq_div, div_div, ← pow_succ]

/-- The remainder scale `(1 + |μ|)^N λ^(1 − 2N)` decreases in order as `N` grows. -/
private theorem isBigO_pow_mul_zpow (hlam : Tendsto lam l atTop) (hmu : mu =O[l] lam) {N j : ℕ}
    (hNj : N ≤ j) :
    (fun i ↦ (1 + |mu i|) ^ j * lam i ^ (1 - 2 * (j : ℤ)))
      =O[l] fun i ↦ (1 + |mu i|) ^ N * lam i ^ (1 - 2 * (N : ℤ)) := by
  refine .of_bound 1 ?_
  filter_upwards [(tendsto_one_add_abs_div_sq hlam hmu).eventually_le_const one_pos,
    hlam.eventually_gt_atTop 0] with i hi hl
  have hpow (k : ℕ) : (1 + |mu i|) ^ k * lam i ^ (1 - 2 * (k : ℤ)) =
      lam i * ((1 + |mu i|) / lam i ^ 2) ^ k := by
    rw [zpow_sub₀ hl.ne', zpow_one, zpow_mul, div_pow]
    norm_cast
    ring
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hpow, hpow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hi hNj) hl.le

/-- The terms of index at least `N` are absorbed in the remainder for `N` terms. -/
private theorem isBigO_term (hlam : Tendsto lam l atTop) (hmu : mu =O[l] lam) {N j : ℕ}
    (hNj : N ≤ j) :
    (fun i ↦ ((erfZeroCoeff j (mu i) * lam i ^ (1 - 2 * (j : ℤ)) : ℝ) : ℂ) * ((-1) ^ j + I))
      =O[l] fun i ↦ (1 + |mu i|) ^ N * lam i ^ (1 - 2 * (N : ℤ)) := by
  refine (IsBigO.of_bound 2 (.of_forall fun i ↦ ?_)).trans (isBigO_pow_mul_zpow hlam hmu hNj)
  have h1 : ‖(-1 : ℂ) ^ j + I‖ ≤ 2 := (norm_add_le _ _).trans (by simp; norm_num)
  rw [norm_mul, norm_real, norm_mul, norm_mul, Real.norm_eq_abs, mul_comm,
    Real.norm_of_nonneg (by positivity : 0 ≤ (1 + |mu i|) ^ j)]
  gcongr
  exact abs_erfZeroCoeff_le j _

end Expansion

/-! ### The solutions of `erfc z = c` -/

/-- In the open first quadrant, `logErfc w = log c − 2πi(n + 1)` is the transcendental equation
`2iλ²(v² − 1) = −μ − log v + log (√π w e^{w²} erfc w)` for `w = (1 + i)λv`, where
`λ² = (n + 7/8)π` and `μ = log (cλ√(2π))`. -/
private theorem mul_sq_sub_one_eq {c a : ℝ} (hc : 0 < c) (ha : 0 < a) {n : ℕ}
    (han : a ^ 2 = (n + 1 - 1 / 8) * π) {v : ℂ} (hv : 0 < v.re)
    (hw : 0 < ((1 + I) * a * v).re)
    (h : logErfc ((1 + I) * a * v) = Real.log c - 2 * π * (n + 1) * I) :
    2 * I * a ^ 2 * (v ^ 2 - 1) = -Real.log (c * a * √(2 * π)) - log v +
      log (√π * ((1 + I) * a * v) * faddeeva (I * ((1 + I) * a * v))) := by
  have hπ : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hW : 0 < (faddeeva (I * ((1 + I) * a * v))).re :=
    faddeeva_re_pos (by rw [I_mul_im]; exact hw.le)
  have hre : 0 < ((1 + I) * a : ℂ).re := by simpa using ha
  have hlog1 : log ((1 + I) * a) = Real.log (a * √2) + π / 4 * I := by
    have h1 : (1 + I) * a = ((a * √2 : ℝ) : ℂ) * cexp ((π / 4 : ℝ) * I) := by
      rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      push_cast
      linear_combination (-(1 + I) * a / 2) * Complex.sq_ofReal_sqrt_two
    rw [h1, log_ofReal_mul (by positivity) (Complex.exp_ne_zero _), log_exp]
    · push_cast
      ring
    all_goals
      simp
      linarith [Real.pi_pos]
  have hlog : log (√π * ((1 + I) * a * v) * faddeeva (I * ((1 + I) * a * v))) =
      Real.log √π + (Real.log (a * √2) + π / 4 * I + log v) +
        log (faddeeva (I * ((1 + I) * a * v))) := by
    rw [log_mul_of_re_pos (by rw [re_ofReal_mul]; positivity) hW,
      log_mul_of_re_pos (by simpa using hπ) hw, log_mul_of_re_pos hre hv, hlog1,
      ← ofReal_log hπ.le]
  have hmu : Real.log (c * a * √(2 * π)) = Real.log c + Real.log (a * √2) + Real.log √π := by
    rw [Real.sqrt_mul zero_le_two, ← Real.log_mul hc.ne' (by positivity),
      ← Real.log_mul (by positivity) hπ.ne']
    ring_nf
  have hanC : (a : ℂ) ^ 2 = (n + 1 - 1 / 8) * π := by
    rw [← ofReal_pow, han]
    push_cast
    ring
  rw [logErfc_def, mul_pow, mul_pow, one_add_I_sq] at h
  rw [hlog, hmu]
  push_cast
  linear_combination -h - 2 * I * hanC

/-- For `λₙ = √((n + 7/8)π)` and `μₙ = log (cλₙ√(2π))`, `λₙ → ∞` and `μₙ = O(λₙ)`. -/
private theorem tendsto_atTop_and_isBigO {c : ℝ} (hc : 0 < c) {lam mu : ℕ → ℝ}
    (hlam : ∀ n, lam n = √((n + 1 - 1 / 8) * π)) (hlam0 : ∀ n, 0 < lam n)
    (hmu : ∀ n, mu n = Real.log (c * lam n * √(2 * π))) :
    Tendsto lam atTop atTop ∧ mu =O[atTop] lam := by
  have hlamT : Tendsto lam atTop atTop := by
    rw [funext hlam]
    refine Real.tendsto_sqrt_atTop.comp (Tendsto.atTop_mul_const Real.pi_pos ?_)
    exact tendsto_atTop_add_const_right _ _
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h : mu = fun n ↦ Real.log (c * √(2 * π)) + Real.log (lam n) := funext fun n ↦ by
    rw [hmu, ← Real.log_mul (by positivity) (hlam0 n).ne']
    ring_nf
  rw [h]
  exact ⟨hlamT, (isLittleO_const_left.2 (.inr (tendsto_norm_atTop_atTop.comp hlamT))).isBigO.add
    (Real.isLittleO_log_id_atTop.comp_tendsto hlamT).isBigO⟩

/-- **The solutions of `erfc z = c` in the open first quadrant, for large modulus**, where `c > 0`
is real. For every enumeration `z₀, z₁, …` by nondecreasing modulus, with
`λ = √((n + 7/8)π)` and `μ = log (cλ√(2π))`,

`zₙ = (1 + i)λ − (1 − i)μ/(4λ) + (1 + i)(1 − μ + μ²/2)/(16λ³) + O((1 + |μ|)³/λ⁵)`,

and the truncations of this expansion after `N ≤ 3` terms have remainder
`O((1 + |μ|)^N λ^(1 − 2N))`. The index `n = 0` is the first solution. -/
theorem isBigO_sub_sum_of_range_eq_erfc_eq {c : ℝ} (hc : 0 < c) {z : ℕ → ℂ}
    (hinj : Function.Injective z) (hmono : Monotone fun n ↦ ‖z n‖)
    (hrange : range z = {ζ : ℂ | erfc ζ = c ∧ 0 < ζ.re ∧ 0 < ζ.im}) {lam mu : ℕ → ℝ}
    (hlam : ∀ n, lam n = √((n + 1 - 1 / 8) * π))
    (hmu : ∀ n, mu n = Real.log (c * lam n * √(2 * π))) {N : ℕ} (hN : N ≤ 3) :
    (fun n ↦ z n - ∑ j ∈ Finset.range N,
        ((erfZeroCoeff j (mu n) * lam n ^ (1 - 2 * (j : ℤ)) : ℝ) : ℂ) * ((-1) ^ j + I))
      =O[atTop] fun n ↦ (1 + |mu n|) ^ N * lam n ^ (1 - 2 * (N : ℤ)) := by
  have hpos (n : ℕ) : 0 < (n + 1 - 1 / 8 : ℝ) * π :=
    mul_pos (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]) Real.pi_pos
  have hlam0 (n : ℕ) : 0 < lam n := by rw [hlam]; exact Real.sqrt_pos.2 (hpos n)
  have hlamsq (n : ℕ) : lam n ^ 2 = (n + 1 - 1 / 8) * π := by rw [hlam, Real.sq_sqrt (hpos n).le]
  obtain ⟨hlamT, hmuO⟩ := tendsto_atTop_and_isBigO hc hlam hlam0 hmu
  set v : ℕ → ℂ := fun n ↦ z n / ((1 + I) * lam n)
  have h1I : (1 + I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg re h
  have hzv (n : ℕ) : (1 + I) * lam n * v n = z n :=
    mul_div_cancel₀ _ (mul_ne_zero h1I (ofReal_ne_zero.2 (hlam0 n).ne'))
  have hz (n : ℕ) : 0 < (z n).re ∧ 0 < (z n).im := by
    have h := mem_range_self (f := z) n
    rw [hrange] at h
    exact h.2
  have hvre (n : ℕ) : 0 < (v n).re := by
    have h1 := congrArg re (hzv n)
    have h2 := congrArg im (hzv n)
    simp only [mul_re, mul_im, add_re, add_im, one_re, one_im, I_re, I_im, ofReal_re,
      ofReal_im] at h1 h2
    have h3 := (hz n).1
    have h4 := (hz n).2
    have h5 := hlam0 n
    by_contra! h
    nlinarith
  have hre (n : ℕ) : 0 < ((1 + I) * lam n * v n).re := by rw [hzv]; exact (hz n).1
  have heq (n : ℕ) := mul_sq_sub_one_eq hc (hlam0 n) (hlamsq n) (hvre n) (hre n)
    (by rw [hzv]; exact logErfc_eq_of_range_eq hc hinj hmono hrange n)
  simp only [← hmu] at heq
  have h3 := isBigO_sub hlamT hmuO (.of_forall hre)
    (isBigO_sq_sub hlamT hmuO (.of_forall hre) (.of_forall hvre) (.of_forall heq))
  have h4 : (fun n ↦ z n - ∑ j ∈ Finset.range 3,
      ((erfZeroCoeff j (mu n) * lam n ^ (1 - 2 * (j : ℤ)) : ℝ) : ℂ) * ((-1) ^ j + I))
      =O[atTop] fun n ↦ (1 + |mu n|) ^ 3 * lam n ^ (1 - 2 * ((3 : ℕ) : ℤ)) := by
    refine h3.congr (fun n ↦ ?_) fun n ↦ ?_
    · rw [hzv, erfZeroApprox_eq_sum]
    · rw [show (1 - 2 * ((3 : ℕ) : ℤ)) = -(5 : ℕ) by norm_num, zpow_neg, zpow_natCast,
        div_eq_mul_inv]
  have h5 := IsBigO.sum (s := Finset.Ico N 3) fun j hj ↦
    isBigO_term hlamT hmuO (Finset.mem_Ico.1 hj).1
  refine ((h4.trans (isBigO_pow_mul_zpow hlamT hmuO hN)).add h5).congr_left fun n ↦ ?_
  rw [← Finset.sum_range_add_sum_Ico _ hN, Finset.sum_apply]
  ring

/-! ### The zeros of `erf` and `erfc` -/

/-- The expansion of `isBigO_sub_sum_of_range_eq_erfc_eq` for the real parts and for the imaginary
parts. -/
private theorem isBigO_re_im_of_range_eq_erfc_eq {c : ℝ} (hc : 0 < c) {z : ℕ → ℂ}
    (hinj : Function.Injective z) (hmono : Monotone fun n ↦ ‖z n‖)
    (hrange : range z = {ζ : ℂ | erfc ζ = c ∧ 0 < ζ.re ∧ 0 < ζ.im}) {lam mu : ℕ → ℝ}
    (hlam : ∀ n, lam n = √((n + 1 - 1 / 8) * π))
    (hmu : ∀ n, mu n = Real.log (c * lam n * √(2 * π))) {N : ℕ} (hN : N ≤ 3) :
    (fun n ↦ (z n).re - ∑ j ∈ Finset.range N,
        (-1) ^ j * erfZeroCoeff j (mu n) * lam n ^ (1 - 2 * (j : ℤ)))
        =O[atTop] (fun n ↦ (1 + |mu n|) ^ N * lam n ^ (1 - 2 * (N : ℤ))) ∧
      (fun n ↦ (z n).im - ∑ j ∈ Finset.range N,
        erfZeroCoeff j (mu n) * lam n ^ (1 - 2 * (j : ℤ)))
        =O[atTop] fun n ↦ (1 + |mu n|) ^ N * lam n ^ (1 - 2 * (N : ℤ)) := by
  have h := isBigO_sub_sum_of_range_eq_erfc_eq hc hinj hmono hrange hlam hmu hN
  have hcast (j : ℕ) : ((-1) ^ j + I : ℂ) = (((-1) ^ j : ℝ) : ℂ) + I := by push_cast; rfl
  constructor
  · refine ((reCLM.isBigO_comp _ _).trans h).congr_left fun n ↦ ?_
    simp only [reCLM_apply, sub_re, re_sum, re_ofReal_mul, hcast, add_re, ofReal_re, I_re, add_zero]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · refine ((imCLM.isBigO_comp _ _).trans h).congr_left fun n ↦ ?_
    simp only [imCLM_apply, sub_im, im_sum, im_ofReal_mul, hcast, add_im, ofReal_im, I_im, zero_add,
      mul_one]

/-- The zeros of `erf` in the open first quadrant are the solutions of `erfc z = 1` there. -/
private theorem range_eq_erfc_eq_one {z : ℕ → ℂ}
    (hrange : range z = {ζ : ℂ | erf ζ = 0 ∧ 0 < ζ.re ∧ 0 < ζ.im}) :
    range z = {ζ : ℂ | erfc ζ = (1 : ℝ) ∧ 0 < ζ.re ∧ 0 < ζ.im} := by
  simpa only [erfc_def, ofReal_one, sub_eq_self] using hrange

/-- The reflection `z ↦ −conj z` maps the zeros of `erfc` in the sector `π/2 < ph z < 3π/4` onto the
solutions of `erfc z = 2` in the open first quadrant. -/
private theorem range_neg_conj_eq_erfc_eq_two {z : ℕ → ℂ}
    (hrange : range z = {ζ : ℂ | erfc ζ = 0 ∧ π / 2 < arg ζ ∧ arg ζ < 3 * π / 4}) :
    range (fun n ↦ -conj (z n)) = {ζ : ℂ | erfc ζ = (2 : ℝ) ∧ 0 < ζ.re ∧ 0 < ζ.im} := by
  have hset (ζ : ℂ) : (erfc ζ = 0 ∧ π / 2 < arg ζ ∧ arg ζ < 3 * π / 4) ↔
      erfc ζ = 0 ∧ ζ.re < 0 ∧ 0 < ζ.im := by
    refine and_congr_right fun h ↦ ⟨fun ⟨h1, _⟩ ↦ ?_, fun ⟨_, h2⟩ ↦ ?_⟩
    · have h3 : 0 < arg ζ := (by positivity : 0 < π / 2).trans h1
      have h4 : ζ.re < 0 := not_le.1 fun h' ↦
        ((le_abs_self _).trans (abs_arg_le_pi_div_two_iff.2 h')).not_gt h1
      refine ⟨h4, (arg_nonneg_iff.1 h3.le).lt_of_ne fun h5 ↦ ?_⟩
      have := arg_eq_pi_iff.2 ⟨h4, h5.symm⟩
      linarith [Real.pi_pos]
    · have h3 := abs_arg_mem_Ioo_of_erfc_eq_zero h
      rwa [abs_of_nonneg (arg_nonneg_iff.2 h2.le)] at h3
  rw [range_comp' (fun ζ ↦ -conj ζ) z, hrange]
  ext ζ
  simp only [mem_image, Set.mem_ofPred_eq, hset]
  constructor
  · rintro ⟨ζ, ⟨h, h1, h2⟩, rfl⟩
    exact ⟨by simp [erfc_conj, h], by simpa using h1, by simpa using h2⟩
  · rintro ⟨h, h1, h2⟩
    exact ⟨-conj ζ, ⟨by simp [erfc_conj, h, conj_ofNat], by simpa using h1, by simpa using h2⟩,
      by simp⟩

/-- **The real parts of the zeros of `erf`** (DLMF 7.13.1). For every enumeration `z₀, z₁, …` by
nondecreasing modulus of the zeros in the open first quadrant, with `λ = √((n + 7/8)π)` and
`μ = log (λ√(2π))`,

`Re zₙ ∼ λ − (μ/4)λ⁻¹ + ((1 − μ + μ²/2)/16)λ⁻³ − ⋯`,

with remainder `O((1 + |μ|)^N λ^(1 − 2N))` after `N ≤ 3` terms. DLMF's index is `n + 1`. -/
theorem erf_zero_re_isBigO {z : ℕ → ℂ} (hinj : Function.Injective z)
    (hmono : Monotone fun n ↦ ‖z n‖)
    (hrange : range z = {ζ : ℂ | erf ζ = 0 ∧ 0 < ζ.re ∧ 0 < ζ.im}) {lam mu : ℕ → ℝ}
    (hlam : ∀ n, lam n = √((n + 1 - 1 / 8) * π))
    (hmu : ∀ n, mu n = Real.log (lam n * √(2 * π))) {N : ℕ} (hN : N ≤ 3) :
    (fun n ↦ (z n).re - ∑ j ∈ Finset.range N,
        (-1) ^ j * erfZeroCoeff j (mu n) * lam n ^ (1 - 2 * (j : ℤ)))
      =O[atTop] fun n ↦ (1 + |mu n|) ^ N * lam n ^ (1 - 2 * (N : ℤ)) :=
  (isBigO_re_im_of_range_eq_erfc_eq one_pos hinj hmono (range_eq_erfc_eq_one hrange) hlam
    (by simpa only [one_mul] using hmu) hN).1

/-- **The imaginary parts of the zeros of `erf`** (DLMF 7.13.1). For every enumeration `z₀, z₁, …`
by nondecreasing modulus of the zeros in the open first quadrant, with `λ = √((n + 7/8)π)` and
`μ = log (λ√(2π))`,

`Im zₙ ∼ λ + (μ/4)λ⁻¹ + ((1 − μ + μ²/2)/16)λ⁻³ + ⋯`,

with remainder `O((1 + |μ|)^N λ^(1 − 2N))` after `N ≤ 3` terms. DLMF's index is `n + 1`. -/
theorem erf_zero_im_isBigO {z : ℕ → ℂ} (hinj : Function.Injective z)
    (hmono : Monotone fun n ↦ ‖z n‖)
    (hrange : range z = {ζ : ℂ | erf ζ = 0 ∧ 0 < ζ.re ∧ 0 < ζ.im}) {lam mu : ℕ → ℝ}
    (hlam : ∀ n, lam n = √((n + 1 - 1 / 8) * π))
    (hmu : ∀ n, mu n = Real.log (lam n * √(2 * π))) {N : ℕ} (hN : N ≤ 3) :
    (fun n ↦ (z n).im - ∑ j ∈ Finset.range N,
        erfZeroCoeff j (mu n) * lam n ^ (1 - 2 * (j : ℤ)))
      =O[atTop] fun n ↦ (1 + |mu n|) ^ N * lam n ^ (1 - 2 * (N : ℤ)) :=
  (isBigO_re_im_of_range_eq_erfc_eq one_pos hinj hmono (range_eq_erfc_eq_one hrange) hlam
    (by simpa only [one_mul] using hmu) hN).2

/-- **The real parts of the zeros of `erfc`** (DLMF 7.13.3). For every enumeration `z₀, z₁, …` by
nondecreasing modulus of the zeros in the sector `π/2 < ph z < 3π/4`, with `λ = √((n + 7/8)π)` and
`μ = log (2λ√(2π))`,

`Re zₙ ∼ −λ + (μ/4)λ⁻¹ − ((1 − μ + μ²/2)/16)λ⁻³ + ⋯`,

with remainder `O((1 + |μ|)^N λ^(1 − 2N))` after `N ≤ 3` terms. DLMF's index is `n + 1`. -/
theorem erfc_zero_re_isBigO {z : ℕ → ℂ} (hinj : Function.Injective z)
    (hmono : Monotone fun n ↦ ‖z n‖)
    (hrange : range z = {ζ : ℂ | erfc ζ = 0 ∧ π / 2 < arg ζ ∧ arg ζ < 3 * π / 4}) {lam mu : ℕ → ℝ}
    (hlam : ∀ n, lam n = √((n + 1 - 1 / 8) * π))
    (hmu : ∀ n, mu n = Real.log (2 * lam n * √(2 * π))) {N : ℕ} (hN : N ≤ 3) :
    (fun n ↦ (z n).re + ∑ j ∈ Finset.range N,
        (-1) ^ j * erfZeroCoeff j (mu n) * lam n ^ (1 - 2 * (j : ℤ)))
      =O[atTop] fun n ↦ (1 + |mu n|) ^ N * lam n ^ (1 - 2 * (N : ℤ)) := by
  have h := (isBigO_re_im_of_range_eq_erfc_eq two_pos
    (fun m n h ↦ hinj ((starRingEnd ℂ).injective (neg_injective h))) (by simpa using hmono)
    (range_neg_conj_eq_erfc_eq_two hrange) hlam hmu hN).1
  refine h.neg_left.congr_left fun n ↦ ?_
  rw [neg_re, conj_re]
  ring

/-- **The imaginary parts of the zeros of `erfc`** (DLMF 7.13.3). For every enumeration
`z₀, z₁, …` by nondecreasing modulus of the zeros in the sector `π/2 < ph z < 3π/4`, with
`λ = √((n + 7/8)π)` and `μ = log (2λ√(2π))`,

`Im zₙ ∼ λ + (μ/4)λ⁻¹ + ((1 − μ + μ²/2)/16)λ⁻³ + ⋯`,

with remainder `O((1 + |μ|)^N λ^(1 − 2N))` after `N ≤ 3` terms. DLMF's index is `n + 1`. -/
theorem erfc_zero_im_isBigO {z : ℕ → ℂ} (hinj : Function.Injective z)
    (hmono : Monotone fun n ↦ ‖z n‖)
    (hrange : range z = {ζ : ℂ | erfc ζ = 0 ∧ π / 2 < arg ζ ∧ arg ζ < 3 * π / 4}) {lam mu : ℕ → ℝ}
    (hlam : ∀ n, lam n = √((n + 1 - 1 / 8) * π))
    (hmu : ∀ n, mu n = Real.log (2 * lam n * √(2 * π))) {N : ℕ} (hN : N ≤ 3) :
    (fun n ↦ (z n).im - ∑ j ∈ Finset.range N,
        erfZeroCoeff j (mu n) * lam n ^ (1 - 2 * (j : ℤ)))
      =O[atTop] fun n ↦ (1 + |mu n|) ^ N * lam n ^ (1 - 2 * (N : ℤ)) := by
  have h := (isBigO_re_im_of_range_eq_erfc_eq two_pos
    (fun m n h ↦ hinj ((starRingEnd ℂ).injective (neg_injective h))) (by simpa using hmono)
    (range_neg_conj_eq_erfc_eq_two hrange) hlam hmu hN).2
  exact h.congr_left fun n ↦ by rw [neg_im, conj_im, neg_neg]

end TauCeti.Complex
