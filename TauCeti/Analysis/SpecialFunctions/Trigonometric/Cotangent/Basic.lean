/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import TauCeti.Data.Int.Sign
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.NumberTheory.TsumDivisorsAntidiagonal
import TauCeti.RingTheory.RootsOfUnity.Sawtooth
import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# Cotangent identities and expansions

The real cotangent is odd and negated by reflection about `π / 2`. Its square plus one
is the squared cosecant away from the poles, and its subtraction formula relates the
product and difference of two cotangents.

Mathlib's partial-fraction expansion of the cotangent (`cot_series_rep`) pairs the poles at `± n`.
Pairing each pole `n` instead with the constant `1 / n` gives an absolutely convergent series over
`ℤ` (`TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast`):

`π cot (π w) = ∑_{n ∈ ℤ} (1 / (w - n) + 1 / n)` for `w ∉ ℤ`,

the term at `n = 0` being `1 / w`. This is the form in which the cotangent appears as a row of the
lattice series of the Weierstrass `ζ` function.

Away from the real axis, `π cot (π u)` tends to `-π i` as `Im u → ∞`, and to `π i` as
`Im u → -∞`, exponentially fast: with `q = e^(2π i u)`, `π cot (π u) + π i = 2π q / (i (1 - q))`
(`TauCeti.norm_pi_mul_cot_pi_mul_add_pi_mul_I_le`,
`TauCeti.norm_pi_mul_cot_pi_mul_sub_pi_mul_I_le`). Correcting by these limits, the cotangents
`π cot (π m w) + sign(m) π i` are odd in `m ∈ ℤ` and sum to `0`; at the division points
`(c z + b) / M` the `q`-expansion is a series in `e(z / M) = e^(2π i z / M)` with coefficients
`e(k b / M)`.

## Main results

* `Complex.cot_neg`, `Complex.cot_zero`: the cotangent is odd, with junk value `0` at `0`.
* `Complex.cot_pi_sub`: reflection about `π/2` negates the cotangent.
* `Complex.cot_pi_div_two`: the cotangent vanishes at `π/2`.
* `Complex.cot_periodic`, `Complex.cot_add_pi`: the cotangent is `π`-periodic.
* `Complex.one_div_sin_two_mul`: the cosecant of twice an angle is a difference of cotangents.
* `Complex.exp_add_exp_eq_neg_I_mul_cot_mul_sub`: with `e(t) = exp (2π i t)`,
  `e(w) + e(z) = -i cot (π (w - z)) (e(w) - e(z))` where `sin (π (w - z)) ≠ 0`.
* `Real.measurable_cot`: the real cotangent is measurable.
* `Real.norm_one_sub_I_mul_cot`, `Real.norm_one_add_I_mul_cot`: `‖1 ∓ i cot x‖ = |sin x|⁻¹`.
* `TauCeti.cotTerm_ofReal_mul_I`: the terms of Mathlib's expansion on the imaginary axis,
  `cotTerm (y i) n = -2 y / (y² + (n + 1)²) i` for real `y`.
* `TauCeti.hasSum_one_div_sub_intCast_add_one_div_intCast`: the expansion over `ℤ`.
* `TauCeti.hasSum_pi_mul_cot_pi_mul_add_pi_mul_I`: the `q`-expansion in the upper half-plane.
* `TauCeti.hasSum_pi_mul_cot_pi_mul_div_add_pi_mul_I`,
  `TauCeti.hasSum_ite_pi_mul_cot_pi_mul_div_add_pi_mul_I`: the `q`-expansion at the division
  points `(c z + b) / M`, for one `c ≥ 1` and summed over a residue class of `c` modulo `M`.
* `TauCeti.hasSum_pi_mul_cot_pi_mul_intCast_mul_add_sign`: the corrected cotangents
  `π cot (π m w) + sign(m) π i` sum to `0` over `m ∈ ℤ`.
* `TauCeti.hasSum_ite_pi_mul_cot_pi_mul_intCast_div_add_sign`: the corrected cotangents
  `π cot (π (n z + b) / M) + sign(n) π i` summed over a residue class of `n ∈ ℤ` modulo `M`.
* `TauCeti.hasSum_pi_mul_cot_pi_mul_div_sub_intCast_mul_add_pi_mul_cot`: the cotangent rows
  `π cot (π (x - m z)) + π cot (π m z)` at a division point `x = (b₀ z + b) / M`, summed over
  `m ∈ ℤ`, as a `q`-expansion in `e(z / M)`.
* `TauCeti.pi_mul_cot_pi_mul_val_div_eq_sum`: the finite Fourier expansion of `π cot (π j / M)`
  at the nonzero residues `j` modulo `M`.
* `TauCeti.sum_pi_mul_cot_pi_mul_val_div_mul_stdAddChar`: the finite Fourier transform of
  `j ↦ π cot (π j / M)`, the sawtooth `x ↦ π i (M - 2 x)` vanishing at `x = 0`.
* `TauCeti.norm_pi_mul_cot_pi_mul_add_pi_mul_I_le`,
  `TauCeti.norm_pi_mul_cot_pi_mul_sub_pi_mul_I_le`: the exponential approach to `∓ π i`.
-/

public section

open Complex
open scoped Real

namespace Complex

/-- Reflection about `π/2` negates the complex cotangent, including its values at poles. -/
@[simp]
theorem cot_pi_sub (z : ℂ) : cot (π - z) = -cot z := by
  rw [cot_eq_cos_div_sin, cos_pi_sub, sin_pi_sub, neg_div, ← cot_eq_cos_div_sin]

/-- The cotangent is odd. -/
@[simp]
theorem cot_neg (z : ℂ) : cot (-z) = -cot z := by
  simp [cot_eq_cos_div_sin, div_neg]

/-- The junk value of the cotangent at its pole `0` is `0`. -/
@[simp]
theorem cot_zero : cot 0 = 0 := by
  simp [cot_eq_cos_div_sin]

/-- The cotangent vanishes at `π / 2`. -/
@[simp]
theorem cot_pi_div_two : cot ((π : ℂ) / 2) = 0 := by
  rw [cot_eq_cos_div_sin, cos_pi_div_two, zero_div]

/-- The cotangent is `π`-periodic, including its values at poles. -/
theorem cot_periodic : Function.Periodic cot π := fun z ↦ by
  simpa only [cot_eq_cos_div_sin, Pi.div_apply] using cos_antiperiodic.div sin_antiperiodic z

/-- The cotangent is unchanged by a shift by `π`, including its values at poles. -/
@[simp]
theorem cot_add_pi (z : ℂ) : cot (z + π) = cot z :=
  cot_periodic z

/-- The cosecant at `2 * z` is the difference of the cotangents at `z` and `2 * z`,
including the totalized values at the poles. -/
theorem one_div_sin_two_mul (z : ℂ) : 1 / sin (2 * z) = cot z - cot (2 * z) := by
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_two_mul, cos_two_mul]
  by_cases hs : sin z = 0
  · simp [hs]
  by_cases hc : cos z = 0
  · simp [hc]
  field_simp [hs, hc]
  ring

/-- For `z w : ℂ` with `sin (π (w - z)) ≠ 0`, `e(t) = exp (2π i t)` satisfies
`e(w) + e(z) = -i cot (π (w - z)) (e(w) - e(z))`. -/
theorem exp_add_exp_eq_neg_I_mul_cot_mul_sub {z w : ℂ} (h : sin (π * (w - z)) ≠ 0) :
    exp (2 * π * I * w) + exp (2 * π * I * z) =
      -I * cot (π * (w - z)) * (exp (2 * π * I * w) - exp (2 * π * I * z)) := by
  -- `exp (2π i (w - z)) ≠ 1`: otherwise `w - z` is an integer `n` and `sin (π n) = 0`.
  have h1 : 1 - exp (2 * π * I * (w - z)) ≠ 0 := fun h0 ↦ by
    obtain ⟨n, hn⟩ := exp_eq_one_iff.mp (sub_eq_zero.mp h0).symm
    have hn' : w - z = n := mul_left_cancel₀ two_pi_I_ne_zero (hn.trans (mul_comm _ _))
    exact h (by rw [hn', mul_comm, sin_int_mul_pi])
  have hw : exp (2 * π * I * w) = exp (2 * π * I * z) * exp (2 * π * I * (w - z)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [cot_pi_eq_exp_ratio, hw]
  field_simp [h1]
  ring

end Complex

namespace Real

/-- Reflection about `π / 2` negates the real cotangent, including its values at poles. -/
@[simp]
theorem cot_pi_sub (x : ℝ) : cot (π - x) = -cot x := by
  exact_mod_cast Complex.cot_pi_sub (x : ℂ)

/-- The real cotangent is odd. -/
@[simp]
theorem cot_neg (x : ℝ) : cot (-x) = -cot x := by
  exact_mod_cast Complex.cot_neg (x : ℂ)

/-- The real cotangent is measurable. -/
@[fun_prop]
theorem measurable_cot : Measurable cot := by
  simp_rw [funext cot_eq_cos_div_sin]
  fun_prop

/-- The squared cosecant is one plus the squared cotangent away from the poles. -/
theorem inv_sin_sq_eq_one_add_cot_sq {x : ℝ} (hx : sin x ≠ 0) :
    (sin x ^ 2)⁻¹ = 1 + cot x ^ 2 := by
  have hcos : cos (π / 2 - x) ≠ 0 := by rwa [cos_pi_div_two_sub]
  simpa only [cos_pi_div_two_sub, tan_pi_div_two_sub, tan_inv_eq_cot, inv_inv] using
    (congrArg (·⁻¹) (inv_one_add_tan_sq hcos)).symm

/-- For `x : ℝ` with `sin x ≠ 0`, `‖1 - I * cot x‖ = |sin x|⁻¹`. -/
theorem norm_one_sub_I_mul_cot {x : ℝ} (hx : sin x ≠ 0) :
    ‖(1 : ℂ) - Complex.I * (Real.cot x : ℂ)‖ = |sin x|⁻¹ := by
  rw [Complex.norm_def, Complex.normSq_apply]
  simp [-Complex.ofReal_cot, ← sq, ← inv_sin_sq_eq_one_add_cot_sq hx, Real.sqrt_sq_eq_abs]

/-- For `x : ℝ` with `sin x ≠ 0`, `‖1 + I * cot x‖ = |sin x|⁻¹`. -/
theorem norm_one_add_I_mul_cot {x : ℝ} (hx : sin x ≠ 0) :
    ‖(1 : ℂ) + Complex.I * (Real.cot x : ℂ)‖ = |sin x|⁻¹ := by
  simpa [cot_neg, sin_neg] using norm_one_sub_I_mul_cot (x := -x) (by simpa using hx)

/-- The cotangent subtraction formula, written without dividing by the difference of the
cotangents. -/
theorem cot_mul_cot_add_one_eq_cot_sub_mul_sub {x y : ℝ}
    (hx : sin x ≠ 0) (hy : sin y ≠ 0) (hxy : sin (x - y) ≠ 0) :
    cot x * cot y + 1 = cot (x - y) * (cot y - cot x) := by
  simp only [cot_eq_cos_div_sin]
  field_simp
  linear_combination - sin (x - y) * cos_sub x y + cos (x - y) * sin_sub x y

end Real

namespace TauCeti

/-- The reciprocal terms at the poles `±(n + 1)` cancel at zero. -/
@[simp] theorem cotTerm_zero (n : ℕ) : cotTerm (0 : ℂ) n = 0 := by
  simp only [cotTerm, zero_sub, zero_add]
  rw [one_div_neg_eq_neg_one_div, neg_add_cancel]

/-- On the imaginary axis the terms of the cotangent expansion are purely imaginary:
`cotTerm (y i) n = -2 y / (y² + (n + 1)²) i` for real `y`. -/
theorem cotTerm_ofReal_mul_I (y : ℝ) (n : ℕ) :
    cotTerm (y * I) n = (-(2 * y / (y ^ 2 + (n + 1) ^ 2)) : ℝ) * I := by
  have hd : (y : ℂ) ^ 2 + (n + 1) ^ 2 ≠ 0 := by
    exact_mod_cast (by positivity : y ^ 2 + ((n : ℝ) + 1) ^ 2 ≠ 0)
  have hmul : (y * I - (n + 1)) * (y * I + (n + 1)) = -((y : ℂ) ^ 2 + (n + 1) ^ 2) := by
    linear_combination (y : ℂ) ^ 2 * I_sq
  have h := hmul.trans_ne (neg_ne_zero.mpr hd)
  rw [cotTerm, one_div_add_one_div (left_ne_zero_of_mul h) (right_ne_zero_of_mul h), hmul, div_neg]
  push_cast
  ring

/-- **The partial-fraction expansion of the cotangent over `ℤ`.** For `w ∉ ℤ`,
`π cot (π w) = ∑_{n ∈ ℤ} (1 / (w - n) + 1 / n)`, the series converging absolutely; its term at
`n = 0` is `1 / w`. -/
theorem hasSum_one_div_sub_intCast_add_one_div_intCast {w : ℂ} (hw : w ∈ integerComplement) :
    HasSum (fun n : ℤ ↦ 1 / (w - n) + 1 / n) (π * cot (π * w)) := by
  set f : ℤ → ℂ := fun n ↦ 1 / (w - n) + 1 / n
  have hsub (n : ℤ) : w - n ≠ 0 := by
    simpa [sub_eq_add_neg] using integerComplement_add_ne_zero hw (-n)
  have hf : Summable f := by
    have hg := (EisensteinSeries.summable_linear_sub_mul_linear_add w 1 0).mul_left w
    have h0 : Summable fun n : ℤ ↦ if n = 0 then 1 / w else 0 :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp_all
    refine (hg.add h0).congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f]
    · have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
      simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, zero_add, hn, ↓reduceIte,
        add_zero, f]
      field_simp [hsub n, hn']
      ring
  have h₁ : Summable fun n : ℕ+ ↦ f n :=
    hf.comp_injective (Nat.cast_injective.comp PNat.coe_injective)
  have h₂ : Summable fun n : ℕ+ ↦ f (-n) :=
    hf.comp_injective (neg_injective.comp (Nat.cast_injective.comp PNat.coe_injective))
  convert hf.hasSum using 1
  rw [tsum_int_eq_zero_add_tsum_pnat hf, add_assoc, ← h₁.tsum_add h₂, cot_series_rep hw]
  congr 1
  · simp [f]
  · refine tsum_congr fun n ↦ ?_
    simp only [f, Int.cast_neg, Int.cast_natCast, sub_neg_eq_add]
    ring

/-- **The `q`-expansion of the cotangent in the upper half-plane**: if `0 < Im w`, then
`π cot (π w) + π i = -2π i ∑_{k ≥ 1} e^(2π i k w)`. This is Mathlib's `pi_mul_cot_pi_q_exp` with
the constant term separated from the series. -/
theorem hasSum_pi_mul_cot_pi_mul_add_pi_mul_I {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun k : ℕ+ ↦ -2 * π * I * cexp (2 * π * I * w) ^ (k : ℕ))
      (π * cot (π * w) + π * I) := by
  set q := cexp (2 * π * I * w) with hqdef
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨w, hw⟩
  have hq1 : 1 - q ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hq
  rw [hasSum_pnat_iff (f := fun k : ℕ ↦ -2 * π * I * q ^ k)]
  convert (hasSum_geometric_of_norm_lt_one hq).mul_left (-2 * π * I) using 1
  rw [cot_pi_eq_exp_ratio, ← hqdef]
  field_simp
  linear_combination (1 + q) * I_sq

/-- **The cotangent tends to `-i` in the upper half-plane**: if `0 < t ≤ Im u`, then
`‖π cot (π u) + π i‖ ≤ 2π e^(-2π Im u) / (1 - e^(-2π t))`. -/
theorem norm_pi_mul_cot_pi_mul_add_pi_mul_I_le {u : ℂ} {t : ℝ} (ht : 0 < t) (hu : t ≤ u.im) :
    ‖π * cot (π * u) + π * I‖ ≤
      2 * π / (1 - Real.exp (-2 * π * t)) * Real.exp (-2 * π * u.im) := by
  set q := cexp (2 * π * I * u) with hqdef
  have hq : ‖q‖ = Real.exp (-2 * π * u.im) := by
    rw [Complex.norm_exp]
    congr 1
    simp
  have hθ : Real.exp (-2 * π * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hle : ‖q‖ ≤ Real.exp (-2 * π * t) := by
    rw [hq, Real.exp_le_exp]
    nlinarith [Real.pi_pos]
  have h1q : 1 - Real.exp (-2 * π * t) ≤ ‖1 - q‖ :=
    (by linarith : 1 - Real.exp (-2 * π * t) ≤ 1 - ‖q‖).trans
      (by simpa using norm_sub_norm_le (1 : ℂ) q)
  have hpos : 0 < 1 - Real.exp (-2 * π * t) := by linarith
  have hq1 : 1 - q ≠ 0 := norm_pos_iff.mp (hpos.trans_le h1q)
  have heq : π * cot (π * u) + π * I = 2 * π * q / (I * (1 - q)) := by
    rw [cot_pi_eq_exp_ratio, ← hqdef]
    field_simp
    linear_combination (1 - q) * I_sq
  have h2π : ‖(2 * π : ℂ)‖ = 2 * π := by
    simp [abs_of_pos Real.pi_pos]
  rw [heq, norm_div, norm_mul I, norm_I, one_mul, norm_mul, h2π, hq]
  calc 2 * π * Real.exp (-2 * π * u.im) / ‖1 - q‖
      ≤ 2 * π * Real.exp (-2 * π * u.im) / (1 - Real.exp (-2 * π * t)) := by
        gcongr
    _ = _ := by ring

/-- **The cotangent tends to `i` in the lower half-plane**: if `0 < t ≤ -Im u`, then
`‖π cot (π u) - π i‖ ≤ 2π e^(2π Im u) / (1 - e^(-2π t))`. -/
theorem norm_pi_mul_cot_pi_mul_sub_pi_mul_I_le {u : ℂ} {t : ℝ} (ht : 0 < t) (hu : t ≤ -u.im) :
    ‖π * cot (π * u) - π * I‖ ≤
      2 * π / (1 - Real.exp (-2 * π * t)) * Real.exp (2 * π * u.im) := by
  have h := norm_pi_mul_cot_pi_mul_add_pi_mul_I_le ht (u := -u) (by simpa using hu)
  rw [mul_neg, cot_neg, Complex.neg_im, mul_neg, neg_add_eq_sub, norm_sub_rev] at h
  convert h using 3
  ring

/-- `π cot (π u)` is bounded by `2π / (1 - e^(-2π t)) + π` when `t ≤ Im u` for some `t > 0`. -/
theorem norm_pi_mul_cot_pi_mul_le {u : ℂ} {t : ℝ} (ht : 0 < t) (hu : t ≤ u.im) :
    ‖π * cot (π * u)‖ ≤ 2 * π / (1 - Real.exp (-2 * π * t)) + π := by
  have h := norm_pi_mul_cot_pi_mul_add_pi_mul_I_le ht hu
  have hexp : Real.exp (-2 * π * u.im) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hc : 0 ≤ 2 * π / (1 - Real.exp (-2 * π * t)) :=
    div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith
      [Real.pi_pos])))
  calc ‖π * cot (π * u)‖ ≤ ‖π * cot (π * u) + π * I‖ + ‖(π * I : ℂ)‖ := by
        simpa using norm_sub_le (π * cot (π * u) + π * I) (π * I)
    _ ≤ 2 * π / (1 - Real.exp (-2 * π * t)) + π := by
        have := mul_le_of_le_one_right hc hexp
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          Complex.norm_I, mul_one] at h ⊢
        linarith

/-- For each fixed `δ > 0`, the normalized complex cotangent is bounded uniformly over
all points at distance at least `δ` from every integer. The bound may depend on `δ`. -/
theorem exists_norm_pi_mul_cot_pi_mul_le_of_forall_le_norm_sub_intCast {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, (∀ n : ℤ, δ ≤ ‖u - n‖) → ‖π * cot (π * u)‖ ≤ C := by
  let K : Set ℂ := Metric.closedBall 0 2 ∩ ⋂ n : ℤ, {u | δ ≤ ‖u - n‖}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_iInter fun _ : ℤ ↦ isClosed_le continuous_const
      (continuous_id.sub continuous_const).norm)
  have hcont : ContinuousOn (fun u : ℂ ↦ π * cot (π * u)) K := by
    intro u hu
    have hsin : sin (π * u) ≠ 0 := sin_pi_mul_ne_zero <| mem_integerComplement_iff.mpr <| by
      rintro ⟨n, rfl⟩
      have hd := Set.mem_iInter.mp hu.2 n
      simp [not_le.mpr hδ] at hd
    have hmul : Continuous fun z : ℂ ↦ (π : ℂ) * z := continuous_const.mul continuous_id
    have hc := (continuous_cos.comp hmul).continuousAt (x := u)
    have hs := (continuous_sin.comp hmul).continuousAt (x := u)
    simp only [cot_eq_cos_div_sin]
    exact (continuousAt_const.mul (hc.div hs hsin)).continuousWithinAt
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  let B := 2 * π / (1 - Real.exp (-2 * π * 1)) + π
  refine ⟨max (max M B) 1, lt_of_lt_of_le zero_lt_one (le_max_right ..), fun u hu ↦ ?_⟩
  have hB : B ≤ max (max M B) 1 := (le_max_right M B).trans (le_max_left ..)
  by_cases hp : 1 ≤ u.im
  · exact (norm_pi_mul_cot_pi_mul_le zero_lt_one hp).trans hB
  by_cases hn : 1 ≤ -u.im
  · simpa using (norm_pi_mul_cot_pi_mul_le zero_lt_one (u := -u) (by simpa using hn)).trans hB
  let m : ℤ := ⌊u.re⌋
  have hr : 0 ≤ (u - (m : ℂ)).re ∧ (u - (m : ℂ)).re < 1 := by
    simp only [sub_re, intCast_re, m, sub_nonneg]
    exact ⟨Int.floor_le _, by linarith [Int.lt_floor_add_one u.re]⟩
  have hk : u - (m : ℂ) ∈ K := by
    refine ⟨mem_closedBall_zero_iff.mpr ((norm_le_abs_re_add_abs_im _).trans ?_),
      Set.mem_iInter.mpr fun n ↦ ?_⟩
    · simp only [abs_of_nonneg hr.1, sub_im, intCast_im, sub_zero]
      have hi : |u.im| ≤ 1 := abs_le.mpr ⟨by linarith, le_of_not_ge hp⟩
      linarith [hr.2]
    · simpa only [Set.mem_ofPred_eq, Int.cast_add, ← sub_sub] using hu (m + n)
  have he : π * (u - (m : ℂ)) = π * u - m • (π : ℂ) := by
    rw [mul_sub, zsmul_eq_mul, mul_comm (π : ℂ) (m : ℂ)]
  have h := hM _ hk
  rw [he, cot_periodic.sub_zsmul_eq] at h
  exact h.trans ((le_max_left M B).trans (le_max_left ..))

/-- The sum of `π cot (π u)` and `π cot (π v)`, for `u` in the upper and `v` in the lower
half-plane, at imaginary distance at least `t > 0` from the real axis and `r` from it, is at most
`2 (2π / (1 - e^(-2π t))) e^(-2π r)`: the two cotangents approach `-π i` and `π i`. -/
theorem norm_pi_mul_cot_pi_mul_add_pi_mul_cot_pi_mul_le {u v : ℂ} {t r : ℝ} (ht : 0 < t)
    (hu : t ≤ u.im) (hur : r ≤ u.im) (hv : t ≤ -v.im) (hvr : r ≤ -v.im) :
    ‖π * cot (π * u) + π * cot (π * v)‖ ≤
      2 * (2 * π / (1 - Real.exp (-2 * π * t))) * Real.exp (-2 * π * r) := by
  have hc : 0 ≤ 2 * π / (1 - Real.exp (-2 * π * t)) :=
    div_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith
      [Real.pi_pos])))
  have e₁ : Real.exp (-2 * π * u.im) ≤ Real.exp (-2 * π * r) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have e₂ : Real.exp (2 * π * v.im) ≤ Real.exp (-2 * π * r) :=
    Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have h₁ := (norm_pi_mul_cot_pi_mul_add_pi_mul_I_le ht hu).trans
    (mul_le_mul_of_nonneg_left e₁ hc)
  have h₂ := (norm_pi_mul_cot_pi_mul_sub_pi_mul_I_le ht hv).trans
    (mul_le_mul_of_nonneg_left e₂ hc)
  have h := norm_add_le (π * cot (π * u) + π * I) (π * cot (π * v) - π * I)
  rw [add_add_sub_cancel] at h
  linarith

/-- **The `q`-expansion of the cotangent at a division point**: if `0 < Im z`, `c ≥ 1` and
`b ∈ ℤ`, then `π cot (π (c z + b) / M) + π i = -2π i ∑_{k ≥ 1} e(k b / M) e(z / M)^(c k)`, where
`e(k b / M) = ZMod.stdAddChar (k b)` and `e(z / M) = e^(2π i z / M)`. -/
theorem hasSum_pi_mul_cot_pi_mul_div_add_pi_mul_I (M : ℕ) [NeZero M] (c : ℕ+) (b : ℤ) {z : ℂ}
    (hz : 0 < z.im) :
    HasSum (fun k : ℕ+ ↦ -2 * π * I * (ZMod.stdAddChar ((k : ZMod M) * (b : ZMod M)) *
        cexp (2 * π * I * z / M) ^ ((c : ℕ) * k)))
      (π * cot (π * ((c * z + b) / M)) + π * I) := by
  have hw : 0 < ((c * z + b) / M).im := by
    have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
    simpa [Complex.div_natCast_im] using div_pos (mul_pos (by simp) hz) hM
  -- `e((c z + b) / M)^k = e(k b / M) e(z / M)^(c k)`
  have hpow (k : ℕ) : cexp (2 * π * I * ((c * z + b) / M)) ^ k =
      ZMod.stdAddChar ((k : ZMod M) * (b : ZMod M)) * cexp (2 * π * I * z / M) ^ ((c : ℕ) * k) := by
    rw [← Int.cast_natCast (R := ZMod M) k, ← Int.cast_mul, ZMod.stdAddChar_coe,
      ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  convert hasSum_pi_mul_cot_pi_mul_add_pi_mul_I hw using 3 with k
  rw [hpow]

/-- **The `q`-expansion of the cotangents at the division points of a residue class**: if
`0 < Im z`, the cotangents `π cot (π (c z + b) / M) + π i` with `c ≥ 1` and `c ≡ d` modulo `M` sum
to the absolutely convergent double series `-2π i ∑_{c ≡ d, k ≥ 1} e(k b / M) e(z / M)^(c k)`. -/
theorem hasSum_ite_pi_mul_cot_pi_mul_div_add_pi_mul_I (M : ℕ) [NeZero M] (d : ZMod M) (b : ℤ)
    {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun c : ℕ+ ↦ if (c : ZMod M) = d then
        π * cot (π * ((c * z + b) / M)) + π * I else 0)
      (-2 * π * I * ∑' p : ℕ+ × ℕ+,
        (if (p.1 : ZMod M) = d then ZMod.stdAddChar ((p.2 : ZMod M) * (b : ZMod M)) else 0) *
          cexp (2 * π * I * z / M) ^ ((p.1 : ℕ) * p.2)) := by
  have hr : ‖cexp (2 * π * I * z / M)‖ < 1 := by
    simpa [Function.Periodic.qParam] using
      Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr (NeZero.pos M)) hz
  have hs := summable_mul_pow_mul hr (C := 1)
    (f := fun p : ℕ+ × ℕ+ ↦
      if (p.1 : ZMod M) = d then ZMod.stdAddChar ((p.2 : ZMod M) * (b : ZMod M)) else 0)
    fun p ↦ by split_ifs <;> simp
  rw [← tsum_mul_left]
  refine ((hs.mul_left (-2 * π * I)).hasSum).prod_fiberwise fun c ↦ ?_
  split_ifs with hc
  · simpa [hc] using hasSum_pi_mul_cot_pi_mul_div_add_pi_mul_I M c b hz
  · simp

/-- **The corrected cotangents over `ℤ` sum to zero**: if `0 < Im w`, the terms
`π cot (π m w) + sign(m) π i` are odd in `m ∈ ℤ`, decay geometrically, and sum to `0`. -/
theorem hasSum_pi_mul_cot_pi_mul_intCast_mul_add_sign {w : ℂ} (hw : 0 < w.im) :
    HasSum (fun m : ℤ ↦ π * cot (π * (m * w)) + m.sign * (π * I)) 0 := by
  set β : ℤ → ℂ := fun m ↦ π * cot (π * (m * w)) + m.sign * (π * I) with hβ
  set ρ := Real.exp (-2 * π * w.im)
  have hρ : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  -- the terms `m ≥ 1` decay geometrically, as the cotangent approaches `-π i`
  have hs : Summable fun n : ℕ ↦ β n := by
    refine ((summable_geometric_of_lt_one (Real.exp_pos _).le hρ).mul_left
      (2 * π / (1 - ρ))).of_norm_bounded fun n ↦ ?_
    have hC : 0 ≤ 2 * π / (1 - ρ) := div_nonneg (by positivity) (by linarith)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [hβ, CharP.cast_eq_zero, zero_mul, mul_zero, cot_zero,
        Int.sign_zero, Int.cast_zero, add_zero, norm_zero, pow_zero, mul_one]
      exact hC
    have hnw : w.im ≤ ((n : ℂ) * w).im := by
      simpa using le_mul_of_one_le_left hw.le (Nat.one_le_cast.mpr hn)
    have h := norm_pi_mul_cot_pi_mul_add_pi_mul_I_le hw hnw
    have hexp : Real.exp (-2 * π * ((n : ℂ) * w).im) = ρ ^ n := by
      rw [← Real.exp_natCast_mul]
      congr 1
      simp
      ring
    rw [hexp] at h
    have hβn : β n = π * cot (π * (n * w)) + π * I := by
      simp [hβ, Int.sign_natCast_of_ne_zero hn.ne']
    rw [hβn]
    exact h
  have hodd (n : ℕ) : β (-((n : ℤ) + 1)) = -β ((n + 1 : ℕ) : ℤ) := by
    simp only [hβ, Int.cast_neg, neg_mul, mul_neg, cot_neg, Int.sign_neg]
    push_cast
    ring
  have h₁ := hs.hasSum
  have h₂ : HasSum (fun n : ℕ ↦ β (-((n : ℤ) + 1))) (-∑' n : ℕ, β n) := by
    have h := ((hasSum_nat_add_iff' 1).mpr h₁).neg
    simp only [Finset.range_one, Finset.sum_singleton] at h
    convert h using 1
    · ext n
      rw [hodd]
    · simp [hβ]
  simpa using h₁.of_nat_of_neg_add_one h₂

/-- **The corrected cotangents along a residue class of `ℤ`**: if `0 < Im z`, the cotangents
`π cot (π (n z + b) / M) + sign(n) π i` over `n ≡ d` modulo `M` sum to the absolutely convergent
double series `-2π i ∑_{c, k ≥ 1} D(c, k) e(z / M)^(c k)`, plus the term `π cot (π b / M)` at
`n = 0` if `d = 0`. Here `D(c, k)` is `e(k b / M)` if `c ≡ d` minus `e(-k b / M)` if `c ≡ -d`:
the classes `n = c ≥ 1` and `n = -c ≤ -1` give its two parts. -/
theorem hasSum_ite_pi_mul_cot_pi_mul_intCast_div_add_sign (M : ℕ) [NeZero M] (d : ZMod M)
    (b : ℤ) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℤ ↦ if (n : ZMod M) = d then
        π * cot (π * ((n * z + b) / M)) + n.sign * (π * I) else 0)
      ((if d = 0 then π * cot (π * (b / M)) else 0) +
        ∑' p : ℕ+ × ℕ+, -2 * π * I *
          ((if (p.1 : ZMod M) = d then ZMod.stdAddChar ((p.2 : ZMod M) * (b : ZMod M)) else 0) -
            if (p.1 : ZMod M) = -d then ZMod.stdAddChar (-((p.2 : ZMod M) * (b : ZMod M)))
            else 0) *
          cexp (2 * π * I * z / M) ^ ((p.1 : ℕ) * p.2)) := by
  have hr : ‖cexp (2 * π * I * z / M)‖ < 1 := by
    simpa [Function.Periodic.qParam] using
      Function.Periodic.norm_qParam_lt_one (Nat.cast_pos.mpr (NeZero.pos M)) hz
  set r := cexp (2 * π * I * z / M)
  set Φ : ℤ → ℂ := fun n ↦ if (n : ZMod M) = d then
    π * cot (π * ((n * z + b) / M)) + n.sign * (π * I) else 0 with hΦ
  set P := ∑' p : ℕ+ × ℕ+,
    (if (p.1 : ZMod M) = d then ZMod.stdAddChar ((p.2 : ZMod M) * (b : ZMod M)) else 0) *
      r ^ ((p.1 : ℕ) * p.2)
  set Q := ∑' p : ℕ+ × ℕ+,
    (if (p.1 : ZMod M) = -d then
      ZMod.stdAddChar ((p.2 : ZMod M) * ((-b : ℤ) : ZMod M)) else 0) * r ^ ((p.1 : ℕ) * p.2)
  -- the classes `n ≥ 1`
  have h₁ : HasSum (fun n : ℕ ↦ Φ n) (-2 * π * I * P + Φ 0) := by
    refine hasSum_pnat_iff.mp ?_
    convert hasSum_ite_pi_mul_cot_pi_mul_div_add_pi_mul_I M d b hz using 2 with c
    simp [hΦ, Int.sign_natCast_of_ne_zero c.ne_zero]
  -- the classes `n ≤ -1`, by the oddness of the cotangent
  have h₂ : HasSum (fun n : ℕ ↦ Φ (-((n : ℤ) + 1))) (-(-2 * π * I * Q)) := by
    refine (hasSum_pnat_iff_hasSum_succ (f := fun n : ℕ ↦ Φ (-n))).mp ?_
    convert (hasSum_ite_pi_mul_cot_pi_mul_div_add_pi_mul_I M (-d) (-b) hz).neg using 2 with c
    have hc : ((-((c : ℕ) : ℤ) : ℤ) : ZMod M) = d ↔ ((c : ℕ) : ZMod M) = -d := by
      push_cast
      exact neg_eq_iff_eq_neg
    have harg : π * ((((-((c : ℕ) : ℤ) : ℤ) : ℂ) * z + b) / M) =
        -(π * ((((c : ℕ) : ℂ) * z + ((-b : ℤ) : ℂ)) / M)) := by
      push_cast
      ring
    simp only [hΦ, hc, harg, cot_neg, Int.sign_neg, Int.sign_natCast_of_ne_zero c.ne_zero]
    split_ifs <;> push_cast <;> ring
  convert h₁.of_nat_of_neg_add_one h₂ using 1
  have hsP := summable_mul_pow_mul hr (C := 1)
    (f := fun p : ℕ+ × ℕ+ ↦ if (p.1 : ZMod M) = d then
      ZMod.stdAddChar ((p.2 : ZMod M) * (b : ZMod M)) else 0)
    fun p ↦ by split_ifs <;> simp
  have hsQ := summable_mul_pow_mul hr (C := 1)
    (f := fun p : ℕ+ × ℕ+ ↦ if (p.1 : ZMod M) = -d then
      ZMod.stdAddChar ((p.2 : ZMod M) * ((-b : ℤ) : ZMod M)) else 0)
    fun p ↦ by split_ifs <;> simp
  have hD : ∑' p : ℕ+ × ℕ+, -2 * π * I *
      ((if (p.1 : ZMod M) = d then ZMod.stdAddChar ((p.2 : ZMod M) * (b : ZMod M)) else 0) -
        if (p.1 : ZMod M) = -d then ZMod.stdAddChar (-((p.2 : ZMod M) * (b : ZMod M)))
        else 0) * r ^ ((p.1 : ℕ) * p.2) = -2 * π * I * (P - Q) := by
    rw [← hsP.tsum_sub hsQ, ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    simp only [Int.cast_neg, mul_neg]
    ring
  rw [hD]
  simp only [hΦ, Int.cast_zero, zero_mul, zero_add, Int.sign_zero, add_zero,
    eq_comm (a := (0 : ZMod M))]
  ring

/-- **The cotangent rows at a division point, as a `q`-expansion.** If `0 < Im z` and
`0 ≤ b₀ < M`, the rows `π cot (π (x - m z)) + π cot (π m z)` at `x = (b₀ z + b) / M` sum over
`m ∈ ℤ` to `-2π i ∑_{c, k ≥ 1} D(c, k) e(z / M)^(c k)`, plus the constant `π cot (π b / M)` if
`b₀ = 0` and `-π i` otherwise, with `D` as in
`TauCeti.hasSum_ite_pi_mul_cot_pi_mul_intCast_div_add_sign`. Write `x - m z = (n z + b) / M` with
`n = b₀ - m M`, which runs over the residue class of `b₀`; the signs of `n` and `m` cancel except
at `m = 0`, and the remaining cotangents `π cot (π m z) + sign(m) π i` cancel in pairs. -/
theorem hasSum_pi_mul_cot_pi_mul_div_sub_intCast_mul_add_pi_mul_cot {M b₀ : ℕ} [NeZero M]
    (hb : b₀ < M) (b : ℤ) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun m : ℤ ↦ π * cot (π * ((b₀ * z + b) / M - m * z)) + π * cot (π * (m * z)))
      ((if b₀ = 0 then π * cot (π * (b / M)) else -(π * I)) +
        ∑' p : ℕ+ × ℕ+, -2 * π * I *
          ((if (p.1 : ZMod M) = b₀ then ZMod.stdAddChar ((p.2 : ZMod M) * (b : ZMod M)) else 0) -
            if (p.1 : ZMod M) = -(b₀ : ZMod M) then
              ZMod.stdAddChar (-((p.2 : ZMod M) * (b : ZMod M))) else 0) *
          cexp (2 * π * I * z / M) ^ ((p.1 : ℕ) * p.2)) := by
  have hb₀ : (b₀ : ZMod M) = 0 ↔ b₀ = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).trans
      ⟨fun h ↦ Nat.eq_zero_of_dvd_of_lt h hb, fun h ↦ h ▸ dvd_zero M⟩
  set Φ : ℤ → ℂ := fun n ↦ if (n : ZMod M) = b₀ then
    π * cot (π * ((n * z + b) / M)) + n.sign * (π * I) else 0 with hΦ
  -- the row `m` lies on the residue class at `n = b₀ - m M`
  have hinj : Function.Injective fun m : ℤ ↦ (b₀ : ℤ) - m * M := fun m m' h ↦ by
    have : (m - m') * (M : ℤ) = 0 := by linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by exact_mod_cast NeZero.ne M))
  have hrange (n : ℤ) (hn : n ∉ Set.range fun m : ℤ ↦ (b₀ : ℤ) - m * M) : Φ n = 0 := by
    simp only [hΦ, ite_eq_right_iff]
    intro h
    rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    obtain ⟨m, hm⟩ := h
    exact absurd ⟨m, by dsimp only; linear_combination hm⟩ hn
  have hrows := (hinj.hasSum_iff hrange).mpr
    (hasSum_ite_pi_mul_cot_pi_mul_intCast_div_add_sign M (b₀ : ZMod M) b hz)
  set δ : ℂ := if b₀ = 0 then 0 else -(π * I)
  convert (hrows.add (hasSum_pi_mul_cot_pi_mul_intCast_mul_add_sign hz)).add
    (hasSum_ite_eq (0 : ℤ) δ) using 1
  · ext m
    have hres : (((b₀ : ℤ) - m * M : ℤ) : ZMod M) = b₀ := by simp
    have harg : ((((b₀ : ℤ) - m * M : ℤ) : ℂ) * z + b) / M = (b₀ * z + b) / M - m * z := by
      field_simp [Nat.cast_ne_zero.mpr (NeZero.ne M)]
      push_cast
      ring
    have hs : ((((b₀ : ℤ) - m * M).sign + m.sign : ℤ) : ℂ) = if m = 0 ∧ b₀ ≠ 0 then 1 else 0 := by
      rw [Int.sign_sub_mul_add_sign (by simpa using hb) m]
      by_cases hm : m = 0 <;> by_cases h0 : b₀ = 0 <;> simp [hm, h0, Int.sign_natCast_of_ne_zero]
    have hδ : (if m = 0 then δ else 0) =
        -(if m = 0 ∧ b₀ ≠ 0 then 1 else 0) * (π * I) := by
      by_cases hm : m = 0 <;> by_cases h0 : b₀ = 0 <;> simp [δ, hm, h0]
    simp only [Function.comp_apply, hΦ, hres, ↓reduceIte, harg, hδ, ← hs]
    push_cast
    ring
  · simp only [hb₀, δ]
    split_ifs <;> ring


/-- **The finite Fourier expansion of the cotangent at the division points.** For a nonzero
residue `j` modulo `M`, `π cot (π j / M) = π i + (2π i / M) ∑_{m mod M} m e(m j / M)`, with
`0 ≤ m < M` the representative of `m` and `e(x) = e^(2π i x)`. With `ζ = e(j / M) ≠ 1`, the sum
`∑_{m < M} m ζ^m` is `M / (ζ - 1)`. -/
theorem pi_mul_cot_pi_mul_val_div_eq_sum (M : ℕ) [NeZero M] {j : ZMod M} (hj : j ≠ 0) :
    π * cot (π * (j.val / M)) =
      π * I + 2 * π * I / M * ∑ m : ZMod M, (m.val : ℂ) * ZMod.stdAddChar (m * j) := by
  set ζ : ℂ := ZMod.stdAddChar j with hζdef
  have hζ : ζ = cexp (2 * π * I * (j.val / M)) := by
    have : ζ = ZMod.stdAddChar ((j.val : ℤ) : ZMod M) := by simp [hζdef]
    rw [this, ZMod.stdAddChar_coe]
    push_cast
    ring_nf
  have hζ1 : ζ - 1 ≠ 0 := by
    refine sub_ne_zero.mpr fun h ↦ hj ?_
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := M))] at h
    exact ZMod.injective_stdAddChar (by exact_mod_cast h)
  have hζM : ζ ^ M = 1 := by
    rw [hζdef, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
      AddChar.map_zero_eq_one]
  have hterm (m : ZMod M) : (ZMod.stdAddChar (m * j) : ℂ) = ζ ^ m.val := by
    rw [hζdef, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val]
  have hS : ∑ m : ZMod M, (m.val : ℂ) * ZMod.stdAddChar (m * j) = M / (ζ - 1) := by
    simp_rw [hterm]
    rw [ZMod.sum_val_eq_sum_range (fun i ↦ (i : ℂ) * ζ ^ i)]
    exact sum_range_natCast_mul_pow_of_pow_eq_one hζM (sub_ne_zero.mp hζ1)
  rw [hS, cot_pi_eq_exp_ratio, ← hζ]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h1ζ : 1 - ζ ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- **The finite Fourier transform of the cotangent at the division points.** For a residue `x`
modulo `M`, `∑_{j mod M} π cot (π j / M) e(x j / M)` is `π i (M - 2 x)` if `x ≠ 0`, with
`0 ≤ x < M` the representative of `x`, and `0` if `x = 0`. The term at `j = 0` is `cot 0 = 0`. -/
theorem sum_pi_mul_cot_pi_mul_val_div_mul_stdAddChar (M : ℕ) [NeZero M] (x : ZMod M) :
    ∑ j : ZMod M, π * cot (π * (j.val / M)) * ZMod.stdAddChar (x * j) =
      if x = 0 then 0 else π * I * (M - 2 * x.val) := by
  classical
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  -- `∑_m m = M (M - 1) / 2`
  have hsum : ∑ m : ZMod M, (m.val : ℂ) = M * (M - 1) / 2 := by
    have h := Finset.sum_range_id_mul_two M
    have h1 : 1 ≤ M := NeZero.one_le
    rw [ZMod.sum_val_eq_sum_range (fun i ↦ (i : ℂ)), ← Nat.cast_sum, eq_div_iff two_ne_zero]
    exact_mod_cast (by rw [h, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_one] :
      ((∑ i ∈ Finset.range M, i) * 2 : ℕ) = (M : ℂ) * (M - 1))
  -- each cotangent is its finite Fourier expansion, corrected at `j = 0`
  have hexp (j : ZMod M) : π * cot (π * (j.val / M)) =
      π * I + 2 * π * I / M * ∑ m : ZMod M, (m.val : ℂ) * ZMod.stdAddChar (m * j) -
        if j = 0 then π * I * M else 0 := by
    rcases eq_or_ne j 0 with rfl | hj
    · simp only [ZMod.val_zero, CharP.cast_eq_zero, zero_div, mul_zero, Complex.cot_zero,
        AddChar.map_zero_eq_one, mul_one, hsum, ↓reduceIte]
      field_simp
      ring
    · rw [TauCeti.pi_mul_cot_pi_mul_val_div_eq_sum M hj]
      simp [hj]
  have horth (y : ZMod M) :
      ∑ j : ZMod M, (ZMod.stdAddChar (y * j) : ℂ) = if y = 0 then (M : ℂ) else 0 := by
    simpa [mul_comm, ZMod.card] using AddChar.sum_mulShift y (ZMod.isPrimitive_stdAddChar M)
  have hinner (j : ZMod M) : (∑ m : ZMod M, (m.val : ℂ) * ZMod.stdAddChar (m * j)) *
      ZMod.stdAddChar (x * j) = ∑ m : ZMod M, (m.val : ℂ) * ZMod.stdAddChar ((m + x) * j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [add_mul, AddChar.map_add_eq_mul, mul_assoc]
  have hS : ∑ j : ZMod M, (∑ m : ZMod M, (m.val : ℂ) * ZMod.stdAddChar (m * j)) *
      ZMod.stdAddChar (x * j) = M * (-x).val := by
    rw [Finset.sum_congr rfl fun j _ ↦ hinner j, Finset.sum_comm]
    simp_rw [← Finset.mul_sum, horth]
    simp_rw [mul_ite, mul_zero, add_eq_zero_iff_eq_neg, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, mul_comm]
  have hC : ∑ j : ZMod M, (if j = 0 then π * I * M else 0) * ZMod.stdAddChar (x * j) =
      π * I * M := by
    simp
  calc ∑ j : ZMod M, π * cot (π * (j.val / M)) * ZMod.stdAddChar (x * j)
      = π * I * ∑ j : ZMod M, (ZMod.stdAddChar (x * j) : ℂ) + 2 * π * I / M *
          ∑ j : ZMod M, (∑ m : ZMod M, (m.val : ℂ) * ZMod.stdAddChar (m * j)) *
            ZMod.stdAddChar (x * j) -
          ∑ j : ZMod M, (if j = 0 then π * I * M else 0) * ZMod.stdAddChar (x * j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hexp]
        ring
    _ = _ := by
        rw [hS, hC, horth]
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · have : NeZero x := ⟨hx⟩
          rw [ZMod.val_neg_of_ne_zero, Nat.cast_sub x.val_lt.le]
          simp [hx]
          field_simp
          ring

end TauCeti
