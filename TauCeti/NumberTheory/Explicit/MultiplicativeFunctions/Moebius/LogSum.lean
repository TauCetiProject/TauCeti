/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Moebius.MacLeod
public import TauCeti.NumberTheory.Harmonic.Remainder
import TauCeti.NumberTheory.Explicit.MultiplicativeFunctions.Moebius.Conversion
import TauCeti.NumberTheory.Harmonic.RealExpansion
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Asymptotics.Sum.EulerMaclaurin
import TauCeti.Analysis.Asymptotics.Sum.Harmonic
import TauCeti.Analysis.Calculus.Deriv.Fract

/-!
# Ramaré's identity and inequality for the logarithmically weighted Möbius sum

This file carries explicit bounds for the Mertens function `M(x) = ∑_{n ≤ x} μ(n)` over to the
logarithmically weighted sum `ℓ(x) = ∑_{n ≤ x} μ(n) log (x / n) / n`, which Ramaré writes as `m`
with a caron and which tends to `1`. The result is **Ramaré's inequality**: for every real `x > 0`,

  `|ℓ(x) - 1| ≤ ((7/4 - γ) / x²) ∫_1^x |M(t)| dt + 2 / x`,

where `γ` is the Euler–Mascheroni constant. It is the analogue for `ℓ` of Balazard's inequality
for `m(x) = ∑_{n ≤ x} μ(n) / n`.

**The identity.** Summing `∑_{m ≤ y} 1/m = log y + γ + R₁(y)` against `μ(n) / n` at `y = x / n`
gives `ℓ(x) - 1 = -γ m(x) - ∑_{n ≤ x} μ(n) R₁(x / n) / n`. The function `y R₁(y)` jumps at the
integers; MacLeod's functions `φ₁(y) = ⌊y⌋` and `φ₂` absorb the jumps, through the second-order
expansion of the harmonic remainder (`TauCeti.harmonicRemainder_eq_sub_add_integral_Ioi`):

  `y R₁(y) = φ₁(y) + φ₂(y) / 2 - (3/2) y + 1 + g(y)`,  `g(y) = -1/(12 y) + y ∫_y^∞ B₂({u}) / u³ du`,

with `g` continuously differentiable on `(0, ∞)` and `|y² g'(y)| ≤ 1/4`. MacLeod's identities for
`φ₁` and `φ₂`, Balazard's summed identity for his function `ε₁`, and the exchange of a Möbius sum
with an integral then give **Ramaré's identity**: for every real `x ≥ 1`,

  `ℓ(x) - 1 = (6 - 8γ) / (3x) - (5 - 4γ) / x² + (6 - 4γ) / (3x⁴) + (1/x) ∫_1^x M(x / t) h'(t) dt`,

where `h' = (3/2 - γ) ε₁' - g'` satisfies `|t² h'(t)| ≤ 7/4 - γ`. Since `x` times the polynomial
part lies in `[-2, 2]` for `x ≥ 1`, the substitution `u = x / t` gives the inequality.

## Main declarations

* `TauCeti.ramareG`, `TauCeti.ramareGDeriv`: Ramaré's function `g` and its derivative, with
  `TauCeti.ramareG_eq_sub_macLeodFun`, `TauCeti.ramareG_one` (`g(1) = 1/2 - γ`),
  `TauCeti.hasDerivAt_ramareG` and `TauCeti.abs_ramareGDeriv_le` (`|g'(t)| ≤ 1 / (4t²)`).
* `TauCeti.sum_moebius_mul_ramareG_div`:
  `∑_{n ≤ x} μ(n) g(x / n) = (3/2 - γ) x m(x) - M(x) - x ℓ(x) + x - 2 + 1/x`.
* `TauCeti.ramareH`, `TauCeti.ramareHDeriv`: the kernel `h = (3/2 - γ) ε₁ - g` and its derivative
  `h'`, with `TauCeti.integral_ramareHDeriv` and `TauCeti.abs_ramareHDeriv_le`
  (`|h'(t)| ≤ (7/4 - γ) / t²`).
* `TauCeti.moebiusLogSum_sub_one_eq_add_integral_ramareHDeriv`: Ramaré's identity.
* `TauCeti.abs_moebiusLogSum_sub_one_le`: Ramaré's inequality.
* `TauCeti.abs_moebiusLogSum_sub_one_le_of_abs_moebiusSum_le`: the inequality under a bound
  `|M(t)| ≤ ε(t) t` on a final range.

## References

* O. Ramaré, *Explicit estimates on several summatory functions involving the Moebius function*,
  Math. Comp. 84 (2015), 1359–1387, Lemmas 3.1–3.2 and Theorem 1.4.
* O. Ramaré, *Corrigendum to "Explicit estimates on several summatory functions involving the
  Moebius function"*, Math. Comp. 88 (2019), 2383–2388: the corrected Lemma 3.2, with the sign of
  `h'` and the coefficient `5 - 4γ` used here.
* M. Balazard, *Elementary remarks on Möbius' function*, Proc. Steklov Inst. Math. 276 (2012),
  33–39.
-/

public section

open Finset Set MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace TauCeti

variable {x : ℝ}

/-! ### Ramaré's function `g` -/

/-- Ramaré's function `g(t) = -1/(12 t) + t ∫_t^∞ B₂({u}) / u³ du`, where
`B₂({u}) = bernoulliFun 2 (Int.fract u)` is the periodic Bernoulli function. For `t > 0` it is
`t R₁(t) + B₁({t}) + ({t}² - {t}) / (2t)` (`TauCeti.ramareG_eq_harmonicRemainder`): the part of
`t R₁(t)` left after removing the jumps of the harmonic remainder `R₁`. -/
noncomputable def ramareG (t : ℝ) : ℝ :=
  -1 / (12 * t) + t * ∫ u in Ioi t, bernoulliFun 2 (Int.fract u) / u ^ 3

theorem ramareG_def (t : ℝ) :
    ramareG t = -1 / (12 * t) + t * ∫ u in Ioi t, bernoulliFun 2 (Int.fract u) / u ^ 3 := (rfl)

/-- For `t > 0`, Ramaré's function is `g(t) = t R₁(t) + B₁({t}) + ({t}² - {t}) / (2t)`, where `R₁`
is the harmonic remainder and `B₁({t}) = {t} - 1/2`. -/
theorem ramareG_eq_harmonicRemainder {t : ℝ} (ht : 0 < t) :
    ramareG t = t * harmonicRemainder t + bernoulliFun 1 (Int.fract t) +
      (Int.fract t ^ 2 - Int.fract t) / (2 * t) := by
  rw [ramareG, harmonicRemainder_eq_sub_add_integral_Ioi ht, bernoulliFun_two]
  field_simp
  ring

/-- `g(1) = 1/2 - γ`. -/
@[simp]
theorem ramareG_one : ramareG 1 = 1 / 2 - Real.eulerMascheroniConstant := by
  rw [ramareG_eq_harmonicRemainder one_pos, harmonicRemainder_one, Int.fract_one, bernoulliFun_one]
  norm_num
  ring

/-- For `t > 0`, `t R₁(t) = φ₁(t) + φ₂(t) / 2 - (3/2) t + 1 + g(t)`, with MacLeod's functions
`φ₁(t) = ⌊t⌋` and `φ₂`: the jumps of `t R₁(t)` at the integers are those of `φ₁`. -/
theorem ramareG_eq_sub_macLeodFun {t : ℝ} (ht : 0 < t) :
    ramareG t =
      t * harmonicRemainder t - (macLeodFun 1 t + macLeodFun 2 t / 2) + 3 / 2 * t - 1 := by
  rw [ramareG_eq_harmonicRemainder ht, macLeodFun_one, macLeodFun_two ht.ne', bernoulliFun_one,
    ← Int.self_sub_fract t]
  field_simp
  ring

/-- **Ramaré's function summed against `μ`**: for every real `x ≥ 1`,
`∑_{n ≤ x} μ(n) g(x / n) = (3/2 - γ) x m(x) - M(x) - x ℓ(x) + x - 2 + 1/x`. -/
theorem sum_moebius_mul_ramareG_div (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * ramareG (x / n) =
      (3 / 2 - Real.eulerMascheroniConstant) * x * moebiusDivSum x - moebiusSum x -
        x * moebiusLogSum x + x - 2 + 1 / x := by
  have hx₀ : 0 < x := one_pos.trans_le hx
  have h1 := sum_moebius_mul_macLeodFun_div 1 hx
  have h2 := sum_moebius_mul_macLeodFun_div 2 hx
  -- `∑_{n ≤ x} μ(n) ∑_{m ≤ x/n} 1/(nm) = 1`.
  have hH := sum_moebius_mul_sum_Icc_natFloor_div (fun m : ℕ ↦ (m : ℝ)⁻¹) hx
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * ramareG (x / n) =
      x * ((μ n : ℝ) * ∑ m ∈ Finset.Icc 1 ⌊x / n⌋₊, ((n * m : ℕ) : ℝ)⁻¹) -
        x * ((μ n : ℝ) * Real.log (x / n) / n) -
        Real.eulerMascheroniConstant * x * ((μ n : ℝ) / n) -
        (μ n : ℝ) * macLeodFun 1 (x / n) - 1 / 2 * ((μ n : ℝ) * macLeodFun 2 (x / n)) +
        3 / 2 * x * ((μ n : ℝ) / n) - (μ n : ℝ) := by
    intro n hn
    have hn₀ : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp hn).1
      positivity
    have hinv : ∑ m ∈ Finset.Icc 1 ⌊x / n⌋₊, ((n * m : ℕ) : ℝ)⁻¹ =
        (∑ m ∈ Finset.Icc 1 ⌊x / n⌋₊, (m : ℝ)⁻¹) / n := by
      rw [sum_div]
      refine sum_congr rfl fun m _ ↦ ?_
      push_cast
      ring
    rw [ramareG_eq_sub_macLeodFun (div_pos hx₀ hn₀), harmonicRemainder_eq_sum_Icc, hinv]
    field_simp
    ring
  rw [sum_congr rfl hterm]
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hH, h1, h2, ← moebiusLogSum_def, ← moebiusDivSum_def, ← moebiusSum_def]
  push_cast
  ring

/-- The derivative of Ramaré's function,
`g'(t) = ∫_t^∞ B₂({u}) / u³ du - B₂({t}) / t² + 1 / (12 t²)` for `t > 0`
(`TauCeti.hasDerivAt_ramareG`). It is continuous on `(0, ∞)`, with `|g'(t)| ≤ 1 / (4 t²)`. -/
noncomputable def ramareGDeriv (t : ℝ) : ℝ :=
  (∫ u in Ioi t, bernoulliFun 2 (Int.fract u) / u ^ 3) - bernoulliFun 2 (Int.fract t) / t ^ 2 +
    1 / (12 * t ^ 2)

theorem ramareGDeriv_def (t : ℝ) : ramareGDeriv t =
    (∫ u in Ioi t, bernoulliFun 2 (Int.fract u) / u ^ 3) - bernoulliFun 2 (Int.fract t) / t ^ 2 +
      1 / (12 * t ^ 2) := (rfl)

/-- At every `t > 0`, Ramaré's function `g` has derivative `g'(t)`; in particular it is
differentiable at the integers, where the harmonic remainder jumps. -/
theorem hasDerivAt_ramareG {t : ℝ} (ht : 0 < t) : HasDerivAt ramareG (ramareGDeriv t) t := by
  have hI := hasDerivAt_integral_Ioi_bernoulliFun_fract_div_pow le_rfl ht
  have hd := ((hasDerivAt_const t (-1 : ℝ)).div ((hasDerivAt_id t).const_mul 12)
    (mul_ne_zero (by norm_num) ht.ne')).add ((hasDerivAt_id t).mul hI)
  refine hd.congr_deriv ?_
  simp only [id, ramareGDeriv]
  field_simp
  ring

/-- The derivative `g'` of Ramaré's function is continuous at every `t > 0`. -/
theorem continuousAt_ramareGDeriv {t : ℝ} (ht : 0 < t) : ContinuousAt ramareGDeriv t := by
  have hB := continuous_bernoulliFun_fract (k := 2) (by norm_num)
  exact ((hasDerivAt_integral_Ioi_bernoulliFun_fract_div_pow le_rfl ht).continuousAt.sub
    (hB.continuousAt.div (continuous_pow 2).continuousAt (pow_ne_zero 2 ht.ne'))).add
    (continuousAt_const.div (continuous_const.mul (continuous_pow 2)).continuousAt
      (by positivity))

/-- `g'` is interval integrable between any two positive reals. -/
theorem intervalIntegrable_ramareGDeriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable ramareGDeriv volume a b :=
  ContinuousOn.intervalIntegrable fun _ ht ↦
    (continuousAt_ramareGDeriv (lt_min ha hb |>.trans_le ht.1)).continuousWithinAt

/-- `|g'(t)| ≤ 1 / (4 t²)` for every `t > 0`:
`t² g'(t) = t² ∫_t^∞ B₂({u}) / u³ du - B₂({t}) + 1/12`, where the first term is at most `1/12`
in absolute value and `B₂({t}) ∈ [-1/12, 1/6]`. -/
theorem abs_ramareGDeriv_le {t : ℝ} (ht : 0 < t) : |ramareGDeriv t| ≤ 1 / (4 * t ^ 2) := by
  have hI := abs_integral_Ioi_bernoulliFun_two_fract_div_pow_le ht
  -- `B₂({t}) = {t}² - {t} + 1/6 ∈ [-1/12, 1/6]`.
  have hB₀ := Int.fract_sub_fract_sq_nonneg t
  have hB₁ := Int.fract_sub_fract_sq_le t
  have ht2 : 0 < t ^ 2 := by positivity
  rw [ramareGDeriv]
  generalize (∫ u in Ioi t, bernoulliFun 2 (Int.fract u) / u ^ 3) = I at hI ⊢
  rw [bernoulliFun_two]
  generalize Int.fract t = f at hB₀ hB₁ ⊢
  have hI' : |t ^ 2 * I| ≤ 1 / 12 := by
    rw [abs_mul, abs_of_pos ht2]
    calc t ^ 2 * |I| ≤ t ^ 2 * (1 / (12 * t ^ 2)) := by gcongr
      _ = 1 / 12 := by field_simp
  rw [show I - (f ^ 2 - f + 6⁻¹) / t ^ 2 + 1 / (12 * t ^ 2) =
      (t ^ 2 * I - (f ^ 2 - f) - 1 / 12) / t ^ 2 by field_simp; ring,
    abs_div, abs_of_pos ht2, show 1 / (4 * t ^ 2) = 1 / 4 / t ^ 2 by field_simp,
    div_le_div_iff_of_pos_right ht2]
  rw [abs_le] at hI' ⊢
  constructor <;> linarith

/-! ### The kernel `h` of Ramaré's identity -/

/-- The kernel `h(t) = (3/2 - γ) ε₁(t) - g(t)` of Ramaré's identity, where `ε₁` is Balazard's
function and `g` is Ramaré's function. -/
noncomputable def ramareH (t : ℝ) : ℝ :=
  (3 / 2 - Real.eulerMascheroniConstant) * balazardEpsilon t - ramareG t

theorem ramareH_def (t : ℝ) :
    ramareH t = (3 / 2 - Real.eulerMascheroniConstant) * balazardEpsilon t - ramareG t := (rfl)

/-- `h(1) = γ - 1/2`. -/
@[simp]
theorem ramareH_one : ramareH 1 = Real.eulerMascheroniConstant - 1 / 2 := by
  rw [ramareH, balazardEpsilon_one, ramareG_one]
  ring

/-- The derivative `h'(t) = (3/2 - γ) ε₁'(t) - g'(t)` of the kernel of Ramaré's identity
(`TauCeti.hasDerivAt_ramareH`), with `|h'(t)| ≤ (7/4 - γ) / t²` for `t > 0`. -/
noncomputable def ramareHDeriv (t : ℝ) : ℝ :=
  (3 / 2 - Real.eulerMascheroniConstant) * balazardEpsilonDeriv t - ramareGDeriv t

theorem ramareHDeriv_def (t : ℝ) : ramareHDeriv t =
    (3 / 2 - Real.eulerMascheroniConstant) * balazardEpsilonDeriv t - ramareGDeriv t := (rfl)

theorem hasDerivAt_ramareH {t : ℝ} (ht : 0 < t) : HasDerivAt ramareH (ramareHDeriv t) t :=
  ((hasDerivAt_balazardEpsilon ht.ne').const_mul _).sub (hasDerivAt_ramareG ht)

/-- `h'` is interval integrable between any two positive reals. -/
theorem intervalIntegrable_ramareHDeriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable ramareHDeriv volume a b :=
  ((intervalIntegrable_balazardEpsilonDeriv a b).const_mul _).sub
    (intervalIntegrable_ramareGDeriv ha hb)

/-- The fundamental theorem of calculus for the kernel `h`: for positive reals `a` and `b`,
`∫_a^b h'(t) dt = h(b) - h(a)`. -/
theorem integral_ramareHDeriv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in a..b, ramareHDeriv t = ramareH b - ramareH a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ ht ↦ hasDerivAt_ramareH (lt_min ha hb |>.trans_le ht.1))
    (intervalIntegrable_ramareHDeriv ha hb)

/-- `|h'(t)| ≤ (7/4 - γ) / t²` for every `t > 0`, from `0 ≤ ε₁'(t) ≤ 1 / t²` and
`|g'(t)| ≤ 1 / (4 t²)`. -/
theorem abs_ramareHDeriv_le {t : ℝ} (ht : 0 < t) :
    |ramareHDeriv t| ≤ (7 / 4 - Real.eulerMascheroniConstant) / t ^ 2 := by
  have hc : 0 ≤ 3 / 2 - Real.eulerMascheroniConstant := by
    linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have hε₀ := mul_nonneg hc (balazardEpsilonDeriv_nonneg t)
  have hε₁ := mul_le_mul_of_nonneg_left (balazardEpsilonDeriv_le t) hc
  have hg := abs_le.mp (abs_ramareGDeriv_le ht)
  rw [show 1 / (4 * t ^ 2) = 1 / 4 * (1 / t ^ 2) by field_simp] at hg
  rw [ramareHDeriv, abs_le, div_eq_mul_one_div _ (t ^ 2)]
  have : 0 < 1 / t ^ 2 := by positivity
  constructor <;> nlinarith

/-! ### Ramaré's identity and inequality -/

/-- **Ramaré's identity** for the logarithmically weighted sum
`ℓ(x) = ∑_{n ≤ x} μ(n) log (x / n) / n`: for every real `x ≥ 1`,
`ℓ(x) - 1 = (6 - 8γ) / (3x) - (5 - 4γ) / x² + (6 - 4γ) / (3x⁴) + (1/x) ∫_1^x M(x / t) h'(t) dt`,
where `|h'(t)| ≤ (7/4 - γ) / t²`. -/
theorem moebiusLogSum_sub_one_eq_add_integral_ramareHDeriv (hx : 1 ≤ x) :
    moebiusLogSum x - 1 =
      (6 - 8 * Real.eulerMascheroniConstant) / (3 * x) -
        (5 - 4 * Real.eulerMascheroniConstant) / x ^ 2 +
        (6 - 4 * Real.eulerMascheroniConstant) / (3 * x ^ 4) +
        (∫ t in (1 : ℝ)..x, moebiusSum (x / t) * ramareHDeriv t) / x := by
  have hx₀ : 0 < x := one_pos.trans_le hx
  rw [← sum_moebius_mul_integral_div_eq_integral hx₀.le
    (intervalIntegrable_ramareHDeriv one_pos hx₀)]
  -- Each integral `∫_1^{x/n} h'` is `h(x / n) - h(1)`.
  have hsum : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * ∫ t in (1 : ℝ)..x / n, ramareHDeriv t =
      (3 / 2 - Real.eulerMascheroniConstant) *
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * balazardEpsilon (x / n) -
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (μ n : ℝ) * ramareG (x / n) - ramareH 1 * moebiusSum x := by
    rw [moebiusSum_def, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    have hn₀ : (0 : ℝ) < n := by
      have := (Finset.mem_Icc.mp hn).1
      positivity
    rw [integral_ramareHDeriv one_pos (div_pos hx₀ hn₀), ramareH]
    ring
  rw [hsum, sum_moebius_mul_balazardEpsilon_div hx, sum_moebius_mul_ramareG_div hx, ramareH_one]
  field_simp
  ring

/-- For `x ≥ 1`, the polynomial part of Ramaré's identity is at most `2 / x` in absolute value. -/
private theorem abs_ramare_poly_le (hx : 1 ≤ x) :
    |(6 - 8 * Real.eulerMascheroniConstant) / (3 * x) -
        (5 - 4 * Real.eulerMascheroniConstant) / x ^ 2 +
        (6 - 4 * Real.eulerMascheroniConstant) / (3 * x ^ 4)| ≤ 2 / x := by
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hγ₀ := Real.one_half_lt_eulerMascheroniConstant
  have hγ₁ := Real.eulerMascheroniConstant_lt_two_thirds
  set γ := Real.eulerMascheroniConstant
  set u := 1 / x with hu
  have hu₀ : 0 < u := by positivity
  have hu₁ : u ≤ 1 := (div_le_one hx₀).mpr hx
  have heq : (6 - 8 * γ) / (3 * x) - (5 - 4 * γ) / x ^ 2 + (6 - 4 * γ) / (3 * x ^ 4) =
      u * ((6 - 8 * γ) / 3 - (5 - 4 * γ) * u + (6 - 4 * γ) / 3 * u ^ 3) := by
    rw [hu]
    field_simp
  rw [heq, abs_mul, abs_of_pos hu₀, show 2 / x = u * 2 by rw [hu]; ring]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hu₀.le
  · nlinarith [mul_nonneg hu₀.le (sq_nonneg (u - 1)), sq_nonneg (u - 1),
      mul_nonneg (mul_nonneg hu₀.le (sq_nonneg (u - 1))) (sub_nonneg.mpr hγ₁.le),
      mul_nonneg (sq_nonneg (u - 1)) (sub_nonneg.mpr hγ₁.le), pow_pos hu₀ 3,
      pow_le_one₀ (n := 3) hu₀.le hu₁]
  · nlinarith [pow_le_one₀ (n := 2) hu₀.le hu₁, pow_pos hu₀ 3, mul_le_mul_of_nonneg_left
      (pow_le_one₀ (n := 2) hu₀.le hu₁) hu₀.le]

/-- **Ramaré's inequality**: for every real `x > 0`,
`|ℓ(x) - 1| ≤ ((7/4 - γ) / x²) ∫_1^x |M(t)| dt + 2 / x`, where
`ℓ(x) = ∑_{n ≤ x} μ(n) log (x / n) / n`.
Below `1` the left side is `1` and the right side is `2 / x`. -/
theorem abs_moebiusLogSum_sub_one_le (hx₀ : 0 < x) :
    |moebiusLogSum x - 1| ≤
      (7 / 4 - Real.eulerMascheroniConstant) / x ^ 2 * (∫ t in (1 : ℝ)..x, |moebiusSum t|) +
        2 / x := by
  rcases lt_or_ge x 1 with hx₁ | hx
  · rw [moebiusLogSum_of_lt_one hx₁, intervalIntegral.integral_eq_zero_of_forall_lt
      (fun t ht ↦ by rw [moebiusSum_of_lt_one ht, abs_zero]) hx₁.le, mul_zero, zero_add,
      zero_sub, abs_neg, abs_one, le_div_iff₀ hx₀]
    linarith
  have hI := abs_integral_moebiusSum_div_mul_le hx₀.le fun t ht ↦
    abs_ramareHDeriv_le (one_pos.trans_le ht.1)
  rw [moebiusLogSum_sub_one_eq_add_integral_ramareHDeriv hx]
  refine (abs_add_le _ _).trans ?_
  rw [add_comm (_ * _)]
  refine add_le_add (abs_ramare_poly_le hx) ?_
  rw [abs_div, abs_of_pos hx₀, div_le_iff₀ hx₀]
  refine hI.trans_eq ?_
  field_simp

/-- **Ramaré's inequality under a range bound.** Let `t₀ ≤ x` with `x > 0`. If
`∫_1^{t₀} |M(t)| dt ≤ I` and `|M(t)| ≤ ε(t) t` on `[t₀, x]`, with `t ↦ ε(t) t` integrable there
(for instance `ε` monotone), then
`|ℓ(x) - 1| ≤ (7/4 - γ) (I / x² + x⁻² ∫_{t₀}^x ε(t) t dt) + 2 / x`. -/
theorem abs_moebiusLogSum_sub_one_le_of_abs_moebiusSum_le {ε : ℝ → ℝ} {t₀ I : ℝ}
    (hx₀ : 0 < x) (hx : t₀ ≤ x) (hI : ∫ t in (1 : ℝ)..t₀, |moebiusSum t| ≤ I)
    (hε : ∀ t ∈ Set.Icc t₀ x, |moebiusSum t| ≤ ε t * t)
    (hεi : IntervalIntegrable (fun t ↦ ε t * t) volume t₀ x) :
    |moebiusLogSum x - 1| ≤
      (7 / 4 - Real.eulerMascheroniConstant) * (I / x ^ 2 + (∫ t in t₀..x, ε t * t) / x ^ 2) +
        2 / x := by
  have hc : 0 ≤ (7 / 4 - Real.eulerMascheroniConstant) / x ^ 2 := by
    have := Real.eulerMascheroniConstant_lt_two_thirds
    exact div_nonneg (by linarith) (by positivity)
  have hlast : ∫ t in t₀..x, |moebiusSum t| ≤ ∫ t in t₀..x, ε t * t :=
    intervalIntegral.integral_mono_on hx (intervalIntegrable_abs_moebiusSum _ _) hεi hε
  refine (abs_moebiusLogSum_sub_one_le hx₀).trans ?_
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t₀)
    (intervalIntegrable_abs_moebiusSum _ _) (intervalIntegrable_abs_moebiusSum _ _)]
  calc (7 / 4 - Real.eulerMascheroniConstant) / x ^ 2 *
          ((∫ t in (1 : ℝ)..t₀, |moebiusSum t|) + ∫ t in t₀..x, |moebiusSum t|) + 2 / x
      ≤ (7 / 4 - Real.eulerMascheroniConstant) / x ^ 2 * (I + ∫ t in t₀..x, ε t * t) + 2 / x := by
        gcongr
    _ = _ := by ring

end TauCeti
