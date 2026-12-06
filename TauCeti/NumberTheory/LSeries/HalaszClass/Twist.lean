/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Complex
public import TauCeti.NumberTheory.LSeries.HalaszClass
import Mathlib.Analysis.Calculus.Deriv.Shift
import TauCeti.NumberTheory.LSeries.Twist

/-!
# Twists of the logarithmic-derivative coefficient class

Twisting an arithmetic function `f` by a complex power, `n ↦ f(n) n ^ z`, translates its
`L`-series: `L(f n ^ z, s) = L(f, s - z)`. For `re z ≤ 0` the translation stays inside the
half-plane `1 < re s`, and `‖n ^ z‖ ≤ 1`, so the class `C(κ)` of Granville, Harper and
Soundararajan is closed under such twists, with `Λ_{f n ^ z}(n) = Λ_f(n) n ^ z`. For `re z = 0`,
in particular for `z = i t` with `t` real, twisting by `n ^ (-z)` is the inverse operation and
`f n ^ z` belongs to `C(κ)` exactly when `f` does.

Applied to the constant function one this shows that `n ↦ n ^ z` belongs to `C(1)` for
`re z ≤ 0`, with `Λ_f(n) = Λ(n) n ^ z`; the case `z = i t` is the function `n ↦ n ^ (i t)` of the
theory of pretentious multiplicative functions.

## Main results

* `TauCeti.IsHalaszCoefficient.pmul_cpow`: if `b` is a logarithmic-derivative coefficient of `f`
  with constant `κ` and `re z ≤ 0`, then `n ↦ b(n) n ^ z` is one of `n ↦ f(n) n ^ z`.
* `TauCeti.HalaszCoefficientClass.pmul_cpow`,
  `TauCeti.HalaszCoefficientClass.halaszCoeff_pmul_cpow`: the class `C(κ)` is closed under twists
  with `re z ≤ 0`, and `Λ_{f n ^ z} = Λ_f n ^ z`.
* `TauCeti.halaszCoefficientClass_pmul_cpow_iff`: for `re z = 0`, the twist of `f` is in `C(κ)`
  exactly when `f` is.
* `TauCeti.halaszCoefficientClass_cpow`, `TauCeti.halaszCoeff_cpow`: for `re z ≤ 0`, `n ↦ n ^ z`
  is in `C(1)` with coefficient `Λ(n) n ^ z`.

## References

* A. Granville, A. J. Harper and K. Soundararajan, *A new proof of Halász's theorem, and its
  consequences*, Compos. Math. 155 (2019), §1, p. 1.
-/

public section

open ArithmeticFunction Complex
open scoped ArithmeticFunction.zeta LSeries.notation

namespace TauCeti

variable {κ : ℝ} {f b : ArithmeticFunction ℂ} {z : ℂ}

/-- **Twisting a logarithmic-derivative coefficient.** If `b` is a logarithmic-derivative
coefficient of `f` with constant `κ` and `re z ≤ 0`, then `n ↦ b(n) n ^ z` is a
logarithmic-derivative coefficient of `n ↦ f(n) n ^ z` with the same constant. -/
theorem IsHalaszCoefficient.pmul_cpow (hb : IsHalaszCoefficient κ f b) (hz : z.re ≤ 0) :
    IsHalaszCoefficient κ (f.pmul (ArithmeticFunction.cpow z))
      (b.pmul (ArithmeticFunction.cpow z)) := by
  -- The twist translates every `L`-series from `s` to `s - z`, and `re (s - z) ≥ re s`.
  have hs' {s : ℂ} (hs : 1 < s.re) : 1 < (s - z).re := by
    rw [sub_re]
    linarith
  have hlog : (fun n : ℕ ↦ b.pmul (ArithmeticFunction.cpow z) n / (Real.log n : ℂ)) =
      fun n : ℕ ↦ b n / (Real.log n : ℂ) * (n : ℂ) ^ z := funext fun n ↦ by
    rw [ArithmeticFunction.pmul_cpow_apply]
    ring
  refine ⟨fun n ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have h1 : ‖(n : ℂ) ^ z‖ ≤ 1 := by
        rw [norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        exact Real.rpow_le_one_of_one_le_of_nonpos
          (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hn)) hz
      rw [ArithmeticFunction.pmul_cpow_apply, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hb.norm_le n)
  · rw [ArithmeticFunction.coe_pmul_cpow, LSeries.LSeriesSummable_mul_natCast_cpow_iff]
    exact hb.summable (hs' hs)
  · rw [ArithmeticFunction.coe_pmul_cpow, LSeries.LSeriesSummable_mul_natCast_cpow_iff]
    exact hb.summable_coeff (hs' hs)
  · rw [hlog, LSeries.LSeriesSummable_mul_natCast_cpow_iff]
    exact hb.summable_div_log (hs' hs)
  · rw [ArithmeticFunction.coe_pmul_cpow, hlog, LSeries.LSeries_mul_natCast_cpow,
      LSeries.LSeries_mul_natCast_cpow]
    exact hb.eq_exp (hs' hs)
  · have hF : LSeries ⇑(f.pmul (ArithmeticFunction.cpow z)) = fun s ↦ LSeries f (s - z) :=
      funext fun s ↦ by rw [ArithmeticFunction.coe_pmul_cpow, LSeries.LSeries_mul_natCast_cpow]
    rw [hF, deriv_comp_sub_const, ArithmeticFunction.coe_pmul_cpow,
      LSeries.LSeries_mul_natCast_cpow]
    exact hb.neg_deriv_div (hs' hs)

/-- **The class `C(κ)` is closed under twists.** If `f` is in `C(κ)` and `re z ≤ 0`, then
`n ↦ f(n) n ^ z` is in `C(κ)`. -/
theorem HalaszCoefficientClass.pmul_cpow (h : HalaszCoefficientClass κ f) (hz : z.re ≤ 0) :
    HalaszCoefficientClass κ (f.pmul (ArithmeticFunction.cpow z)) :=
  (h.isHalaszCoefficient_halaszCoeff.pmul_cpow hz).halaszCoefficientClass h.pos
    (h.isMultiplicative.pmul (ArithmeticFunction.isMultiplicative_cpow z))

/-- For `f` in `C(κ)` and `re z ≤ 0`, the logarithmic-derivative coefficient of the twist
`n ↦ f(n) n ^ z` is the twist of `Λ_f`. -/
theorem HalaszCoefficientClass.halaszCoeff_pmul_cpow (h : HalaszCoefficientClass κ f)
    (hz : z.re ≤ 0) :
    halaszCoeff (f.pmul (ArithmeticFunction.cpow z)) =
      (halaszCoeff f).pmul (ArithmeticFunction.cpow z) :=
  (h.isHalaszCoefficient_halaszCoeff.pmul_cpow hz).halaszCoeff_eq

/-- For `re z = 0`, the twist `n ↦ f(n) n ^ z` is in `C(κ)` exactly when `f` is. -/
theorem halaszCoefficientClass_pmul_cpow_iff (hz : z.re = 0) :
    HalaszCoefficientClass κ (f.pmul (ArithmeticFunction.cpow z)) ↔ HalaszCoefficientClass κ f :=
  ⟨fun h ↦ by simpa using h.pmul_cpow (z := -z) (by rw [neg_re, hz, neg_zero]),
    fun h ↦ h.pmul_cpow hz.le⟩

/-- **Powers with nonpositive real part are in `C(1)`.** For `re z ≤ 0`, the arithmetic function
`n ↦ n ^ z` belongs to `C(1)`. -/
theorem halaszCoefficientClass_cpow (hz : z.re ≤ 0) :
    HalaszCoefficientClass 1 (ArithmeticFunction.cpow z) := by
  have h := halaszCoefficientClass_zeta.pmul_cpow hz
  rwa [zeta_pmul] at h

/-- For `re z ≤ 0`, the logarithmic-derivative coefficient of `n ↦ n ^ z` is `Λ(n) n ^ z`. -/
theorem halaszCoeff_cpow (hz : z.re ≤ 0) (n : ℕ) :
    halaszCoeff (ArithmeticFunction.cpow z) n = Λ n * (n : ℂ) ^ z := by
  have h := halaszCoefficientClass_zeta.halaszCoeff_pmul_cpow hz
  rw [zeta_pmul] at h
  rw [h, ArithmeticFunction.pmul_cpow_apply, halaszCoeff_zeta]

/-! ### Examples -/

/-- For real `t`, the function `n ↦ n ^ (i t)` is in `C(1)`, with coefficient
`Λ(n) n ^ (i t)`. -/
example (t : ℝ) (n : ℕ) : HalaszCoefficientClass 1 (ArithmeticFunction.cpow (t * I)) ∧
    halaszCoeff (ArithmeticFunction.cpow (t * I)) n = Λ n * (n : ℂ) ^ (t * I : ℂ) :=
  ⟨halaszCoefficientClass_cpow (by simp), halaszCoeff_cpow (by simp) n⟩

/-- The function `n ↦ 1 / n` is in `C(1)`: its `L`-series is `ζ(s + 1)`. -/
example : HalaszCoefficientClass 1 (ArithmeticFunction.cpow (-1)) :=
  halaszCoefficientClass_cpow (by simp)

end TauCeti
