/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.SpecialFunctions.RegularizedHypergeometric
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import TauCeti.Analysis.SpecialFunctions.Erf.Complex
public import TauCeti.Analysis.SpecialFunctions.Gaussian.RepeatedIntegral
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.HalfInteger
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Connection
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Hermite
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Repeated integrals of the complementary error function

The repeated integrals of `erfc` are

`iⁿ erfc(z) = (2/√π) ∫₀^∞ tⁿ/n! e^{−(z+t)²} dt`, `n ∈ ℕ`,

for complex `z`, with the integral along the horizontal ray `z + t`, `t ≥ 0` (DLMF 7.18.2). They
are the repeated Gaussian integrals `Hh_n` (`TauCeti.repeatedGaussianIntegral`) in another scale,

`iⁿ erfc(z) = (2^{n−1} π)^{−1/2} Hh_n(√2 z)` (DLMF 7.18.12),

by the substitution `t = s/√2`, and their properties are transferred from `Hh_n` and from Weber's
parabolic cylinder function `U(n + ½, w) = e^{w²/4} Hh_n(w)`. The function `i⁻¹ erfc`, which is
`(2/√π) e^{−z²}`, is not part of the family; it is written out where it occurs.

## Main definitions

* `TauCeti.iteratedErfc`: the function `iⁿ erfc(z)`.

## Main results

* `TauCeti.integrableOn_iteratedErfc_integrand`: the defining integral converges absolutely.
* `TauCeti.iteratedErfc_eq_repeatedGaussianIntegral`: the scaling DLMF 7.18.12.
* `TauCeti.iteratedErfc_zero`, `TauCeti.iteratedErfc_one`: `i⁰ erfc = erfc` (DLMF 7.18.1) and
  `i¹ erfc(z) = e^{−z²}/√π − z erfc z`.
* `TauCeti.iteratedErfc_succ_eq_integral`: `iⁿ⁺¹ erfc(z) = ∫₀^∞ iⁿ erfc(z + t) dt` (DLMF 7.18.2).
* `TauCeti.hasDerivAt_iteratedErfc`, `TauCeti.hasDerivAt_iteratedErfc_zero`:
  `(iⁿ⁺¹ erfc)′ = −iⁿ erfc` (DLMF 7.18.3) and `(i⁰ erfc)′(z) = −(2/√π) e^{−z²}`.
* `TauCeti.iteratedDeriv_cexp_sq_mul_iteratedErfc`, `TauCeti.iteratedDeriv_cexp_sq_mul_erfc`: the
  derivatives of `e^{z²} iⁿ erfc(z)`, in particular of `e^{z²} erfc z` (DLMF 7.18.4).
* `TauCeti.iteratedErfc_ode`: the differential equation `W′′ + 2 z W′ − 2 n W = 0` for
  `W(z) = A iⁿ erfc(z) + B iⁿ erfc(−z)` (DLMF 7.18.5).
* `TauCeti.hasSum_iteratedErfc`: the Maclaurin series (DLMF 7.18.6).
* `TauCeti.iteratedErfc_add_two`: the three-term recurrence (DLMF 7.18.7).
* `TauCeti.neg_one_pow_mul_iteratedErfc_add_iteratedErfc_neg`: the relation with the Hermite
  polynomials (DLMF 7.18.8).
* `TauCeti.iteratedErfc_eq_regularizedHGFun`: the relation with Kummer's function (DLMF 7.18.9).
* `TauCeti.iteratedErfc_zero_right`: `iⁿ erfc(0) = 1/(2ⁿ Γ(n/2 + 1))`.
* `TauCeti.iteratedErfc_ofReal_im`, `TauCeti.iteratedErfc_ofReal_re_pos`: reality and positivity on
  the real line.
* `TauCeti.iteratedErfc_ne_zero_of_re_nonneg`, `TauCeti.re_iteratedErfc_succ_div_pos`: in the
  closed right half-plane `Re z ≥ 0`, `iⁿ erfc(z) ≠ 0` and
  `Re(iⁿ⁺¹ erfc(z) / iⁿ erfc(z)) > 0`.

## References

* NIST Digital Library of Mathematical Functions, §7.18, <https://dlmf.nist.gov/7.18>.

The definition and the statements follow B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), files `DLMF/ErrorFunctions/Repeated.lean` and
`DLMF/ErrorFunctions/RepeatedPCF.lean` (`iteratedErfc_tail`, `hasDerivAt_iteratedErfc`,
`iteratedDeriv_scaled_erfc`, `iteratedErfc_ode`, `iteratedErfc_hasSum`, `iteratedErfc_recurrence`,
`iteratedErfc_hermite`, `iteratedErfc_kummerM`, `iteratedErfc_probability`).
-/

public section

noncomputable section

open Complex MeasureTheory Polynomial Set
open scoped Nat Real

namespace TauCeti

/-- The **repeated integrals of the complementary error function**,
`iⁿ erfc(z) = (2/√π) ∫₀^∞ tⁿ/n! e^{−(z+t)²} dt` for `n : ℕ` (DLMF 7.18.2), along the horizontal
ray `z + t`, `t ≥ 0`. -/
def iteratedErfc (n : ℕ) (z : ℂ) : ℂ :=
  2 / (√π : ℂ) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n / (n ! : ℂ) * cexp (-(z + t) ^ 2)

/-- The defining integral of `iⁿ erfc(z)`. -/
theorem iteratedErfc_def (n : ℕ) (z : ℂ) :
    iteratedErfc n z =
      2 / (√π : ℂ) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ n / (n ! : ℂ) * cexp (-(z + t) ^ 2) := (rfl)

/-! ### The scaling to the repeated Gaussian integrals -/

/-- The integrand of `Hh_n(√2 z)` at `√2 t` is `√2ⁿ` times the integrand of `iⁿ erfc(z)` at `t`. -/
private theorem repeatedGaussianIntegral_integrand_sqrt_two (n : ℕ) (z : ℂ) (t : ℝ) :
    ((√2 * t : ℝ) : ℂ) ^ n / n ! * cexp (-((√2 * z + (√2 * t : ℝ)) ^ 2) / 2) =
      (√2 : ℂ) ^ n * ((t : ℂ) ^ n / n ! * cexp (-(z + t) ^ 2)) := by
  have he : -((√2 * z + (√2 * t : ℝ)) ^ 2) / 2 = -(z + t) ^ 2 := by
    rw [ofReal_mul, ← mul_add, neg_div, sq_ofReal_sqrt_two_mul_div_two]
  rw [he, ofReal_mul, mul_pow]
  ring

/-- The defining integral of `iⁿ erfc(z)` converges absolutely, for every `n` and `z`. -/
theorem integrableOn_iteratedErfc_integrand (n : ℕ) (z : ℂ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ n / (n ! : ℂ) * cexp (-(z + t) ^ 2)) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff (fun t : ℝ =>
    (t : ℂ) ^ n / n ! * cexp (-((√2 * z + t) ^ 2) / 2)) 0 (Real.sqrt_pos.2 two_pos)).2
    (by simpa only [mul_zero] using integrableOn_repeatedGaussianIntegral_integrand n (√2 * z))
  simp only [repeatedGaussianIntegral_integrand_sqrt_two] at h
  exact (integrable_const_mul_iff (pow_ne_zero n (ofReal_sqrt_ne_zero two_pos)).isUnit _).1 h

/-- The scaling `iⁿ erfc(z) = 2 / (√π √2ⁿ⁺¹) Hh_n(√2 z)`, with the normalization of
`TauCeti.iteratedErfc_eq_repeatedGaussianIntegral` (DLMF 7.18.12) written as a natural power. -/
theorem iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral (n : ℕ) (z : ℂ) :
    iteratedErfc n z = 2 / (√π * (√2 : ℂ) ^ (n + 1)) * repeatedGaussianIntegral n (√2 * z) := by
  have h := integral_comp_mul_left_Ioi (fun t : ℝ =>
    (t : ℂ) ^ n / n ! * cexp (-((√2 * z + t) ^ 2) / 2)) 0 (Real.sqrt_pos.2 two_pos)
  simp only [repeatedGaussianIntegral_integrand_sqrt_two, mul_zero, integral_const_mul,
    ← repeatedGaussianIntegral_def, real_smul, ofReal_inv] at h
  rw [eq_inv_mul_iff_mul_eq₀ (ofReal_sqrt_ne_zero two_pos), ← mul_assoc, ← pow_succ'] at h
  rw [iteratedErfc_def, ← h]
  field_simp [ofReal_sqrt_ne_zero two_pos]

/-- **DLMF 7.18.12**: `iⁿ erfc(z) = (2^{n−1} π)^{−1/2} Hh_n(√2 z)`, with `Hh_n` the repeated
Gaussian integral `TauCeti.repeatedGaussianIntegral`. -/
theorem iteratedErfc_eq_repeatedGaussianIntegral (n : ℕ) (z : ℂ) :
    iteratedErfc n z =
      ((√(2 ^ ((n : ℝ) - 1) * π))⁻¹ : ℂ) * repeatedGaussianIntegral n (√2 * z) := by
  rw [iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral, Real.sqrt_mul (by positivity),
    n.sqrt_two_rpow_natCast_sub_one]
  push_cast
  field_simp

/-- Passing from `n` to `n + 1` divides the normalization by `√2`. -/
private theorem two_div_mul_sqrt_two (n : ℕ) :
    2 / (√π * (√2 : ℂ) ^ (n + 1 + 1)) * √2 = 2 / (√π * (√2 : ℂ) ^ (n + 1)) := by
  rw [pow_succ _ (n + 1), ← mul_assoc, ← div_div, div_mul_cancel₀ _ (ofReal_sqrt_ne_zero two_pos)]

/-! ### Recurrence and derivatives -/

/-- **The three-term recurrence** (DLMF 7.18.7, for indices at least `2`):
`iⁿ⁺² erfc(z) = −z/(n + 2) iⁿ⁺¹ erfc(z) + 1/(2 (n + 2)) iⁿ erfc(z)`. -/
theorem iteratedErfc_add_two (n : ℕ) (z : ℂ) :
    iteratedErfc (n + 2) z =
      -(z / (n + 2)) * iteratedErfc (n + 1) z + 1 / (2 * (n + 2)) * iteratedErfc n z := by
  have h := repeatedGaussianIntegral_add_two n (√2 * z)
  have hn : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
  simp only [iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral, ← two_div_mul_sqrt_two n,
    ← two_div_mul_sqrt_two (n + 1)]
  set c : ℂ := 2 / (√π * (√2 : ℂ) ^ (n + 1 + 1 + 1))
  field_simp
  linear_combination 2 * c * h + c * repeatedGaussianIntegral n (√2 * z) * -sq_ofReal_sqrt_two

private theorem hasDerivAt_iteratedErfc_of_repeatedGaussianIntegral {n : ℕ} {d z : ℂ}
    (h : HasDerivAt (repeatedGaussianIntegral n) d (√2 * z)) :
    HasDerivAt (iteratedErfc n) (2 / (√π * (√2 : ℂ) ^ (n + 1)) * (d * √2)) z := by
  rw [funext (iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral n)]
  exact (h.comp z (hasDerivAt_const_mul (√2 : ℂ))).const_mul _

/-- The derivative of `iⁿ erfc` in terms of `iⁿ erfc` and `iⁿ⁺¹ erfc`:
`(iⁿ erfc)′(z) = −2 (z iⁿ erfc(z) + (n + 1) iⁿ⁺¹ erfc(z))` for every `n : ℕ`. -/
theorem hasDerivAt_iteratedErfc_neg_two_mul (n : ℕ) (z : ℂ) :
    HasDerivAt (iteratedErfc n)
      (-(2 * (z * iteratedErfc n z + (n + 1) * iteratedErfc (n + 1) z))) z := by
  refine (hasDerivAt_iteratedErfc_of_repeatedGaussianIntegral
    (hasDerivAt_repeatedGaussianIntegral n (√2 * z))).congr_deriv ?_
  rw [iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral n,
    iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral (n + 1), ← two_div_mul_sqrt_two n]
  set c : ℂ := 2 / (√π * (√2 : ℂ) ^ (n + 1 + 1))
  linear_combination (-c * (z * √2 * repeatedGaussianIntegral n (√2 * z) +
    (n + 1) * repeatedGaussianIntegral (n + 1) (√2 * z))) * sq_ofReal_sqrt_two

/-- **DLMF 7.18.3**: `(iⁿ⁺¹ erfc)′ = −iⁿ erfc` for `n : ℕ`. -/
theorem hasDerivAt_iteratedErfc (n : ℕ) (z : ℂ) :
    HasDerivAt (iteratedErfc (n + 1)) (-iteratedErfc n z) z := by
  refine (hasDerivAt_iteratedErfc_of_repeatedGaussianIntegral
    (hasDerivAt_repeatedGaussianIntegral_succ n (√2 * z))).congr_deriv ?_
  rw [iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral, ← two_div_mul_sqrt_two n]
  ring

/-- Each `iⁿ erfc` is entire. -/
@[fun_prop]
theorem differentiable_iteratedErfc (n : ℕ) : Differentiable ℂ (iteratedErfc n) :=
  fun z => (hasDerivAt_iteratedErfc_neg_two_mul n z).differentiableAt

/-- `(iⁿ⁺¹ erfc)′ = −iⁿ erfc`, as a function. -/
@[simp]
theorem deriv_iteratedErfc_succ (n : ℕ) : deriv (iteratedErfc (n + 1)) = -iteratedErfc n :=
  funext fun z => (hasDerivAt_iteratedErfc n z).deriv

/-- **`i⁰ erfc = erfc`** (DLMF 7.18.1). -/
@[simp]
theorem iteratedErfc_zero : iteratedErfc 0 = Complex.erfc := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_sqrt_ne_zero Real.pi_pos
  have hd (z : ℂ) : HasDerivAt (iteratedErfc 0) (-(2 / (√π : ℂ) * cexp (-z ^ 2))) z := by
    refine (hasDerivAt_iteratedErfc_of_repeatedGaussianIntegral
      (hasDerivAt_repeatedGaussianIntegral_zero (√2 * z))).congr_deriv ?_
    rw [neg_div, sq_ofReal_sqrt_two_mul_div_two, zero_add, pow_one]
    field_simp [ofReal_sqrt_ne_zero two_pos]
  have h0 : iteratedErfc 0 0 = 1 := by
    have h := repeatedGaussianIntegral_zero_ofReal_eq_erfc 0
    rw [ofReal_zero, zero_div, Real.erfc_zero, mul_one, Real.sqrt_div Real.pi_pos.le,
      ofReal_div] at h
    rw [iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral, mul_zero, h, zero_add, pow_one]
    field_simp [ofReal_sqrt_ne_zero two_pos]
    exact sq_ofReal_sqrt_two.symm
  funext z
  refine sub_eq_zero.1 ((is_const_of_deriv_eq_zero ((differentiable_iteratedErfc 0).sub
    Complex.differentiable_erfc) (fun w => ?_) z 0).trans ?_)
  · rw [((hd w).sub (Complex.hasDerivAt_erfc w)).deriv, sub_self]
  · rw [Pi.sub_apply, h0, Complex.erfc_zero, sub_self]

/-- `(i⁰ erfc)′(z) = −(2/√π) e^{−z²}`: the case that `TauCeti.hasDerivAt_iteratedErfc` leaves
out. -/
theorem hasDerivAt_iteratedErfc_zero (z : ℂ) :
    HasDerivAt (iteratedErfc 0) (-(2 / (√π : ℂ)) * cexp (-z ^ 2)) z := by
  rw [iteratedErfc_zero]
  exact (Complex.hasDerivAt_erfc z).congr_deriv (by ring)

/-- `i¹ erfc(z) = e^{−z²}/√π − z erfc z`: the recurrence DLMF 7.18.7 at `n = 1`, with
`i⁻¹ erfc(z) = (2/√π) e^{−z²}` written out. -/
theorem iteratedErfc_one (z : ℂ) :
    iteratedErfc 1 z = cexp (-z ^ 2) / √π - z * Complex.erfc z := by
  have h := (hasDerivAt_iteratedErfc_neg_two_mul 0 z).unique
    (iteratedErfc_zero ▸ Complex.hasDerivAt_erfc z)
  rw [iteratedErfc_zero, Nat.cast_zero, zero_add, one_mul] at h
  linear_combination -h / 2

/-- **DLMF 7.18.5**: for all constants `A` and `B`, the function
`W(z) = A iⁿ erfc(z) + B iⁿ erfc(−z)` solves `W′′ + 2 z W′ − 2 n W = 0`. -/
theorem iteratedErfc_ode (n : ℕ) (A B z : ℂ) :
    deriv^[2] (fun w => A * iteratedErfc n w + B * iteratedErfc n (-w)) z +
        2 * z * deriv (fun w => A * iteratedErfc n w + B * iteratedErfc n (-w)) z -
      2 * n * (A * iteratedErfc n z + B * iteratedErfc n (-z)) = 0 := by
  -- the first derivative of a combination, for constants `A`, `B` and any index
  have hd (m : ℕ) (a b w : ℂ) :
      HasDerivAt (fun w => a * iteratedErfc m w + b * iteratedErfc m (-w))
        (a * -(2 * (w * iteratedErfc m w + (m + 1) * iteratedErfc (m + 1) w)) -
          b * -(2 * (-w * iteratedErfc m (-w) + (m + 1) * iteratedErfc (m + 1) (-w)))) w := by
    refine (((hasDerivAt_iteratedErfc_neg_two_mul m w).const_mul a).add
      (((hasDerivAt_iteratedErfc_neg_two_mul m (-w)).comp w (hasDerivAt_neg w)).const_mul b)
      ).congr_deriv ?_
    ring
  have hd' (w : ℂ) :
      HasDerivAt (fun w => A * iteratedErfc (n + 1) w + -B * iteratedErfc (n + 1) (-w))
      (-(A * iteratedErfc n w + B * iteratedErfc n (-w))) w := by
    refine (((hasDerivAt_iteratedErfc n w).const_mul A).add
      (((hasDerivAt_iteratedErfc n (-w)).comp w (hasDerivAt_neg w)).const_mul (-B))
      ).congr_deriv ?_
    ring
  -- `W′ = −2 (w W + (n + 1) W₁)`, with `W₁` the combination of index `n + 1` for `A` and `−B`
  have h1 : deriv (fun w => A * iteratedErfc n w + B * iteratedErfc n (-w)) = fun w =>
      -2 * (w * (A * iteratedErfc n w + B * iteratedErfc n (-w)) +
        (n + 1) * (A * iteratedErfc (n + 1) w + -B * iteratedErfc (n + 1) (-w))) := by
    funext w
    rw [(hd n A B w).deriv]
    ring
  have h2 := ((((hasDerivAt_id' z).mul (hd n A B z)).add
    ((hd' z).const_mul (n + 1 : ℂ))).const_mul (-2)).deriv
  have hsecond := (congrArg (fun f : ℂ → ℂ => deriv f z) h1).trans h2
  rw [Function.iterate_succ_apply', Function.iterate_one, hsecond, (hd n A B z).deriv]
  ring

/-- The weighted function `e^{z²} iⁿ erfc(z)` has derivative `−2 (n + 1) e^{z²} iⁿ⁺¹ erfc(z)`. -/
theorem hasDerivAt_cexp_sq_mul_iteratedErfc (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w => cexp (w ^ 2) * iteratedErfc n w)
      (-2 * (n + 1) * (cexp (z ^ 2) * iteratedErfc (n + 1) z)) z := by
  refine ((hasDerivAt_pow 2 z).cexp.mul (hasDerivAt_iteratedErfc_neg_two_mul n z)).congr_deriv ?_
  push_cast
  ring

/-- The `k`-th derivative of the weighted function `e^{z²} iⁿ erfc(z)` is
`(−2)ᵏ (n + k)!/n! e^{z²} iⁿ⁺ᵏ erfc(z)`. -/
theorem iteratedDeriv_cexp_sq_mul_iteratedErfc (n k : ℕ) :
    iteratedDeriv k (fun z => cexp (z ^ 2) * iteratedErfc n z) =
      fun z => (-2) ^ k * ((n + k) ! / n ! : ℂ) * (cexp (z ^ 2) * iteratedErfc (n + k) z) := by
  induction k with
  | zero =>
    have hn : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    simp [hn]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [((hasDerivAt_cexp_sq_mul_iteratedErfc (n + k) z).const_mul _).deriv, ← add_assoc,
      Nat.factorial_succ (n + k)]
    push_cast
    ring

/-- **DLMF 7.18.4**: `(d/dz)ⁿ (e^{z²} erfc z) = (−1)ⁿ 2ⁿ n! e^{z²} iⁿ erfc(z)`. -/
theorem iteratedDeriv_cexp_sq_mul_erfc (n : ℕ) (z : ℂ) :
    iteratedDeriv n (fun z => cexp (z ^ 2) * Complex.erfc z) z =
      (-1) ^ n * 2 ^ n * n ! * cexp (z ^ 2) * iteratedErfc n z := by
  rw [← iteratedErfc_zero, iteratedDeriv_cexp_sq_mul_iteratedErfc]
  simp only [zero_add, Nat.factorial_zero, Nat.cast_one, div_one, neg_pow (2 : ℂ)]
  ring

/-! ### Repeated integration -/

/-- The function `t ↦ iⁿ erfc(z + t)` along the horizontal ray from `z` is integrable on
`(0, ∞)`. -/
theorem integrableOn_iteratedErfc_add (n : ℕ) (z : ℂ) :
    IntegrableOn (fun t : ℝ => iteratedErfc n (z + t)) (Ioi 0) := by
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun t : ℝ => repeatedGaussianIntegral n (√2 * z + t)) 0 (Real.sqrt_pos.2 two_pos)).2
    (by simpa only [mul_zero] using integrableOn_repeatedGaussianIntegral_add n (√2 * z))
  simp only [iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral, mul_add, ← ofReal_mul]
  exact h.const_mul _

/-- **`iⁿ⁺¹ erfc` is the integral of `iⁿ erfc` along the ray** (DLMF 7.18.2):
`iⁿ⁺¹ erfc(z) = ∫₀^∞ iⁿ erfc(z + t) dt`. -/
theorem iteratedErfc_succ_eq_integral (n : ℕ) (z : ℂ) :
    iteratedErfc (n + 1) z = ∫ t in Ioi (0 : ℝ), iteratedErfc n (z + t) := by
  have h := integral_comp_mul_left_Ioi
    (fun t : ℝ => repeatedGaussianIntegral n (√2 * z + t)) 0 (Real.sqrt_pos.2 two_pos)
  simp only [mul_zero, ← repeatedGaussianIntegral_succ_eq_integral, real_smul, ofReal_inv] at h
  simp only [iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral, mul_add, ← ofReal_mul,
    integral_const_mul]
  rw [h, ← two_div_mul_sqrt_two n, mul_assoc, mul_inv_cancel_left₀ (ofReal_sqrt_ne_zero two_pos)]

/-! ### Kummer's function, the Maclaurin series and the Hermite polynomials -/

/-- `iⁿ erfc` through Weber's function `U(n + ½, √2 z) = e^{z²/2} Hh_n(√2 z)`. -/
theorem iteratedErfc_eq_parabolicCylinderU (n : ℕ) (z : ℂ) :
    iteratedErfc n z = 2 / (√π * (√2 : ℂ) ^ (n + 1)) *
      (cexp (-(z ^ 2 / 2)) * parabolicCylinderU (n + 1 / 2) (√2 * z)) := by
  rw [parabolicCylinderU_nat_add_one_half, sq_ofReal_sqrt_two_mul_div_four, ← mul_assoc (cexp _),
    Complex.exp_neg_mul_exp, one_mul, iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral]

/-- **`iⁿ erfc` through Kummer's function** (DLMF 7.18.9). With `M(a, b, z) = Γ(b) 𝐌(a, b, z)`,
where `𝐌` is `Complex.regularizedHGFun`,
`iⁿ erfc(z) = e^{−z²} (M(n/2 + ½, ½, z²) / (2ⁿ Γ(n/2 + 1)) − z M(n/2 + 1, 3/2, z²) /
(2ⁿ⁻¹ Γ(n/2 + ½)))`; here `1/2ⁿ⁻¹` is written `2/2ⁿ`. -/
theorem iteratedErfc_eq_regularizedHGFun (n : ℕ) (z : ℂ) :
    iteratedErfc n z = cexp (-z ^ 2) *
      (Gamma (1 / 2) * regularizedHGFun {(n / 2 + 1 / 2 : ℂ)} {1 / 2} (z ^ 2) /
          (2 ^ n * Gamma (n / 2 + 1)) -
        2 * z * (Gamma (3 / 2) * regularizedHGFun {(n / 2 + 1 : ℂ)} {3 / 2} (z ^ 2)) /
          (2 ^ n * Gamma (n / 2 + 1 / 2))) := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_sqrt_ne_zero Real.pi_pos
  -- parameters, powers of `2` and arguments of the even and odd solutions at `(n + ½, √2 z)`
  have p₁ : ((n : ℂ) + 1 / 2) / 2 + 1 / 4 = n / 2 + 1 / 2 := by ring
  have p₂ : (3 / 4 : ℂ) + (n + 1 / 2) / 2 = n / 2 + 1 := by ring
  have p₃ : (1 / 4 : ℂ) + (n + 1 / 2) / 2 = n / 2 + 1 / 2 := by ring
  have p₄ : ((n : ℂ) + 1 / 2) / 2 + 3 / 4 = n / 2 + 1 := by ring
  have q₁ : (2 : ℂ) ^ (-((n : ℂ) / 2 + 1 / 2)) = ((√2 : ℂ) ^ (n + 1))⁻¹ := by
    rw [← Nat.two_cpow_neg_natCast_div_two]
    push_cast
    congr 1
    ring
  have q₂ : (2 : ℂ) ^ (-(((n : ℂ) + 1 / 2) / 2 - 1 / 4)) = ((√2 : ℂ) ^ n)⁻¹ := by
    rw [← Nat.two_cpow_neg_natCast_div_two]
    congr 1
    ring
  have he : cexp (-z ^ 2) = cexp (-(z ^ 2 / 2)) * cexp (-(z ^ 2 / 2)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  let c := 2 / (√π * (√2 : ℂ) ^ (n + 1))
  have hs := n.ofReal_sqrt_pow_mul_self (x := 2) zero_le_two
  push_cast at hs
  have even : c * (√π * ((√2 : ℂ) ^ (n + 1))⁻¹) = 1 / 2 ^ n := by
    dsimp [c]
    rw [← hs, pow_succ]
    field_simp [ofReal_sqrt_ne_zero two_pos]
    rw [sq_ofReal_sqrt_two]
  have odd : c * (√π * ((√2 : ℂ) ^ n)⁻¹) * √2 = 2 / 2 ^ n := by
    dsimp [c]
    rw [← hs, pow_succ]
    field_simp [ofReal_sqrt_ne_zero two_pos]
  rw [iteratedErfc_eq_parabolicCylinderU, parabolicCylinderU_def]
  simp only [parabolicCylinderEven_def, parabolicCylinderOdd_def, p₁, p₂, p₃, p₄, q₁, q₂,
    sq_ofReal_sqrt_two_mul_div_two, neg_div, sq_ofReal_sqrt_two_mul_div_four, he]
  set M := Gamma (1 / 2) * regularizedHGFun {(n : ℂ) / 2 + 1 / 2} {1 / 2} (z ^ 2)
  set N := Gamma (3 / 2) * regularizedHGFun {(n : ℂ) / 2 + 1} {3 / 2} (z ^ 2)
  set E := cexp (-(z ^ 2 / 2))
  linear_combination E ^ 2 * M / Gamma (n / 2 + 1) * even -
    E ^ 2 * z * N / Gamma (n / 2 + 1 / 2) * odd

/-- **The value at the origin**: `iⁿ erfc(0) = 1/(2ⁿ Γ(n/2 + 1))`. -/
@[simp]
theorem iteratedErfc_zero_right (n : ℕ) :
    iteratedErfc n 0 = 1 / (2 ^ n * Gamma (n / 2 + 1)) := by
  have hΓ : Gamma 2⁻¹ ≠ 0 := Gamma_ne_zero_of_re_pos (by norm_num)
  rw [iteratedErfc_eq_regularizedHGFun, zero_pow two_ne_zero, regularizedHGFun_zero,
    regularizedHGFunCoeff]
  simp [hΓ]

/-- DLMF 7.18.9 after Kummer's transformation, which absorbs the factor `e^{−z²}`. -/
private theorem iteratedErfc_eq_regularizedHGFun_neg_sq (n : ℕ) (z : ℂ) :
    iteratedErfc n z =
      1 / (2 ^ n * Gamma (n / 2 + 1)) *
          (Gamma (1 / 2) * regularizedHGFun {-(n / 2 : ℂ)} {1 / 2} (-z ^ 2)) +
        -2 * z / (2 ^ n * Gamma (n / 2 - 1 / 2 + 1)) *
          (Gamma (3 / 2) * regularizedHGFun {-(n / 2 - 1 / 2 : ℂ)} {3 / 2} (-z ^ 2)) := by
  have p₁ : (1 / 2 : ℂ) - (n / 2 + 1 / 2) = -(n / 2) := by ring
  have p₂ : (3 / 2 : ℂ) - (n / 2 + 1) = -(n / 2 - 1 / 2) := by ring
  have he := Complex.exp_neg_mul_exp (z ^ 2)
  have p₃ : (n : ℂ) / 2 - 1 / 2 + 1 = n / 2 + 1 / 2 := by ring
  rw [iteratedErfc_eq_regularizedHGFun, regularizedHGFun_singleton_eq_exp_mul (n / 2 + 1 / 2),
    regularizedHGFun_singleton_eq_exp_mul (n / 2 + 1), p₁, p₂, p₃]
  set M := regularizedHGFun {-(n / 2 : ℂ)} {1 / 2} (-z ^ 2)
  set N := regularizedHGFun {-(n / 2 - 1 / 2 : ℂ)} {3 / 2} (-z ^ 2)
  linear_combination (Gamma (1 / 2) * M / (2 ^ n * Gamma (n / 2 + 1)) -
    2 * z * (Gamma (3 / 2) * N) / (2 ^ n * Gamma (n / 2 + 1 / 2))) * he

/-- **The Maclaurin series of `iⁿ erfc`** (DLMF 7.18.6):
`iⁿ erfc(z) = ∑ₖ (−1)ᵏ zᵏ / (2ⁿ⁻ᵏ k! Γ(1 + (n − k)/2))` for every `z`. The terms with `k > n` and
`k − n` even vanish, at the poles of `Γ`. -/
theorem hasSum_iteratedErfc (n : ℕ) (z : ℂ) :
    HasSum (fun k : ℕ => (-1) ^ k * z ^ k /
      (2 ^ ((n : ℤ) - k) * k ! * Gamma (1 + (n - k) / 2))) (iteratedErfc n z) := by
  -- the powers `2^{n − j}` for `j = 2 k` and `j = 2 k + 1`
  have h4 (k : ℕ) : (2 : ℂ) ^ ((n : ℤ) - (2 * k : ℕ)) = 2 ^ n / 4 ^ k := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, pow_mul]
    norm_num
  have h4' (k : ℕ) : (2 : ℂ) ^ ((n : ℤ) - (2 * k + 1 : ℕ)) = 2 ^ n / 4 ^ k / 2 := by
    rw [← h4, div_eq_mul_inv _ (2 : ℂ), ← zpow_sub_one₀ two_ne_zero]
    push_cast
    congr 1
    ring
  have coeff (s : ℂ) (k : ℕ) :
      z ^ (2 * k) / Gamma (s - k + 1) =
        (-z ^ 2) ^ k * ((ascPochhammer ℂ k).eval (-s) / Gamma (s + 1)) := by
    rw [ascPochhammer_eval_neg_div_Gamma, ← mul_div_assoc, ← mul_pow, neg_mul_neg, mul_one, pow_mul]
  rw [iteratedErfc_eq_regularizedHGFun_neg_sq]
  refine HasSum.even_add_odd
    (((hasSum_Gamma_one_half_mul_regularizedHGFun _ _).mul_left _).congr_fun fun k => ?_)
    (((hasSum_Gamma_three_halves_mul_regularizedHGFun _ _).mul_left _).congr_fun fun k => ?_)
  · have hp : 1 + ((n : ℂ) - (2 * k : ℕ)) / 2 = n / 2 - k + 1 := by push_cast; ring
    rw [h4, hp, (even_two_mul k).neg_one_pow, one_mul]
    calc _ = 4 ^ k / (2 ^ n * (2 * k)!) * (z ^ (2 * k) / Gamma (n / 2 - k + 1)) := by
          field_simp
      _ = _ := by rw [coeff, mul_pow]; ring
  · have hp : 1 + ((n : ℂ) - (2 * k + 1 : ℕ)) / 2 = n / 2 - 1 / 2 - k + 1 := by push_cast; ring
    rw [h4', hp, (odd_two_mul_add_one k).neg_one_pow, pow_succ z]
    calc _ = -2 * z * 4 ^ k / (2 ^ n * (2 * k + 1)!) *
          (z ^ (2 * k) / Gamma (n / 2 - 1 / 2 - k + 1)) := by
          field_simp
      _ = _ := by rw [coeff, mul_pow]; ring

/-- **`iⁿ erfc` and the Hermite polynomials** (DLMF 7.18.8):
`(−1)ⁿ iⁿ erfc(z) + iⁿ erfc(−z) = i⁻ⁿ / (2ⁿ⁻¹ n!) H_n(i z)`. The physicists' Hermite polynomial is
written through Mathlib's `Polynomial.hermite` as `H_n(w) = √2ⁿ He_n(√2 w)`, and `i⁻ⁿ / 2ⁿ⁻¹` as
`2 (−i)ⁿ / 2ⁿ`. -/
theorem neg_one_pow_mul_iteratedErfc_add_iteratedErfc_neg (n : ℕ) (z : ℂ) :
    (-1) ^ n * iteratedErfc n z + iteratedErfc n (-z) =
      2 * (-I) ^ n / (2 ^ n * n !) * ((√2 : ℂ) ^ n * aeval (√2 * (I * z)) (hermite n)) := by
  have hπ : (√π : ℂ) ≠ 0 := ofReal_sqrt_ne_zero Real.pi_pos
  have hU := parabolicCylinderU_neg (n + 1 / 2) (√2 * z)
  have hsin : Complex.sin (π * (n + 1 / 2)) = (-1) ^ n := by
    rw [mul_add, mul_one_div, Complex.sin_add_pi_div_two, mul_comm]
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) (Real.cos_nat_mul_pi n)
  have hΓ : (1 / 2 : ℂ) + (n + 1 / 2) = n + 1 := by ring
  rw [hsin, hΓ, Gamma_nat_eq_factorial] at hU
  let c := 2 / (√π * (√2 : ℂ) ^ (n + 1))
  have hs := n.ofReal_sqrt_pow_mul_self (x := 2) zero_le_two
  push_cast at hs
  have scalar : c * π * (√(2 / π) : ℂ) = 2 / 2 ^ n * (√2 : ℂ) ^ n := by
    dsimp [c]
    rw [Real.sqrt_div zero_le_two, ofReal_div, ← hs, pow_succ,
      ← mul_self_ofReal_sqrt Real.pi_pos.le]
    field_simp [ofReal_sqrt_ne_zero two_pos]
  calc
    _ = c * cexp (-(z ^ 2 / 2)) * (π / (n ! : ℂ) *
        parabolicCylinderV (n + 1 / 2) (√2 * z)) := by
      rw [iteratedErfc_eq_parabolicCylinderU, iteratedErfc_eq_parabolicCylinderU, neg_sq,
        mul_neg, hU]
      unfold c
      ring
    _ = _ := by
      rw [parabolicCylinderV_natCast_add_one_half, sq_ofReal_sqrt_two_mul_div_four,
        mul_left_comm (√2 : ℂ) I z]
      have h : c * π * (√(2 / π) : ℂ) * (cexp (-(z ^ 2 / 2)) * cexp (z ^ 2 / 2)) =
          2 / 2 ^ n * (√2 : ℂ) ^ n := by rw [Complex.exp_neg_mul_exp, mul_one, scalar]
      linear_combination (-I) ^ n * aeval (I * (√2 * z)) (hermite n) / (n ! : ℂ) * h

/-! ### The real line -/

/-- On the real line, `iⁿ erfc(x)` is a positive multiple of `Hh_n(√2 x)`. -/
private theorem iteratedErfc_ofReal (n : ℕ) (x : ℝ) :
    iteratedErfc n x =
      ((2 / (√π * √2 ^ (n + 1)) : ℝ) : ℂ) * repeatedGaussianIntegral n ((√2 * x : ℝ) : ℂ) := by
  rw [iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral]
  push_cast
  rfl

/-- `iⁿ erfc(x)` is real for real `x`. -/
@[simp]
theorem iteratedErfc_ofReal_im (n : ℕ) (x : ℝ) : (iteratedErfc n x).im = 0 := by
  rw [iteratedErfc_ofReal, im_ofReal_mul, repeatedGaussianIntegral_ofReal_im, mul_zero]

/-- `iⁿ erfc(x) > 0` for real `x`. -/
theorem iteratedErfc_ofReal_re_pos (n : ℕ) (x : ℝ) : 0 < (iteratedErfc n x).re := by
  rw [iteratedErfc_ofReal, re_ofReal_mul]
  have := (repeatedGaussianIntegral_ofReal_pos n (√2 * x)).2
  positivity

/-- In the closed right half-plane `Re z ≥ 0`, `iⁿ erfc(z) ≠ 0` for every `n : ℕ`. -/
theorem iteratedErfc_ne_zero_of_re_nonneg (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    iteratedErfc n z ≠ 0 := by
  rw [iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral]
  refine mul_ne_zero (div_ne_zero two_ne_zero (mul_ne_zero (ofReal_sqrt_ne_zero Real.pi_pos)
    (pow_ne_zero _ (ofReal_sqrt_ne_zero two_pos)))) ?_
  refine repeatedGaussianIntegral_ne_zero_of_re_nonneg n ?_
  rw [re_ofReal_mul]
  exact mul_nonneg (Real.sqrt_nonneg 2) hz

/-- In the closed right half-plane `Re z ≥ 0`, the ratio `iⁿ⁺¹ erfc(z) / iⁿ erfc(z)` has positive
real part for every `n : ℕ`. -/
theorem re_iteratedErfc_succ_div_pos (n : ℕ) {z : ℂ} (hz : 0 ≤ z.re) :
    0 < (iteratedErfc (n + 1) z / iteratedErfc n z).re := by
  have hratio : iteratedErfc (n + 1) z / iteratedErfc n z =
      ((√2)⁻¹ : ℝ) * (repeatedGaussianIntegral (n + 1) (√2 * z) /
        repeatedGaussianIntegral n (√2 * z)) := by
    rw [iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral (n + 1),
      iteratedErfc_eq_two_div_mul_repeatedGaussianIntegral n, ← two_div_mul_sqrt_two n]
    have h2 : (√2 : ℂ) ≠ 0 := ofReal_sqrt_ne_zero two_pos
    have hc : (2 : ℂ) / (√π * (√2 : ℂ) ^ (n + 1 + 1)) ≠ 0 :=
      div_ne_zero two_ne_zero (mul_ne_zero (ofReal_sqrt_ne_zero Real.pi_pos) (pow_ne_zero _ h2))
    push_cast
    field_simp [h2, hc]
  rw [hratio, re_ofReal_mul]
  refine mul_pos (inv_pos.2 (Real.sqrt_pos.2 two_pos))
    (re_repeatedGaussianIntegral_succ_div_pos n ?_)
  rw [re_ofReal_mul]
  exact mul_nonneg (Real.sqrt_nonneg 2) hz

end TauCeti
