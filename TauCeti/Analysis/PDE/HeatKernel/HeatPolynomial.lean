/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Data.Nat.Factorial.DoubleFactorial
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Heat polynomials on the line

The **heat polynomials** are the polynomial solutions

`vₙ(t, x) = ∑_{k ≤ n/2} n! / (k! (n - 2k)!) xⁿ⁻²ᵏ tᵏ`

of the heat equation `∂ₜv = ∂ₓ²v` on `ℝ²`, so `v₀ = 1`, `v₁ = x`, `v₂ = x² + 2t` and
`v₃ = x³ + 6xt`. As in the rest of the heat-kernel files, functions take the time first.

They are the heat flow of the monomials: for `t ≥ 0`, the Cauchy heat potential of `y ↦ yⁿ` is
`vₙ(t, ·)`, so `vₙ(t, x)` is the `n`th moment of the Gaussian law with mean `x` and variance `2t`.
Their exponential generating function is `exp(xz + tz²)`, the solution of the heat equation
with initial value `exp(xz)`. At the negative time `t = -1/2` they are the probabilists'
Hermite polynomials `Heₙ`, and more generally `vₙ(t, x) = sⁿ Heₙ(x / s)` whenever `s² = -2t`
and `s ≠ 0`. The kernel `exp(xz + tz²)` of the generating function is the one in Widder's
representation `u(t, x) = ∫ exp(xz + tz²) dα(z)` of the nonnegative solutions defined for all
negative times.

## Main declarations

* `TauCeti.heatPolynomial`: the heat polynomial `vₙ(t, x)`.
* `TauCeti.hasDerivAt_heatPolynomial_succ`: `∂ₓvₙ₊₁ = (n + 1) vₙ`.
* `TauCeti.hasDerivAt_heatPolynomial_add_two`: `∂ₜvₙ₊₂ = (n + 2)(n + 1) vₙ`.
* `TauCeti.hasDerivAt_heatPolynomial`: every heat polynomial solves the heat equation on `ℝ²`.
* `TauCeti.heatCauchyPotential_eq_integral_gaussianReal`: on the line the Cauchy heat potential
  is the expectation `E g(x - √t Y)` for `Y` with law `N(0, 2)`.
* `TauCeti.heatCauchyPotential_pow`: for `t ≥ 0` the heat flow of `y ↦ yⁿ` is `vₙ`.
* `TauCeti.heatPolynomial_eq_pow_mul_aeval_hermite`, `TauCeti.heatPolynomial_neg_one_div_two`:
  the heat polynomials are rescaled Hermite polynomials.
* `TauCeti.hasSum_heatPolynomial_generating_function`: `∑ₙ vₙ(t, x) zⁿ / n! = exp(xz + tz²)`.

## References

* P. C. Rosenbloom and D. V. Widder, *Expansions in terms of heat polynomials and associated
  functions*, Trans. Amer. Math. Soc. 92 (1959), 220–266.
* D. V. Widder, *The heat equation*, Academic Press, 1975.
* F. Güngör, *Equivalence and symmetries for linear parabolic equations and applications
  revisited*, arXiv:1501.01481, Section 4.2.
-/

public section

noncomputable section

namespace TauCeti

open Finset Polynomial Real MeasureTheory ProbabilityTheory
open scoped Nat NNReal

/-- The **heat polynomial** `vₙ(t, x) = ∑_{k ≤ n/2} n! / (k! (n - 2k)!) xⁿ⁻²ᵏ tᵏ`, a polynomial
solution of the heat equation `∂ₜv = ∂ₓ²v` on `ℝ²` (`TauCeti.hasDerivAt_heatPolynomial`). For
instance `v₂(t, x) = x² + 2t`. -/
def heatPolynomial (n : ℕ) (t x : ℝ) : ℝ :=
  ∑ k ∈ range (n / 2 + 1), (n ! : ℝ) / (k ! * (n - 2 * k)!) * x ^ (n - 2 * k) * t ^ k

/-- The defining formula of the heat polynomials. -/
theorem heatPolynomial_def (n : ℕ) (t x : ℝ) :
    heatPolynomial n t x =
      ∑ k ∈ range (n / 2 + 1), (n ! : ℝ) / (k ! * (n - 2 * k)!) * x ^ (n - 2 * k) * t ^ k :=
  (rfl)

/-- The heat polynomial of degree zero is `1`. -/
@[simp]
theorem heatPolynomial_zero (t x : ℝ) : heatPolynomial 0 t x = 1 := by
  simp [heatPolynomial_def]

/-- The heat polynomial of degree one is `x`. -/
@[simp]
theorem heatPolynomial_one (t x : ℝ) : heatPolynomial 1 t x = x := by
  simp [heatPolynomial_def]

/-- At time zero the heat polynomial `vₙ` is the monomial `xⁿ`. -/
@[simp]
theorem heatPolynomial_apply_zero (n : ℕ) (x : ℝ) : heatPolynomial n 0 x = x ^ n := by
  rw [heatPolynomial_def, sum_range_succ']
  simp [Nat.factorial_ne_zero]

/-- The heat polynomials with the coefficients written as descending factorials,
`n! / (k! (n - 2k)!) = n (n - 1) ⋯ (n - 2k + 1) / k!`. These vanish for `2k > n`, so the sum may
run over any range `k < N` with `n < 2N`. -/
theorem heatPolynomial_eq_sum_descFactorial {n N : ℕ} (hN : n < 2 * N) (t x : ℝ) :
    heatPolynomial n t x =
      ∑ k ∈ range N, (n.descFactorial (2 * k) : ℝ) / k ! * x ^ (n - 2 * k) * t ^ k := by
  rw [heatPolynomial_def]
  refine sum_subset_zero_on_sdiff (range_subset_range.2 (by omega)) (fun k hk ↦ ?_)
    (fun k hk ↦ ?_)
  · simp only [mem_sdiff, mem_range, not_lt] at hk
    simp [Nat.descFactorial_eq_zero_iff_lt.2 (by omega : n < 2 * k)]
  · have hk : 2 * k ≤ n := by simp only [mem_range] at hk; omega
    rw [← Nat.factorial_mul_descFactorial hk]
    push_cast
    field_simp

/-- The heat polynomials as the moments of a Gaussian law: `vₙ(t, x)` is
`∑_{k ≤ n/2} C(n, 2k) (2k - 1)‼ (2t)ᵏ xⁿ⁻²ᵏ`, which is the expansion of `E (x + W)ⁿ` for `W` with
law `N(0, 2t)` when `t ≥ 0`. -/
theorem heatPolynomial_eq_sum_choose (n : ℕ) (t x : ℝ) :
    heatPolynomial n t x =
      ∑ k ∈ range (n / 2 + 1),
        (n.choose (2 * k) * (2 * k - 1)‼ : ℝ) * (2 * t) ^ k * x ^ (n - 2 * k) := by
  rw [heatPolynomial_def]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk : 2 * k ≤ n := by simp only [mem_range] at hk; omega
  rw [Nat.cast_choose ℝ hk, Nat.factorial_two_mul_eq_mul_doubleFactorial]
  push_cast
  field_simp
  ring

/-- A sum over `j ≤ n` whose odd terms vanish is the sum of its even terms. -/
private theorem sum_range_succ_eq_sum_two_mul {M : Type*} [AddCommMonoid M] {n : ℕ}
    {f : ℕ → M} (hf : ∀ k, 2 * k + 1 ≤ n → f (2 * k + 1) = 0) :
    ∑ j ∈ range (n + 1), f j = ∑ k ∈ range (n / 2 + 1), f (2 * k) := by
  rw [show n / 2 + 1 = (n + 1 + 1) / 2 by omega, ← sum_range_ite_even]
  refine sum_congr rfl fun j hj ↦ ?_
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' j
  · simp
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 ⟨k, rfl⟩), hf k (by simpa [Nat.lt_succ_iff] using hj)]

/-! ## The heat equation -/

/-- **The spatial derivative.** `∂ₓvₙ₊₁ = (n + 1) vₙ`: the heat polynomials form an Appell
sequence in `x`. -/
theorem hasDerivAt_heatPolynomial_succ (n : ℕ) (t x : ℝ) :
    HasDerivAt (heatPolynomial (n + 1) t) ((n + 1) * heatPolynomial n t x) x := by
  have h : heatPolynomial (n + 1) t = fun y ↦ ∑ k ∈ range (n + 1),
      ((n + 1).descFactorial (2 * k) : ℝ) / k ! * y ^ (n + 1 - 2 * k) * t ^ k :=
    funext fun y ↦ heatPolynomial_eq_sum_descFactorial (by omega) t y
  rw [h, heatPolynomial_eq_sum_descFactorial (N := n + 1) (by omega), mul_sum]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  convert (((hasDerivAt_pow (n + 1 - 2 * k) x).const_mul
    (((n + 1).descFactorial (2 * k) : ℝ) / k !)).mul_const (t ^ k)) using 1
  have hd : ((n + 1).descFactorial (2 * k) : ℝ) * (n + 1 - 2 * k : ℕ) =
      (n + 1) * n.descFactorial (2 * k) := by
    rw [← Nat.cast_mul, mul_comm, ← Nat.descFactorial_succ, Nat.succ_descFactorial_succ]
    push_cast
    ring
  rw [show n + 1 - 2 * k - 1 = n - 2 * k by omega]
  linear_combination (-(x ^ (n - 2 * k) * t ^ k / k !)) * hd

/-- **The time derivative.** `∂ₜvₙ₊₂ = (n + 2)(n + 1) vₙ`. -/
theorem hasDerivAt_heatPolynomial_add_two (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun s ↦ heatPolynomial (n + 2) s x)
      ((n + 2) * (n + 1) * heatPolynomial n t x) t := by
  have h : (fun s ↦ heatPolynomial (n + 2) s x) = fun s ↦ ∑ k ∈ range (n + 2),
      ((n + 2).descFactorial (2 * k) : ℝ) / k ! * x ^ (n + 2 - 2 * k) * s ^ k :=
    funext fun s ↦ heatPolynomial_eq_sum_descFactorial (by omega) s x
  rw [h, heatPolynomial_eq_sum_descFactorial (N := n + 1) (by omega), mul_sum]
  have hd : HasDerivAt (fun s ↦ ∑ k ∈ range (n + 2),
      ((n + 2).descFactorial (2 * k) : ℝ) / k ! * x ^ (n + 2 - 2 * k) * s ^ k)
      (∑ k ∈ range (n + 2), ((n + 2).descFactorial (2 * k) : ℝ) / k ! * x ^ (n + 2 - 2 * k) *
        (k * t ^ (k - 1))) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k t).const_mul _
  convert hd using 1
  rw [sum_range_succ' _ (n + 1)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, show n + 2 - (2 * k + 1 + 1) = n - 2 * k by omega,
    Nat.succ_descFactorial_succ, Nat.succ_descFactorial_succ, Nat.factorial_succ,
    Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- **The second spatial derivative.** `∂ₓ²vₙ₊₂ = (n + 2)(n + 1) vₙ`. -/
theorem iteratedDeriv_two_heatPolynomial_add_two (n : ℕ) (t x : ℝ) :
    iteratedDeriv 2 (heatPolynomial (n + 2) t) x = (n + 2) * (n + 1) * heatPolynomial n t x := by
  have h : deriv (heatPolynomial (n + 2) t) = fun y ↦ (n + 2 : ℝ) * heatPolynomial (n + 1) t y :=
    funext fun y ↦ (hasDerivAt_heatPolynomial_succ (n + 1) t y).deriv.trans (by push_cast; ring)
  rw [iteratedDeriv_succ, iteratedDeriv_one, h, deriv_const_mul_field']
  beta_reduce
  rw [(hasDerivAt_heatPolynomial_succ n t x).deriv]
  ring

/-- **The heat polynomials solve the heat equation** on `ℝ²`: at every `(t, x)`, the function
`s ↦ vₙ(s, x)` is differentiable at `t` with derivative `∂ₓ²vₙ(t, x)`. -/
theorem hasDerivAt_heatPolynomial (n : ℕ) (t x : ℝ) :
    HasDerivAt (fun s ↦ heatPolynomial n s x) (iteratedDeriv 2 (heatPolynomial n t) x) t := by
  match n with
  | 0 =>
    have h : heatPolynomial 0 t = fun _ ↦ 1 := funext (heatPolynomial_zero t)
    simpa [h, iteratedDeriv_succ] using hasDerivAt_const t (1 : ℝ)
  | 1 =>
    have h : heatPolynomial 1 t = id := funext (heatPolynomial_one t)
    simpa [h, iteratedDeriv_succ] using hasDerivAt_const t x
  | n + 2 =>
    rw [iteratedDeriv_two_heatPolynomial_add_two]
    exact hasDerivAt_heatPolynomial_add_two n t x

/-- The heat polynomials are smooth functions of `(t, x)`. -/
theorem contDiff_heatPolynomial (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (Function.uncurry (heatPolynomial n)) := by
  have h : Function.uncurry (heatPolynomial n) = fun p : ℝ × ℝ ↦ ∑ k ∈ range (n / 2 + 1),
      (n ! : ℝ) / (k ! * (n - 2 * k)!) * p.2 ^ (n - 2 * k) * p.1 ^ k :=
    funext fun p ↦ heatPolynomial_def n p.1 p.2
  rw [h]
  fun_prop

/-! ## The heat flow of the monomials -/

/-- On the line the Cauchy heat potential is a Gaussian expectation:
`u(t, x) = E g(x - √t Y)` for `Y` with law `N(0, 2)`, whose density is the heat kernel `K₁`. -/
theorem heatCauchyPotential_eq_integral_gaussianReal {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → F) (t x : ℝ) :
    heatCauchyPotential g t x = ∫ y, g (x - √t * y) ∂gaussianReal 0 2 := by
  rw [heatCauchyPotential_def, integral_gaussianReal_eq_integral_smul two_ne_zero]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hc : (4 * π * 1) ^ (-(1 : ℝ) / 2) = (√(2 * π * ((2 : ℝ≥0) : ℝ)))⁻¹ := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2) by ring, rpow_neg (by positivity), ← sqrt_eq_rpow]
    congr 2
    push_cast
    ring
  have hK : heatKernel 1 y = gaussianPDFReal 0 2 y := by
    rw [heatKernel_real_apply, gaussianPDFReal, hc]
    congr 2
    push_cast
    ring
  simp only [hK, smul_eq_mul]

/-- **The heat flow of the monomials.** For `t ≥ 0` the Cauchy heat potential of `y ↦ yⁿ` is
the heat polynomial `vₙ(t, ·)`; equivalently `∫ K_t(x - y) yⁿ dy = vₙ(t, x)` for `t > 0`. -/
theorem heatCauchyPotential_pow (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    heatCauchyPotential (fun y : ℝ ↦ y ^ n) t x = heatPolynomial n t x := by
  have hexp : ∀ y : ℝ, (x - √t * y) ^ n =
      ∑ j ∈ range (n + 1), (-√t) ^ j * x ^ (n - j) * n.choose j * y ^ j := fun y ↦ by
    rw [sub_eq_neg_add, add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [heatCauchyPotential_eq_integral_gaussianReal, hexp]
  rw [integral_finsetSum _ fun j _ ↦ (integrable_pow_gaussianReal 0 2 j).const_mul _]
  simp_rw [integral_const_mul]
  rw [sum_range_succ_eq_sum_two_mul fun k _ ↦ ?_, heatPolynomial_eq_sum_choose]
  · refine sum_congr rfl fun k _ ↦ ?_
    have hm := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 2 k
    simp only [sub_zero, NNReal.coe_ofNat] at hm
    rw [hm, pow_mul, neg_sq, sq_sqrt ht, mul_pow]
    ring
  · have hm := TauCeti.Probability.integral_sub_pow_two_mul_add_one_gaussianReal 0 2 k
    simp only [sub_zero] at hm
    rw [hm, mul_zero]

/-! ## Hermite polynomials and the generating function -/

/-- **The heat polynomials are rescaled Hermite polynomials.** If `s² = -2t` and `s ≠ 0`, then
`vₙ(t, x) = sⁿ Heₙ(x / s)`, where `Heₙ = Polynomial.hermite n` is the probabilists' Hermite
polynomial. For `t > 0` the number `s` is imaginary. -/
theorem heatPolynomial_eq_pow_mul_aeval_hermite {t : ℝ} {s : ℂ} (hs : s ^ 2 = -2 * t)
    (hs0 : s ≠ 0) (n : ℕ) (x : ℝ) :
    (heatPolynomial n t x : ℂ) = s ^ n * aeval (x / s : ℂ) (hermite n) := by
  rw [aeval_eq_sum_range, natDegree_hermite, mul_sum]
  have hterm : ∀ m ∈ range (n + 1), s ^ n * ((hermite n).coeff m • ((x : ℂ) / s) ^ m) =
      (hermite n).coeff m * (x : ℂ) ^ m * s ^ (n - m) := fun m hm ↦ by
    rw [pow_sub₀ s hs0 (by simpa [Nat.lt_succ_iff] using hm), zsmul_eq_mul, div_pow]
    field_simp
  rw [sum_congr rfl hterm, ← sum_range_reflect, sum_range_succ_eq_sum_two_mul fun k hk ↦ ?_,
    heatPolynomial_eq_sum_choose]
  · push_cast
    refine sum_congr rfl fun k hk ↦ ?_
    have hk : 2 * k ≤ n := by simp only [mem_range] at hk; omega
    have hc := coeff_hermite_explicit k (n - 2 * k)
    rw [show 2 * k + (n - 2 * k) = n by omega, Nat.choose_symm hk] at hc
    rw [show n - (n - 2 * k) = 2 * k by omega, hc,
      pow_mul, hs]
    have hsign : ((-1 : ℂ) ^ k) * (-2 * t) ^ k = (2 * t) ^ k := by
      rw [← mul_pow]
      ring_nf
    push_cast
    linear_combination
      (-((n.choose (2 * k) : ℂ) * (2 * k - 1 : ℕ)‼ * (x : ℂ) ^ (n - 2 * k))) * hsign
  · rw [coeff_hermite_of_odd_add ⟨n - k - 1, by omega⟩]
    simp

/-- **Heat polynomials at time `-1/2` are the Hermite polynomials:** `vₙ(-1/2, x) = Heₙ(x)`,
where `Heₙ = Polynomial.hermite n` is the probabilists' Hermite polynomial. -/
theorem heatPolynomial_neg_one_div_two (n : ℕ) (x : ℝ) :
    heatPolynomial n (-1 / 2) x = aeval x (hermite n) := by
  have h := heatPolynomial_eq_pow_mul_aeval_hermite (t := -1 / 2) (s := 1) (by norm_num)
    one_ne_zero n x
  rw [one_pow, one_mul, div_one, ← Complex.coe_algebraMap, aeval_algebraMap_apply,
    Complex.coe_algebraMap] at h
  exact_mod_cast h

/-- **The generating function of the heat polynomials.** For all real `t`, `x`, `z`,
`∑ₙ vₙ(t, x) zⁿ / n! = exp(xz + tz²)`. -/
theorem hasSum_heatPolynomial_generating_function (t x z : ℝ) :
    HasSum (fun n ↦ heatPolynomial n t x * z ^ n / n !) (rexp (x * z + t * z ^ 2)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp only [heatPolynomial_apply_zero, ← mul_pow, zero_mul, add_zero, exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp (x * z)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-2 * t : ℂ) two_pos
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact ht (by exact_mod_cast (by simpa using hs.symm : (t : ℂ) = 0))
  rw [← Complex.hasSum_ofReal]
  convert hasSum_hermite_generating_function ((x : ℂ) / s) (s * z) using 1
  · funext n
    push_cast
    rw [heatPolynomial_eq_pow_mul_aeval_hermite hs hs0, mul_pow]
    ring
  · push_cast
    congr 1
    rw [mul_pow, hs]
    field_simp
    ring

end TauCeti
