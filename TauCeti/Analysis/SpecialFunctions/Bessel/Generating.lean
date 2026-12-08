/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
public import TauCeti.Analysis.SpecialFunctions.Bessel.J
public import TauCeti.Analysis.SpecialFunctions.Exp.Laurent
import TauCeti.Analysis.Complex.Laurent.Expansion
import TauCeti.Data.Int.SubNatNatFiber

/-!
# The Bessel generating functions, Jacobi–Anger expansions, and Neumann addition theorem

For `t ≠ 0` and every complex `z`, the Bessel functions of integer order are the Laurent
coefficients of `e^{z(t − t⁻¹)/2}`:

`∑_{m ∈ ℤ} tᵐ J_m(z) = e^{z(t − t⁻¹)/2}`  (DLMF 10.12.1),

and the series converges absolutely by `summable_norm_iff` over `ℂ`.
At `t = e^{iθ}` and `t = i e^{iθ}` this gives the
Jacobi–Anger expansions `e^{iz sin θ} = ∑ₘ e^{imθ} J_m(z)` and
`e^{iz cos θ} = ∑ₘ iᵐ e^{imθ} J_m(z)`, and, by `J_{−m} = (−1)ᵐ J_m`, the cosine and sine series

* `cos(z sin θ) = J₀(z) + 2 ∑_{k ≥ 1} cos 2kθ J_{2k}(z)`  (DLMF 10.12.2),
* `sin(z sin θ) = 2 ∑_{k ≥ 0} sin (2k + 1)θ J_{2k+1}(z)`  (DLMF 10.12.2),
* `cos(z cos θ) = J₀(z) + 2 ∑_{k ≥ 1} (−1)ᵏ cos 2kθ J_{2k}(z)`  (DLMF 10.12.3),
* `sin(z cos θ) = 2 ∑_{k ≥ 0} (−1)ᵏ cos (2k + 1)θ J_{2k+1}(z)`  (DLMF 10.12.3),

for all complex `z` and `θ`. At `θ = 0` they give `1 = J₀(z) + 2 ∑_{k ≥ 1} J_{2k}(z)`,
`cos z = J₀(z) + 2 ∑_{k ≥ 1} (−1)ᵏ J_{2k}(z)` and `sin z = 2 ∑_{k ≥ 0} (−1)ᵏ J_{2k+1}(z)`
(DLMF 10.12.4–10.12.6).

Since `I_n(z) = (−i)ⁿ J_n(iz)` for every integer `n`, the same expansions hold for the modified
Bessel functions of integer order: `∑_{m ∈ ℤ} tᵐ I_m(z) = e^{z(t + t⁻¹)/2}` (DLMF 10.35.1), the
expansions of `e^{z cos θ}` and `e^{z sin θ}` (DLMF 10.35.2–10.35.3), with their even and odd parts
`cosh` and `sinh`, and their values at `θ = 0` (DLMF 10.35.4–10.35.6), such as
`e^{±z} = I₀(z) + 2 ∑_{k ≥ 1} (±1)ᵏ I_k(z)`.

The generating function also yields Neumann’s addition theorem (DLMF 10.23.2):
`J_n(x + y) = ∑_{k ∈ ℤ} J_{n-k}(x) J_k(y)` for complex `x` and `y` and integer `n`.

## Main results

* `Complex.hasSum_besselJ_generating`: the generating function (DLMF 10.12.1), and
  `Complex.hasSum_besselJ_generating_fiber`, its Laurent coefficients as sums over the pairs of
  indices of the product of two exponential series.
* `Complex.summable_norm_besselJ_int`: `∑_{m ∈ ℤ} ‖J_m(z)‖ < ∞`.
* `Complex.besselJ_int_eq_expLaurentCoeff`: `J_n(z)` is
  `TauCeti.expLaurentCoeff (z / 2) (-z / 2) n`.
* `Complex.hasSum_besselJ_addition`: `J_n(x + y) = ∑_{k ∈ ℤ} J_{n-k}(x) J_k(y)` (DLMF 10.23.2).
* `Complex.hasSum_exp_mul_I_mul_besselJ`, `Complex.hasSum_I_zpow_mul_exp_mul_I_mul_besselJ`: the
  exponential Jacobi–Anger expansions.
* `Complex.hasSum_cos_mul_besselJ_even`, `Complex.hasSum_sin_mul_besselJ_odd`: DLMF 10.12.2.
* `Complex.hasSum_neg_one_pow_mul_cos_mul_besselJ_even`,
  `Complex.hasSum_neg_one_pow_mul_cos_mul_besselJ_odd`: DLMF 10.12.3.
* `Complex.hasSum_besselJ_even`, `Complex.hasSum_neg_one_pow_mul_besselJ_even`,
  `Complex.hasSum_neg_one_pow_mul_besselJ_odd`: DLMF 10.12.4–10.12.6.
* `Complex.hasSum_besselI_generating`: the generating function of `I_m` (DLMF 10.35.1).
* `Complex.hasSum_cos_mul_besselI`: `e^{z cos θ} = I₀(z) + 2 ∑_{k ≥ 1} cos kθ I_k(z)`
  (DLMF 10.35.2), with its even and odd parts `Complex.hasSum_cos_mul_besselI_even` and
  `Complex.hasSum_cos_mul_besselI_odd`.
* `Complex.hasSum_sin_mul_besselI_odd_add_cos_mul_besselI_even`: the expansion of `e^{z sin θ}`
  (DLMF 10.35.3), with its even and odd parts `Complex.hasSum_neg_one_pow_mul_cos_mul_besselI_even`
  and `Complex.hasSum_neg_one_pow_mul_sin_mul_besselI_odd`.
* `Complex.hasSum_neg_one_pow_mul_besselI_even`, `Complex.hasSum_besselI_succ`,
  `Complex.hasSum_neg_one_pow_mul_besselI_succ`, `Complex.hasSum_besselI_even`,
  `Complex.hasSum_besselI_odd`: DLMF 10.35.4–10.35.6.

## Implementation notes

The generating function is the Cauchy product of the exponential series of `zt/2` and `−z/(2t)`,
regrouped by the difference of the two indices (`Int.subNatNatFiberEquiv`); each diagonal is `tⁿ`
times the power series of `J_n(z)` (`Complex.hasSum_besselJ_natCast`), and the negative orders come
from the same diagonal sum at `(−z, t⁻¹)` with `J_{−n}(z) = J_n(−z)`
(`Complex.besselJ_neg_comm`). The cosine and sine series fold a bilateral series with even or odd
coefficients by one argument for both parities.

The expansions of `I_n` are those of `J_n` at `iz`, through
`Complex.besselI_int_eq_neg_I_zpow_mul_besselJ_I_mul`; the expansion of `e^{z cos θ}` interleaves
its odd and even parts.

Neumann’s addition theorem uses uniqueness of Laurent coefficients to identify `J_n(z)` with
`TauCeti.expLaurentCoeff (z / 2) (-z / 2) n`, then applies
`TauCeti.hasSum_expLaurentCoeff_mul_expLaurentCoeff`.

The generating function and the cosine and sine series are adapted from
`hasSum_besselJ_generating_function` in `DLMF/Bessel/Generating.lean`,
`hasSum_besselJ_jacobiAnger` and `summable_norm_besselJ_int` in `DLMF/Bessel/BesselIntegral.lean`,
and `hasSum_besselJ_int_cos_sin`, `hasSum_besselJ_cos` and `hasSum_besselJ_sin` in
`DLMF/Bessel/WeberSeries.lean` of B. Braams' lean-DLMF (Apache-2.0).

## References

* NIST *Digital Library of Mathematical Functions*, §§10.12 and 10.35,
  <https://dlmf.nist.gov/10.12>, <https://dlmf.nist.gov/10.35>.
* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944, §§2.1–2.22.
-/

public section

noncomputable section

open scoped Nat Real

namespace Complex

open TauCeti

/-- A diagonal of the product of the exponential series of `zt/2` and `−z/(2t)` is `tⁿ J_n(z)`. -/
private theorem hasSum_diagonal (z : ℂ) {t : ℂ} (ht : t ≠ 0) (n : ℕ) :
    HasSum (fun k : ℕ => (z / 2 * t) ^ (k + n) / (k + n)! * ((-(z / 2) * t⁻¹) ^ k / k !))
      (t ^ n * besselJ n z) := by
  refine ((hasSum_besselJ_natCast n z).mul_left (t ^ n)).congr_fun fun k => ?_
  have h₁ : ((k + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h₂ : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [add_comm k n] at h₁ ⊢
  simp only [mul_pow, inv_pow]
  rw [neg_pow]
  field_simp
  ring

/-- The terms of the product of the exponential series of `zt/2` and `−z/(2t)` whose indices
differ by `m ∈ ℤ` sum to `tᵐ J_m(z)`: this is the `m`-th Laurent coefficient of the generating
function `e^{z(t − t⁻¹)/2}`. -/
theorem hasSum_besselJ_generating_fiber (z : ℂ) {t : ℂ} (ht : t ≠ 0) (m : ℤ) :
    HasSum (fun p : ((fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) ⁻¹' {m}) =>
      (z / 2 * t) ^ p.val.1 / p.val.1 ! * ((-(z / 2) * t⁻¹) ^ p.val.2 / p.val.2 !))
      (t ^ m * besselJ m z) := by
  rw [← (Int.subNatNatFiberEquiv m).hasSum_iff]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simp only [Function.comp_def, Int.subNatNatFiberEquiv_apply, Int.toNat_natCast,
      Int.toNat_neg_natCast, add_zero, Int.cast_natCast, zpow_natCast]
    exact hasSum_diagonal z ht n
  · -- The diagonal `p.2 − p.1 = n` is the diagonal `n` at `(−z, t⁻¹)`, which exchanges the two
    -- exponential series; `J_n(−z) = J_{−n}(z)` (`Complex.besselJ_neg_comm`) moves the sign to the
    -- order.
    have h := hasSum_diagonal (-z) (inv_ne_zero ht) n
    have hx' : -(-z / 2) * t⁻¹⁻¹ = z / 2 * t := by rw [inv_inv]; ring
    have hy' : -z / 2 * t⁻¹ = -(z / 2) * t⁻¹ := by ring
    rw [hx', hy'] at h
    rw [Int.cast_neg, besselJ_neg_comm]
    simp only [Function.comp_def, Int.subNatNatFiberEquiv_apply, Int.toNat_natCast,
      Int.toNat_neg_natCast, neg_neg, add_zero, Int.cast_natCast, zpow_neg, zpow_natCast,
      ← inv_pow]
    simpa only [mul_comm ((z / 2 * t) ^ _ / _)] using h

/-- The generating function of the Bessel functions of integer order (DLMF 10.12.1): for every
complex `z` and `t ≠ 0`, `∑_{m ∈ ℤ} tᵐ J_m(z) = e^{z(t − t⁻¹)/2}`, with absolute convergence. -/
theorem hasSum_besselJ_generating (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun m : ℤ => t ^ m * besselJ m z) (cexp (z / 2 * (t - t⁻¹))) := by
  set x := z / 2 * t
  set y := -(z / 2) * t⁻¹
  have hx : HasSum (fun k : ℕ => x ^ k / k !) (cexp x) := by
    simpa only [exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp x
  have hy : HasSum (fun k : ℕ => y ^ k / k !) (cexp y) := by
    simpa only [exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp y
  have hf := (hx.mul hy (summable_mul_of_summable_norm hx.summable.norm hy.summable.norm))
    |>.tsum_fiberwise fun p : ℕ × ℕ => (p.1 : ℤ) - p.2
  have hxy : x + y = z / 2 * (t - t⁻¹) := by ring
  rw [← exp_add, hxy] at hf
  exact hf.congr_fun fun m => (hasSum_besselJ_generating_fiber z ht m).tsum_eq.symm

/-- The Bessel functions of integer order are absolutely summable: `∑_{m ∈ ℤ} ‖J_m(z)‖ < ∞`. -/
theorem summable_norm_besselJ_int (z : ℂ) : Summable fun m : ℤ => ‖besselJ m z‖ :=
  summable_norm_iff.2 (by simpa using (hasSum_besselJ_generating z one_ne_zero).summable)

/-- For integer order `n`, `J_n(z)` is the Laurent coefficient of degree `n` of
`t ↦ exp ((z / 2) * t + (-z / 2) / t)` on the punctured plane (DLMF 10.12.1). -/
theorem besselJ_int_eq_expLaurentCoeff (z : ℂ) (n : ℤ) :
    besselJ n z = expLaurentCoeff (z / 2) (-z / 2) n := by
  have h : HasLaurentSeriesOnAnnulus (fun t => exp (z / 2 * t + (-z / 2) / t))
      (fun m : ℤ => besselJ m z) 0 0 ⊤ := by
    refine hasLaurentSeriesOnAnnulus_of_hasSum fun t ht => ?_
    have hexp : z / 2 * (t - t⁻¹) = z / 2 * t + (-z / 2) / t := by
      simp only [div_eq_mul_inv]
      ring
    simpa only [sub_zero, smul_eq_mul, hexp] using hasSum_besselJ_generating z ht
  exact congrFun (h.coeff_unique (hasLaurentSeriesOnAnnulus_expLaurentCoeff (z / 2) (-z / 2))) n

/-- Neumann’s addition theorem (DLMF 10.23.2): `J_n(x + y)` is the sum of
`J_{n-k}(x) J_k(y)` over all integer orders `k`. -/
theorem hasSum_besselJ_addition (x y : ℂ) (n : ℤ) :
    HasSum (fun k : ℤ => besselJ (↑(n - k) : ℂ) x * besselJ k y) (besselJ n (x + y)) := by
  simpa only [besselJ_int_eq_expLaurentCoeff, add_div, neg_add] using
    hasSum_expLaurentCoeff_mul_expLaurentCoeff (x / 2) (-x / 2) (y / 2) (-y / 2) n

/-- The Jacobi–Anger expansion in `sin θ`: for all complex `z` and `θ`,
`e^{iz sin θ} = ∑_{m ∈ ℤ} e^{imθ} J_m(z)`. -/
theorem hasSum_exp_mul_I_mul_besselJ (z θ : ℂ) :
    HasSum (fun m : ℤ => exp (m * θ * I) * besselJ m z) (exp (z * sin θ * I)) := by
  have h := hasSum_besselJ_generating z (exp_ne_zero (θ * I))
  -- `e^{iθ} - e^{-iθ} = 2 sinh(iθ) = 2i sin θ`.
  have harg : z / 2 * (exp (θ * I) - exp (-(θ * I))) = z * sin θ * I := by
    rw [← two_sinh, sinh_mul_I]
    ring
  rw [← exp_neg, harg] at h
  refine h.congr_fun fun m => ?_
  rw [← exp_intCast_mul, mul_assoc]

/-- The Jacobi–Anger expansion in `cos θ`: for all complex `z` and `θ`,
`e^{iz cos θ} = ∑_{m ∈ ℤ} iᵐ e^{imθ} J_m(z)`. -/
theorem hasSum_I_zpow_mul_exp_mul_I_mul_besselJ (z θ : ℂ) :
    HasSum (fun m : ℤ => I ^ m * exp (m * θ * I) * besselJ m z) (exp (z * cos θ * I)) := by
  -- Shift the expansion in `sin` by `π/2`: `sin (θ + π/2) = cos θ` and
  -- `e^{im(θ + π/2)} = iᵐ e^{imθ}`.
  have h := hasSum_exp_mul_I_mul_besselJ z (θ + π / 2)
  rw [sin_add_pi_div_two] at h
  refine h.congr_fun fun m => ?_
  rw [show (m : ℂ) * (θ + π / 2) * I = m * θ * I + m * (π / 2 * I) by ring, exp_add,
    exp_intCast_mul, exp_pi_div_two_mul_I]
  ring

/-- The bilateral cosine series `∑_{m ∈ ℤ} cos mθ J_m(z) = cos(z sin θ)`. -/
private theorem hasSum_cos_mul_besselJ_int (z θ : ℂ) :
    HasSum (fun m : ℤ => cos (m * θ) * besselJ m z) (cos (z * sin θ)) := by
  have h := ((hasSum_exp_mul_I_mul_besselJ z θ).add
    (hasSum_exp_mul_I_mul_besselJ z (-θ))).div_const 2
  -- `2 cos x = e^{ix} + e^{-ix}` for the summands (`x = mθ`) and the sum (`x = z sin θ`).
  simp only [sin_neg, mul_neg, neg_mul] at h
  convert h using 1
  · funext m
    have hc := two_cos (m * θ)
    rw [neg_mul] at hc
    linear_combination besselJ m z / 2 * hc
  · have hc := two_cos (z * sin θ)
    rw [neg_mul] at hc
    linear_combination hc / 2

/-- The bilateral sine series `∑_{m ∈ ℤ} sin mθ J_m(z) = sin(z sin θ)`. -/
private theorem hasSum_sin_mul_besselJ_int (z θ : ℂ) :
    HasSum (fun m : ℤ => sin (m * θ) * besselJ m z) (sin (z * sin θ)) := by
  have h := ((hasSum_exp_mul_I_mul_besselJ z θ).sub
    (hasSum_exp_mul_I_mul_besselJ z (-θ))).mul_left (-I / 2)
  -- `2 sin x = (e^{-ix} - e^{ix}) i` for the summands (`x = mθ`) and the sum (`x = z sin θ`).
  simp only [sin_neg, mul_neg, neg_mul] at h
  convert h using 1
  · funext m
    have hs := two_sin (m * θ)
    rw [neg_mul] at hs
    linear_combination besselJ m z / 2 * hs
  · have hs := two_sin (z * sin θ)
    rw [neg_mul] at hs
    linear_combination hs / 2

/-- A bilateral series `∑_{m ∈ ℤ} c_m J_m(z) = s` whose coefficients have the parity of `r < 2`,
`c_{−m} = (−1)ʳ c_m`, folds to `∑_{k ≥ 0} 2 c_{2k+r} J_{2k+r}(z) = s + c₀ J₀(z)`: the terms at `n`
and `−n` add up to `(1 + (−1)ⁿ⁺ʳ) c_n J_n(z)`, which vanishes unless `n ≡ r` modulo `2`. -/
private theorem hasSum_two_mul_besselJ_of_int {z s : ℂ} {c : ℤ → ℂ} {r : ℕ} (hr : r < 2)
    (hc : ∀ m, c (-m) = (-1) ^ r * c m) (h : HasSum (fun m : ℤ => c m * besselJ m z) s) :
    HasSum (fun k : ℕ => 2 * (c ((2 * k + r : ℕ) : ℤ) * besselJ (((2 * k + r : ℕ) : ℤ) : ℂ) z))
      (s + c 0 * besselJ ((0 : ℤ) : ℂ) z) := by
  -- `HasSum.nat_add_neg` sums the pairs `c_n J_n(z) + c_{−n} J_{−n}(z)`, `n : ℕ`, to
  -- `s + c₀ J₀(z)`; here the orders are cast `ℕ → ℤ → ℂ`, as in `fun m : ℤ => c m * besselJ m z`.
  have hpair (n : ℕ) : (1 + (-1) ^ (n + r)) * (c n * besselJ ((n : ℤ) : ℂ) z) =
      c n * besselJ ((n : ℤ) : ℂ) z + c (-n) * besselJ ((-n : ℤ) : ℂ) z := by
    rw [hc, Int.cast_neg, besselJ_neg_int, zpow_natCast, pow_add]
    ring
  have h₁ : HasSum (fun n : ℕ => (1 + (-1) ^ (n + r)) * (c n * besselJ ((n : ℤ) : ℂ) z))
      (s + c 0 * besselJ ((0 : ℤ) : ℂ) z) :=
    h.nat_add_neg.congr_fun hpair
  have hzero : ∀ n ∉ Set.range (fun k : ℕ => 2 * k + r),
      (1 + (-1 : ℂ) ^ (n + r)) * (c n * besselJ ((n : ℤ) : ℂ) z) = 0 := by
    intro n hn
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · -- `n` is odd, so `(−1)ⁿ = −1`.
      simp only [add_zero, range_two_mul, Set.mem_ofPred_eq, Nat.not_even_iff_odd] at hn
      rw [add_zero, hn.neg_one_pow]
      ring
    · -- `n` is even, so `(−1)ⁿ⁺¹ = −1`.
      simp only [range_two_mul_add_one, Set.mem_ofPred_eq, Nat.not_odd_iff_even] at hn
      rw [hn.add_one.neg_one_pow]
      ring
  have hinj : Function.Injective (fun k : ℕ => 2 * k + r) :=
    (add_left_injective r).comp (mul_right_injective₀ (two_ne_zero' ℕ))
  convert (hinj.hasSum_iff hzero).2 h₁ using 2 with k
  rw [Function.comp_apply, Even.neg_one_pow ⟨k + r, by ring⟩]
  ring

/-- A bilateral series `∑_{m ∈ ℤ} c_m J_m(z) = s` with even coefficients `c_{−m} = c_m` folds to
`s = c₀ J₀(z) + 2 ∑_{k ≥ 1} c_{2k} J_{2k}(z)`, the odd terms cancelling. -/
private theorem hasSum_besselJ_even_of_int {z s : ℂ} {c : ℤ → ℂ} (hc : ∀ m, c (-m) = c m)
    (h : HasSum (fun m : ℤ => c m * besselJ m z) s) :
    HasSum (fun k : ℕ => 2 * (c (2 * k + 2) * besselJ (2 * k + 2) z))
      (s - c 0 * besselJ 0 z) := by
  have h₀ := hasSum_two_mul_besselJ_of_int (r := 0) two_pos (by simpa using hc) h
  -- Drop the term `k = 0`, which is `2 c₀ J₀(z)`.
  convert (hasSum_nat_add_iff' 1).2 h₀ using 1
  · funext k
    -- The order of the term `k + 1` is `2k + 2`.
    have hk : ((2 * (k + 1) + 0 : ℕ) : ℤ) = 2 * k + 2 := by push_cast; ring
    rw [hk]
    push_cast
    ring
  · simp only [Finset.sum_range_one, mul_zero, add_zero, Nat.cast_zero, Int.cast_zero]
    ring

/-- A bilateral series `∑_{m ∈ ℤ} c_m J_m(z) = s` with odd coefficients `c_{−m} = −c_m` folds to
`s = 2 ∑_{k ≥ 0} c_{2k+1} J_{2k+1}(z)`, the even terms cancelling. -/
private theorem hasSum_besselJ_odd_of_int {z s : ℂ} {c : ℤ → ℂ} (hc : Function.Odd c)
    (h : HasSum (fun m : ℤ => c m * besselJ m z) s) :
    HasSum (fun k : ℕ => 2 * (c (2 * k + 1) * besselJ (2 * k + 1) z)) s := by
  have h₁ := hasSum_two_mul_besselJ_of_int (r := 1) one_lt_two
    (fun m => by rw [pow_one, neg_one_mul]; exact hc m) h
  rw [hc.map_zero, zero_mul, add_zero] at h₁
  convert h₁ using 3 with k
  -- The order of the term `k` is `2k + 1`.
  have hk : ((2 * k + 1 : ℕ) : ℤ) = 2 * k + 1 := by push_cast; ring
  rw [hk]
  push_cast
  ring

/-- The Jacobi–Anger cosine series in `sin θ` (DLMF 10.12.2):
`cos(z sin θ) = J₀(z) + 2 ∑_{k ≥ 1} cos 2kθ J_{2k}(z)`. At `θ = 0` it is DLMF 10.12.4,
`1 = J₀(z) + 2 ∑_{k ≥ 1} J_{2k}(z)`. -/
theorem hasSum_cos_mul_besselJ_even (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * (cos ((2 * k + 2) * θ) * besselJ (2 * k + 2) z))
      (cos (z * sin θ) - besselJ 0 z) := by
  simpa using hasSum_besselJ_even_of_int (c := fun m : ℤ => cos (m * θ))
    (fun m => by rw [Int.cast_neg, neg_mul, cos_neg]) (hasSum_cos_mul_besselJ_int z θ)

/-- The Jacobi–Anger sine series in `sin θ` (DLMF 10.12.2):
`sin(z sin θ) = 2 ∑_{k ≥ 0} sin (2k + 1)θ J_{2k+1}(z)`. -/
theorem hasSum_sin_mul_besselJ_odd (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * (sin ((2 * k + 1) * θ) * besselJ (2 * k + 1) z))
      (sin (z * sin θ)) := by
  simpa using hasSum_besselJ_odd_of_int (c := fun m : ℤ => sin (m * θ))
    (fun m => by simp only [Int.cast_neg, neg_mul, sin_neg]) (hasSum_sin_mul_besselJ_int z θ)

/-- The Jacobi–Anger cosine series in `cos θ` (DLMF 10.12.3):
`cos(z cos θ) = J₀(z) + 2 ∑_{k ≥ 1} (−1)ᵏ cos 2kθ J_{2k}(z)`. -/
theorem hasSum_neg_one_pow_mul_cos_mul_besselJ_even (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ (k + 1) * cos ((2 * k + 2) * θ) * besselJ (2 * k + 2) z))
      (cos (z * cos θ) - besselJ 0 z) := by
  have h := hasSum_cos_mul_besselJ_even z (π / 2 - θ)
  rw [sin_pi_div_two_sub] at h
  refine h.congr_fun fun k => ?_
  -- `(2k + 2)(π/2 - θ) = (k + 1)π - (2k + 2)θ`, and `cos` is `π`-antiperiodic.
  have harg : (2 * k + 2) * (π / 2 - θ) = ((k + 1 : ℕ) : ℂ) * π - (2 * k + 2) * θ := by
    push_cast
    ring
  rw [harg, cos_antiperiodic.nat_mul_sub_eq, cos_neg]

/-- The Jacobi–Anger sine series in `cos θ` (DLMF 10.12.3):
`sin(z cos θ) = 2 ∑_{k ≥ 0} (−1)ᵏ cos (2k + 1)θ J_{2k+1}(z)`. -/
theorem hasSum_neg_one_pow_mul_cos_mul_besselJ_odd (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ k * cos ((2 * k + 1) * θ) * besselJ (2 * k + 1) z))
      (sin (z * cos θ)) := by
  have h := hasSum_sin_mul_besselJ_odd z (π / 2 - θ)
  rw [sin_pi_div_two_sub] at h
  refine h.congr_fun fun k => ?_
  -- `(2k + 1)(π/2 - θ) = (π/2 - (2k + 1)θ) + kπ`, and `sin` is `π`-antiperiodic.
  have harg : (2 * k + 1) * (π / 2 - θ) = π / 2 - (2 * k + 1) * θ + (k : ℂ) * π := by ring
  rw [harg, sin_antiperiodic.add_nat_mul_eq, sin_pi_div_two_sub]

/-- DLMF 10.12.4, the Jacobi–Anger cosine series in `sin θ` at `θ = 0`:
`1 = J₀(z) + 2 ∑_{k ≥ 1} J_{2k}(z)`. -/
theorem hasSum_besselJ_even (z : ℂ) :
    HasSum (fun k : ℕ => 2 * besselJ (2 * k + 2) z) (1 - besselJ 0 z) := by
  simpa using hasSum_cos_mul_besselJ_even z 0

/-- DLMF 10.12.5, the Jacobi–Anger cosine series in `cos θ` at `θ = 0`:
`cos z = J₀(z) + 2 ∑_{k ≥ 1} (−1)ᵏ J_{2k}(z)`. -/
theorem hasSum_neg_one_pow_mul_besselJ_even (z : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ (k + 1) * besselJ (2 * k + 2) z)) (cos z - besselJ 0 z) := by
  simpa using hasSum_neg_one_pow_mul_cos_mul_besselJ_even z 0

/-- DLMF 10.12.6, the Jacobi–Anger sine series in `cos θ` at `θ = 0`:
`sin z = 2 ∑_{k ≥ 0} (−1)ᵏ J_{2k+1}(z)`. -/
theorem hasSum_neg_one_pow_mul_besselJ_odd (z : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ k * besselJ (2 * k + 1) z)) (sin z) := by
  simpa using hasSum_neg_one_pow_mul_cos_mul_besselJ_odd z 0

/-! ### The modified Bessel functions of integer order -/

/-- The generating function of the modified Bessel functions of integer order (DLMF 10.35.1): for
every complex `z` and `t ≠ 0`, `∑_{m ∈ ℤ} tᵐ I_m(z) = e^{z(t + t⁻¹)/2}`. -/
theorem hasSum_besselI_generating (z : ℂ) {t : ℂ} (ht : t ≠ 0) :
    HasSum (fun m : ℤ => t ^ m * besselI m z) (cexp (z / 2 * (t + t⁻¹))) := by
  -- `I_m(z) = (−i)ᵐ J_m(iz)`, so this is the generating function of `J_m` at `(iz, −it)`.
  have h := hasSum_besselJ_generating (I * z) (mul_ne_zero (neg_ne_zero.2 I_ne_zero) ht)
  have harg : I * z / 2 * (-I * t - (-I * t)⁻¹) = z / 2 * (t + t⁻¹) := by
    rw [mul_inv, inv_neg, inv_I, neg_neg]
    linear_combination (-(z / 2) * (t + t⁻¹)) * I_sq
  rw [harg] at h
  refine h.congr_fun fun m => ?_
  rw [besselI_int_eq_neg_I_zpow_mul_besselJ_I_mul, mul_zpow]
  ring

/-- `I_{2k}(z) = (−1)ᵏ J_{2k}(iz)`. -/
private theorem besselI_two_mul (k : ℕ) (z : ℂ) :
    besselI (2 * k) z = (-1) ^ k * besselJ (2 * k) (I * z) := by
  have h := besselI_int_eq_neg_I_zpow_mul_besselJ_I_mul (2 * k) z
  push_cast at h
  rw [h, zpow_mul, zpow_ofNat, neg_sq, I_sq, zpow_natCast]

/-- `I_{2k+1}(z) = −i (−1)ᵏ J_{2k+1}(iz)`. -/
private theorem besselI_two_mul_add_one (k : ℕ) (z : ℂ) :
    besselI (2 * k + 1) z = -I * ((-1) ^ k * besselJ (2 * k + 1) (I * z)) := by
  have h := besselI_int_eq_neg_I_zpow_mul_besselJ_I_mul (2 * k + 1) z
  push_cast at h
  rw [h, zpow_add_one₀ (neg_ne_zero.2 I_ne_zero), zpow_mul, zpow_ofNat, neg_sq, I_sq,
    zpow_natCast]
  ring

/-- The even part of the expansion of `e^{z cos θ}` (DLMF 10.35.2):
`cosh(z cos θ) = I₀(z) + 2 ∑_{k ≥ 1} cos 2kθ I_{2k}(z)`. -/
theorem hasSum_cos_mul_besselI_even (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * (cos ((2 * k + 2) * θ) * besselI (2 * k + 2) z))
      (cosh (z * cos θ) - besselI 0 z) := by
  have h := hasSum_neg_one_pow_mul_cos_mul_besselJ_even (I * z) θ
  have h₀ := besselI_two_mul 0 z
  rw [show I * z * cos θ = z * cos θ * I by ring, cos_mul_I] at h
  simp only [Nat.cast_zero, mul_zero, pow_zero, one_mul] at h₀
  rw [h₀]
  refine h.congr_fun fun k => ?_
  have hk := besselI_two_mul (k + 1) z
  push_cast at hk
  rw [show (2 : ℂ) * k + 2 = 2 * (k + 1) by ring, hk]
  ring

/-- The odd part of the expansion of `e^{z cos θ}` (DLMF 10.35.2):
`sinh(z cos θ) = 2 ∑_{k ≥ 0} cos (2k + 1)θ I_{2k+1}(z)`. -/
theorem hasSum_cos_mul_besselI_odd (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * (cos ((2 * k + 1) * θ) * besselI (2 * k + 1) z))
      (sinh (z * cos θ)) := by
  have h := (hasSum_neg_one_pow_mul_cos_mul_besselJ_odd (I * z) θ).mul_left (-I)
  have hv : -I * (sinh (z * cos θ) * I) = sinh (z * cos θ) := by
    linear_combination -sinh (z * cos θ) * I_sq
  rw [show I * z * cos θ = z * cos θ * I by ring, sin_mul_I, hv] at h
  refine h.congr_fun fun k => ?_
  rw [besselI_two_mul_add_one]
  ring

/-- The expansion of `e^{z cos θ}` in the modified Bessel functions (DLMF 10.35.2):
`e^{z cos θ} = I₀(z) + 2 ∑_{k ≥ 1} cos kθ I_k(z)`, for all complex `z` and `θ`. -/
theorem hasSum_cos_mul_besselI (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * (cos ((k + 1) * θ) * besselI (k + 1) z))
      (cexp (z * cos θ) - besselI 0 z) := by
  -- The terms of odd order `2k + 1` sum to `sinh(z cos θ)`, those of even order `2k + 2` to
  -- `cosh(z cos θ) − I₀(z)`.
  have h := HasSum.even_add_odd
    (f := fun k : ℕ => 2 * (cos ((k + 1) * θ) * besselI (k + 1) z))
    ((hasSum_cos_mul_besselI_odd z θ).congr_fun fun k => by push_cast; rfl)
    ((hasSum_cos_mul_besselI_even z θ).congr_fun fun k => by
      rw [show ((2 * k + 1 : ℕ) : ℂ) + 1 = 2 * k + 2 by push_cast; ring])
  rwa [← cosh_add_sinh, add_sub_right_comm, add_comm]

/-- The cosine series of `cosh(z sin θ)` (DLMF 10.35.3):
`cosh(z sin θ) = I₀(z) + 2 ∑_{k ≥ 1} (−1)ᵏ cos 2kθ I_{2k}(z)`. -/
theorem hasSum_neg_one_pow_mul_cos_mul_besselI_even (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ (k + 1) * cos ((2 * k + 2) * θ) * besselI (2 * k + 2) z))
      (cosh (z * sin θ) - besselI 0 z) := by
  have h := hasSum_cos_mul_besselJ_even (I * z) θ
  have h₀ := besselI_two_mul 0 z
  rw [show I * z * sin θ = z * sin θ * I by ring, cos_mul_I] at h
  simp only [Nat.cast_zero, mul_zero, pow_zero, one_mul] at h₀
  rw [h₀]
  refine h.congr_fun fun k => ?_
  have hk := besselI_two_mul (k + 1) z
  push_cast at hk
  have hs : (-1 : ℂ) ^ (k + 1) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  rw [show (2 : ℂ) * k + 2 = 2 * (k + 1) by ring, hk]
  linear_combination 2 * cos (2 * (k + 1) * θ) * besselJ (2 * (k + 1)) (I * z) * hs

/-- The sine series of `sinh(z sin θ)` (DLMF 10.35.3):
`sinh(z sin θ) = 2 ∑_{k ≥ 0} (−1)ᵏ sin (2k + 1)θ I_{2k+1}(z)`. -/
theorem hasSum_neg_one_pow_mul_sin_mul_besselI_odd (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ k * sin ((2 * k + 1) * θ) * besselI (2 * k + 1) z))
      (sinh (z * sin θ)) := by
  have h := (hasSum_sin_mul_besselJ_odd (I * z) θ).mul_left (-I)
  have hv : -I * (sinh (z * sin θ) * I) = sinh (z * sin θ) := by
    linear_combination -sinh (z * sin θ) * I_sq
  rw [show I * z * sin θ = z * sin θ * I by ring, sin_mul_I, hv] at h
  refine h.congr_fun fun k => ?_
  have hs : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [besselI_two_mul_add_one]
  linear_combination -I * (2 * (sin ((2 * k + 1) * θ) * besselJ (2 * k + 1) (I * z))) * hs

/-- The expansion of `e^{z sin θ}` in the modified Bessel functions (DLMF 10.35.3):
`e^{z sin θ} = I₀(z) + 2 ∑_{k ≥ 0} (−1)ᵏ sin (2k + 1)θ I_{2k+1}(z)
+ 2 ∑_{k ≥ 1} (−1)ᵏ cos 2kθ I_{2k}(z)`, for all complex `z` and `θ`. -/
theorem hasSum_sin_mul_besselI_odd_add_cos_mul_besselI_even (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ k * sin ((2 * k + 1) * θ) * besselI (2 * k + 1) z) +
      2 * ((-1) ^ (k + 1) * cos ((2 * k + 2) * θ) * besselI (2 * k + 2) z))
      (cexp (z * sin θ) - besselI 0 z) := by
  rw [← cosh_add_sinh, add_sub_right_comm, add_comm]
  exact (hasSum_neg_one_pow_mul_sin_mul_besselI_odd z θ).add
    (hasSum_neg_one_pow_mul_cos_mul_besselI_even z θ)

/-- DLMF 10.35.4, the cosine series of `cosh(z sin θ)` at `θ = 0`:
`1 = I₀(z) + 2 ∑_{k ≥ 1} (−1)ᵏ I_{2k}(z)`. -/
theorem hasSum_neg_one_pow_mul_besselI_even (z : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ (k + 1) * besselI (2 * k + 2) z)) (1 - besselI 0 z) := by
  simpa using hasSum_neg_one_pow_mul_cos_mul_besselI_even z 0

/-- DLMF 10.35.5 with the upper sign, the expansion of `e^{z cos θ}` at `θ = 0`:
`e^z = I₀(z) + 2 ∑_{k ≥ 1} I_k(z)`. -/
theorem hasSum_besselI_succ (z : ℂ) :
    HasSum (fun k : ℕ => 2 * besselI (k + 1) z) (cexp z - besselI 0 z) := by
  simpa using hasSum_cos_mul_besselI z 0

/-- DLMF 10.35.5 with the lower sign: `e^{−z} = I₀(z) + 2 ∑_{k ≥ 1} (−1)ᵏ I_k(z)`. -/
theorem hasSum_neg_one_pow_mul_besselI_succ (z : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ (k + 1) * besselI (k + 1) z)) (cexp (-z) - besselI 0 z) := by
  -- `I_n(−z) = (−1)ⁿ I_n(z)`.
  have h := hasSum_besselI_succ (-z)
  have h₀ := besselI_int_neg 0 z
  push_cast at h₀
  rw [h₀, zpow_zero, one_mul] at h
  refine h.congr_fun fun k => ?_
  have hk := besselI_int_neg (k + 1) z
  push_cast at hk
  rw [hk]
  norm_cast

/-- DLMF 10.35.6, the even part of the expansion of `e^{z cos θ}` at `θ = 0`:
`cosh z = I₀(z) + 2 ∑_{k ≥ 1} I_{2k}(z)`. -/
theorem hasSum_besselI_even (z : ℂ) :
    HasSum (fun k : ℕ => 2 * besselI (2 * k + 2) z) (cosh z - besselI 0 z) := by
  simpa using hasSum_cos_mul_besselI_even z 0

/-- DLMF 10.35.6, the odd part of the expansion of `e^{z cos θ}` at `θ = 0`:
`sinh z = 2 ∑_{k ≥ 0} I_{2k+1}(z)`. -/
theorem hasSum_besselI_odd (z : ℂ) :
    HasSum (fun k : ℕ => 2 * besselI (2 * k + 1) z) (sinh z) := by
  simpa using hasSum_cos_mul_besselI_odd z 0

end Complex
