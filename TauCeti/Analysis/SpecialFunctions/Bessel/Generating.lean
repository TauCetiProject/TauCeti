/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.SpecialFunctions.Bessel.J

/-!
# The generating function of the Bessel functions and the Jacobi–Anger expansions

For `t ≠ 0` and every complex `z`, the Bessel functions of integer order are the Laurent
coefficients of `e^{z(t − t⁻¹)/2}`:

`∑_{m ∈ ℤ} tᵐ J_m(z) = e^{z(t − t⁻¹)/2}`  (DLMF 10.12.1),

and the series converges absolutely. At `t = e^{iθ}` and `t = i e^{iθ}` this gives the
Jacobi–Anger expansions `e^{iz sin θ} = ∑ₘ e^{imθ} J_m(z)` and
`e^{iz cos θ} = ∑ₘ iᵐ e^{imθ} J_m(z)`, and, by `J_{−m} = (−1)ᵐ J_m`, the cosine and sine series

* `cos(z sin θ) = J₀(z) + 2 ∑_{k ≥ 1} J_{2k}(z) cos 2kθ`  (DLMF 10.12.2),
* `sin(z sin θ) = 2 ∑_{k ≥ 0} J_{2k+1}(z) sin (2k + 1)θ`  (DLMF 10.12.3),
* `cos(z cos θ) = J₀(z) + 2 ∑_{k ≥ 1} (−1)ᵏ J_{2k}(z) cos 2kθ`  (DLMF 10.12.4),
* `sin(z cos θ) = 2 ∑_{k ≥ 0} (−1)ᵏ J_{2k+1}(z) cos (2k + 1)θ`  (DLMF 10.12.5),
* `1 = J₀(z) + 2 ∑_{k ≥ 1} J_{2k}(z)`  (DLMF 10.12.6),

for all complex `z` and `θ`.

## Main results

* `Complex.hasSum_besselJ_generating`: the generating function (DLMF 10.12.1).
* `Complex.summable_norm_besselJ_int`: `∑_{m ∈ ℤ} ‖J_m(z)‖ < ∞`.
* `Complex.hasSum_exp_mul_I_mul_besselJ`, `Complex.hasSum_I_zpow_mul_exp_mul_I_mul_besselJ`: the
  exponential Jacobi–Anger expansions.
* `Complex.hasSum_besselJ_even_mul_cos`, `Complex.hasSum_besselJ_odd_mul_sin`,
  `Complex.hasSum_neg_one_pow_besselJ_even_mul_cos`,
  `Complex.hasSum_neg_one_pow_besselJ_odd_mul_cos`, `Complex.hasSum_besselJ_even`:
  DLMF 10.12.2–10.12.6.

## Implementation notes

The generating function is the Cauchy product of the exponential series of `zt/2` and `−z/(2t)`,
regrouped by the difference of the two indices; each diagonal is `tⁿ` times the power series of
`J_n(z)` (`Complex.hasSum_besselJ_natCast`), and the negative orders come from the same diagonal
sum at `−t⁻¹` with `J_{−n} = (−1)ⁿ J_n` (`Complex.besselJ_neg_int`).

The generating function and the cosine and sine series are adapted from
`hasSum_besselJ_generating_function` in `DLMF/Bessel/Generating.lean`,
`hasSum_besselJ_jacobiAnger` and `summable_norm_besselJ_int` in `DLMF/Bessel/BesselIntegral.lean`,
and `hasSum_besselJ_int_cos_sin`, `hasSum_besselJ_cos` and `hasSum_besselJ_sin` in
`DLMF/Bessel/WeberSeries.lean` of B. Braams' lean-DLMF (Apache-2.0).

## References

* NIST *Digital Library of Mathematical Functions*, §10.12, <https://dlmf.nist.gov/10.12>.
* G. N. Watson, *A Treatise on the Theory of Bessel Functions*, 2nd ed., Cambridge University
  Press, 1944, §§2.1–2.22.
-/

public section

noncomputable section

open scoped Nat Real

namespace Complex

/-- The diagonal `p.1 − p.2 = n` of `ℕ × ℕ`, indexed by `min p.1 p.2`. -/
private def diagonalEquiv (n : ℤ) :
    ℕ ≃ ((fun p : ℕ × ℕ => (p.1 : ℤ) - p.2) ⁻¹' {n}) where
  toFun k := ⟨(k + n.toNat, k + (-n).toNat), by grind⟩
  invFun p := min p.val.1 p.val.2
  left_inv k := by dsimp; omega
  right_inv p := by
    have := p.property
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at this
    apply Subtype.ext
    apply Prod.ext <;> dsimp <;> omega

/-- A diagonal of the product of the exponential series of `zt/2` and `−z/(2t)` is `tⁿ J_n(z)`. -/
private theorem hasSum_diagonal (z : ℂ) {t : ℂ} (ht : t ≠ 0) (n : ℕ) :
    HasSum (fun k : ℕ => (z / 2 * t) ^ (k + n) / (k + n)! * ((-(z / 2) * t⁻¹) ^ k / k !))
      (t ^ n * besselJ n z) := by
  refine ((hasSum_besselJ_natCast n z).mul_left (t ^ n)).congr_fun fun k => ?_
  have h₁ : ((k + n)! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h₂ : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [add_comm k n] at h₁ ⊢
  simp only [mul_pow, inv_pow]
  field_simp
  rw [neg_pow]
  ring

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
  rw [← exp_add, show x + y = z / 2 * (t - t⁻¹) by ring] at hf
  refine hf.congr_fun fun m => ?_
  rw [← (diagonalEquiv m).tsum_eq]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg m
  · simp only [diagonalEquiv, Equiv.coe_fn_mk, Int.toNat_natCast, Int.toNat_neg_natCast,
      add_zero]
    rw [(hasSum_diagonal z ht n).tsum_eq, Int.cast_natCast, zpow_natCast]
  · -- The diagonal `p.2 − p.1 = n` is the diagonal `n` at `−t⁻¹`, which exchanges `x` and `y`.
    have h := hasSum_diagonal z (neg_ne_zero.2 (inv_ne_zero ht)) n
    rw [inv_neg, inv_inv, show -(z / 2) * -t = x by ring, show z / 2 * -t⁻¹ = y by ring] at h
    simp only [diagonalEquiv, Equiv.coe_fn_mk, Int.toNat_natCast, Int.toNat_neg_natCast,
      neg_neg, add_zero]
    simp_rw [mul_comm (x ^ _ / _)]
    rw [h.tsum_eq, Int.cast_neg, besselJ_neg_int, Int.cast_natCast, zpow_neg, zpow_natCast,
      zpow_natCast]
    ring

/-- The Bessel functions of integer order are absolutely summable: `∑_{m ∈ ℤ} ‖J_m(z)‖ < ∞`. -/
theorem summable_norm_besselJ_int (z : ℂ) : Summable fun m : ℤ => ‖besselJ m z‖ :=
  summable_norm_iff.2 (by simpa using (hasSum_besselJ_generating z one_ne_zero).summable)

/-- The Jacobi–Anger expansion in `sin θ`: for all complex `z` and `θ`,
`e^{iz sin θ} = ∑_{m ∈ ℤ} e^{imθ} J_m(z)`. -/
theorem hasSum_exp_mul_I_mul_besselJ (z θ : ℂ) :
    HasSum (fun m : ℤ => exp (m * θ * I) * besselJ m z) (exp (z * sin θ * I)) := by
  have h := hasSum_besselJ_generating z (exp_ne_zero (θ * I))
  rw [← exp_neg, show z / 2 * (exp (θ * I) - exp (-(θ * I))) = z * sin θ * I by
    rw [sin, ← neg_mul]; field_simp; ring_nf; rw [I_sq]; ring] at h
  refine h.congr_fun fun m => ?_
  rw [← exp_intCast_mul, mul_assoc]

/-- The Jacobi–Anger expansion in `cos θ`: for all complex `z` and `θ`,
`e^{iz cos θ} = ∑_{m ∈ ℤ} iᵐ e^{imθ} J_m(z)`. -/
theorem hasSum_I_zpow_mul_exp_mul_I_mul_besselJ (z θ : ℂ) :
    HasSum (fun m : ℤ => I ^ m * exp (m * θ * I) * besselJ m z) (exp (z * cos θ * I)) := by
  have h := hasSum_besselJ_generating z (mul_ne_zero I_ne_zero (exp_ne_zero (θ * I)))
  rw [mul_inv, inv_I, ← exp_neg, show z / 2 * (I * exp (θ * I) - -I * exp (-(θ * I))) =
    z * cos θ * I by rw [cos, ← neg_mul]; ring] at h
  refine h.congr_fun fun m => ?_
  rw [mul_zpow, ← exp_intCast_mul, mul_assoc (m : ℂ)]

/-- The bilateral cosine series `∑_{m ∈ ℤ} cos mθ J_m(z) = cos(z sin θ)`. -/
private theorem hasSum_cos_mul_besselJ_int (z θ : ℂ) :
    HasSum (fun m : ℤ => cos (m * θ) * besselJ m z) (cos (z * sin θ)) := by
  have h := ((hasSum_exp_mul_I_mul_besselJ z θ).add
    (hasSum_exp_mul_I_mul_besselJ z (-θ))).div_const 2
  rw [sin_neg] at h
  convert h using 1
  · funext m; rw [cos]; ring_nf
  · rw [cos]; ring_nf

/-- The bilateral sine series `∑_{m ∈ ℤ} sin mθ J_m(z) = sin(z sin θ)`. -/
private theorem hasSum_sin_mul_besselJ_int (z θ : ℂ) :
    HasSum (fun m : ℤ => sin (m * θ) * besselJ m z) (sin (z * sin θ)) := by
  have h := ((hasSum_exp_mul_I_mul_besselJ z θ).sub
    (hasSum_exp_mul_I_mul_besselJ z (-θ))).mul_left (-I / 2)
  rw [sin_neg] at h
  convert h using 1
  · funext m; rw [sin]; ring_nf
  · rw [sin]; ring_nf

/-- A bilateral series `∑_{m ∈ ℤ} c_m J_m(z)` with even coefficients `c_{−m} = c_m` folds to
`c₀ J₀(z) + 2 ∑_{k ≥ 1} c_{2k} J_{2k}(z)`, the odd terms cancelling. -/
private theorem hasSum_besselJ_even_of_int {z s : ℂ} {c : ℤ → ℂ} (hc : ∀ m, c (-m) = c m)
    (h : HasSum (fun m : ℤ => c m * besselJ m z) s) :
    HasSum (fun k : ℕ => 2 * (c (2 * k + 2) * besselJ (2 * k + 2) z))
      (s - c 0 * besselJ 0 z) := by
  have h₁ := h.nat_add_neg.congr_fun fun n : ℕ => show
      (1 + (-1) ^ n) * (c n * besselJ (n : ℤ) z) =
        c n * besselJ ((n : ℤ) : ℂ) z + c (-n) * besselJ ((-n : ℤ) : ℂ) z by
    rw [hc, Int.cast_neg, besselJ_neg_int, zpow_natCast]; ring
  have hodd : ∀ n ∉ Set.range (2 * · : ℕ → ℕ),
      (1 + (-1 : ℂ) ^ n) * (c n * besselJ (n : ℤ) z) = 0 := by
    rintro n hn
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact absurd ⟨m, rfl⟩ hn
    · simp [pow_succ, pow_mul]
  have h₂ := (hasSum_nat_add_iff' 1).2 <|
    ((mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0)).hasSum_iff hodd).2 h₁
  convert h₂ using 1
  · funext k
    simp only [Function.comp_apply, pow_mul, neg_one_sq, one_pow]
    push_cast [mul_add_one]
    ring
  · simp; ring

/-- A bilateral series `∑_{m ∈ ℤ} c_m J_m(z)` with odd coefficients `c_{−m} = −c_m` folds to
`2 ∑_{k ≥ 0} c_{2k+1} J_{2k+1}(z)`, the even terms cancelling. -/
private theorem hasSum_besselJ_odd_of_int {z s : ℂ} {c : ℤ → ℂ} (hc : ∀ m, c (-m) = -c m)
    (h : HasSum (fun m : ℤ => c m * besselJ m z) s) :
    HasSum (fun k : ℕ => 2 * (c (2 * k + 1) * besselJ (2 * k + 1) z)) s := by
  have hc₀ : c 0 = 0 := by have := hc 0; rw [neg_zero] at this; linear_combination this / 2
  have h₁ := h.nat_add_neg.congr_fun fun n : ℕ => show
      (1 - (-1) ^ n) * (c n * besselJ (n : ℤ) z) =
        c n * besselJ ((n : ℤ) : ℂ) z + c (-n) * besselJ ((-n : ℤ) : ℂ) z by
    rw [hc, Int.cast_neg, besselJ_neg_int, zpow_natCast]; ring
  rw [hc₀, zero_mul, add_zero] at h₁
  have heven : ∀ n ∉ Set.range (2 * · + 1 : ℕ → ℕ),
      (1 - (-1 : ℂ) ^ n) * (c n * besselJ (n : ℤ) z) = 0 := by
    rintro n hn
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp [pow_mul]
    · exact absurd ⟨m, rfl⟩ hn
  have hinj : Function.Injective (2 * · + 1 : ℕ → ℕ) := fun a b hab => by simpa using hab
  convert (hinj.hasSum_iff heven).2 h₁ using 1
  funext k; simp only [Function.comp_apply, pow_succ, pow_mul]; push_cast; ring

/-- The Jacobi–Anger cosine series in `sin θ` (DLMF 10.12.2):
`cos(z sin θ) = J₀(z) + 2 ∑_{k ≥ 1} J_{2k}(z) cos 2kθ`. -/
theorem hasSum_besselJ_even_mul_cos (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * (cos ((2 * k + 2) * θ) * besselJ (2 * k + 2) z))
      (cos (z * sin θ) - besselJ 0 z) := by
  simpa using hasSum_besselJ_even_of_int (c := fun m : ℤ => cos (m * θ))
    (fun m => by rw [Int.cast_neg, neg_mul, cos_neg]) (hasSum_cos_mul_besselJ_int z θ)

/-- The Jacobi–Anger sine series in `sin θ` (DLMF 10.12.3):
`sin(z sin θ) = 2 ∑_{k ≥ 0} J_{2k+1}(z) sin (2k + 1)θ`. -/
theorem hasSum_besselJ_odd_mul_sin (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * (sin ((2 * k + 1) * θ) * besselJ (2 * k + 1) z))
      (sin (z * sin θ)) := by
  simpa using hasSum_besselJ_odd_of_int (c := fun m : ℤ => sin (m * θ))
    (fun m => by rw [Int.cast_neg, neg_mul, sin_neg]) (hasSum_sin_mul_besselJ_int z θ)

/-- The Jacobi–Anger cosine series in `cos θ` (DLMF 10.12.4):
`cos(z cos θ) = J₀(z) + 2 ∑_{k ≥ 1} (−1)ᵏ J_{2k}(z) cos 2kθ`. -/
theorem hasSum_neg_one_pow_besselJ_even_mul_cos (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ (k + 1) * cos ((2 * k + 2) * θ) * besselJ (2 * k + 2) z))
      (cos (z * cos θ) - besselJ 0 z) := by
  have h := hasSum_besselJ_even_mul_cos z (π / 2 - θ)
  rw [sin_pi_div_two_sub] at h
  have hk (k : ℕ) : cos ((k : ℂ) * π) = (-1) ^ k := by
    rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_cos, Real.cos_nat_mul_pi]; push_cast; rfl
  refine h.congr_fun fun k => ?_
  rw [show (2 * k + 2) * (π / 2 - θ) = ((k + 1 : ℕ) : ℂ) * π - (2 * k + 2) * θ by
    push_cast; ring, cos_sub, sin_nat_mul_pi, hk]
  ring

/-- The Jacobi–Anger sine series in `cos θ` (DLMF 10.12.5):
`sin(z cos θ) = 2 ∑_{k ≥ 0} (−1)ᵏ J_{2k+1}(z) cos (2k + 1)θ`. -/
theorem hasSum_neg_one_pow_besselJ_odd_mul_cos (z θ : ℂ) :
    HasSum (fun k : ℕ => 2 * ((-1) ^ k * cos ((2 * k + 1) * θ) * besselJ (2 * k + 1) z))
      (sin (z * cos θ)) := by
  have h := hasSum_besselJ_odd_mul_sin z (π / 2 - θ)
  rw [sin_pi_div_two_sub] at h
  refine h.congr_fun fun k => ?_
  have hk : cos ((k : ℂ) * π) = (-1) ^ k := by
    rw [← ofReal_natCast, ← ofReal_mul, ← ofReal_cos, Real.cos_nat_mul_pi]; push_cast; rfl
  rw [show (2 * k + 1) * (π / 2 - θ) = (k : ℂ) * π + (π / 2 - (2 * k + 1) * θ) by ring,
    sin_add, sin_nat_mul_pi, sin_pi_div_two_sub, hk]
  ring

/-- The even Bessel functions sum to one (DLMF 10.12.6): `1 = J₀(z) + 2 ∑_{k ≥ 1} J_{2k}(z)`. -/
theorem hasSum_besselJ_even (z : ℂ) :
    HasSum (fun k : ℕ => 2 * besselJ (2 * k + 2) z) (1 - besselJ 0 z) := by
  have h := hasSum_besselJ_generating z one_ne_zero
  rw [inv_one, sub_self, mul_zero, exp_zero] at h
  simpa using hasSum_besselJ_even_of_int (fun m => by simp) h

end Complex
