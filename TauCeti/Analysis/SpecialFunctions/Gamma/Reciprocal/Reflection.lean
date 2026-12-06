/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The reflection formula for the reciprocal Gamma function

Euler's reflection formula `Γ(x) Γ(1 - x) = π / sin(πx)` (Mathlib's
`Complex.Gamma_mul_Gamma_one_sub`) becomes, for the entire function `1/Γ`, an identity without
exceptions: `Γ(x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π` for every complex `x`, both sides vanishing at the
integers. With `x Γ(1 + x)⁻¹ = Γ(x)⁻¹` it gives `x Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π`; dividing
by `x` gives `Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/(πx)` for `x ≠ 0`, the form in which the reflection
formula enters series with reciprocal Gamma factors.

Taking norms also gives `‖Γ(s)‖ ‖sin (πs)‖ = π ‖1 / Γ(1 - s)‖` off the poles.
The Euler integral bounds `‖Γ(s)‖` by `Γ(Re s)` for `Re s > 0`; together with the reflection
formula and the exponential sine bound, this gives
`‖1 / Γ(z)‖ ≤ Γ(1 - Re z) e^{π |Im z|} / π` on `Re z < 1`.
The latter estimate is adapted from the lean-DLMF project
(<https://github.com/bjbraams/lean-DLMF>), file `DLMF/Hypergeometric/Identities/CarlsonTools.lean`
(`CarlsonTheorem.norm_recip_Gamma_le_of_lt_half`).

## Main results

* `Complex.inv_Gamma_mul_inv_Gamma_one_sub`: `Γ(x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π` (DLMF 5.5.3).
* `Int.inv_Gamma_one_half_sub`: `Γ(1/2 - k)⁻¹ = (-1)ᵏ Γ(1/2 + k) / π` for `k ∈ ℤ`.
* `Complex.mul_inv_Gamma_one_add_mul_inv_Gamma_one_sub`:
  `x Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π`.
* `Complex.Gamma_mul_sin_pi_mul`: Euler's reflection formula in reciprocal form,
  `Γ(s) * sin (π * s) = π / Γ(1 - s)` for `s ∉ -ℕ`.
* `Complex.norm_Gamma_mul_norm_sin_pi_mul`: `‖Γ(s)‖ ‖sin (π s)‖ = π ‖1 / Γ(1 - s)‖` for `s ∉ -ℕ`.
* `Complex.norm_Gamma_le_Gamma_re`: `‖Γ(s)‖ ≤ Γ(Re s)` for `Re s > 0`.
* `Complex.norm_inv_Gamma_le_of_re_lt_one`: `‖1 / Γ(z)‖ ≤ Γ(1 - Re z) e^{π |Im z|} / π` for
  `Re z < 1`.

## References

* NIST *Digital Library of Mathematical Functions*, 5.5.3, <https://dlmf.nist.gov/5.5.E3>.
-/

public section

open scoped Real

namespace Complex

/-- The reflection formula for the reciprocal Gamma function (DLMF 5.5.3):
`Γ(x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π` for every complex `x`, including the integers, where both sides
vanish. -/
theorem inv_Gamma_mul_inv_Gamma_one_sub (x : ℂ) :
    (Gamma x)⁻¹ * (Gamma (1 - x))⁻¹ = sin (π * x) / π := by
  rw [← mul_inv, Gamma_mul_Gamma_one_sub, inv_div]

/-- The reflection formula with a shifted argument: `x Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π` for every
complex `x`. Dividing by `x` gives `Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/(πx)` for `x ≠ 0`. -/
theorem mul_inv_Gamma_one_add_mul_inv_Gamma_one_sub (x : ℂ) :
    x * ((Gamma (1 + x))⁻¹ * (Gamma (1 - x))⁻¹) = sin (π * x) / π := by
  rw [← mul_assoc, add_comm, ← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,
    inv_Gamma_mul_inv_Gamma_one_sub]

open scoped Real in
/-- Euler's reflection formula in reciprocal form: for `s ∉ -ℕ`,
`Γ(s) * sin (π * s) = π / Γ(1 - s)`. This identity also holds at positive integers `s = n + 1`,
where both sides vanish (`sin (π * (n + 1)) = 0` and `Γ(-n) = 0`). -/
theorem Gamma_mul_sin_pi_mul {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    Gamma s * sin (π * s) = π / Gamma (1 - s) := by
  have h := inv_Gamma_mul_inv_Gamma_one_sub s
  rw [eq_div_iff (ofReal_ne_zero.2 Real.pi_ne_zero)] at h
  rw [← h]
  field_simp [Gamma_ne_zero hs]

/-- Euler's reflection formula in norm form, valid away from the poles of `Γ`. -/
theorem norm_Gamma_mul_norm_sin_pi_mul {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    ‖Gamma s‖ * ‖sin (π * s)‖ = π * ‖(Gamma (1 - s))⁻¹‖ := by
  rw [← norm_mul, Gamma_mul_sin_pi_mul hs, norm_div, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_inv, div_eq_mul_inv]

open MeasureTheory Set in
/-- On the right half-plane the complex Gamma function is bounded by the real Gamma function of
the real part: `‖Γ(s)‖ ≤ Γ(Re s)`. -/
theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral hs, Real.Gamma_eq_integral hs, GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi
    fun x (hx : 0 < x) ↦ ?_)
  rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]

/-- The reciprocal Gamma function on the half-plane `Re z < 1`, by the reflection formula:
`‖1 / Γ(z)‖ ≤ Γ(1 - Re z) e^{π |Im z|} / π`. -/
theorem norm_inv_Gamma_le_of_re_lt_one {z : ℂ} (hz : z.re < 1) :
    ‖(Gamma z)⁻¹‖ ≤ Real.Gamma (1 - z.re) * Real.exp (π * |z.im|) / π := by
  have hre : 0 < (1 - z).re := by rw [sub_re, one_re]; linarith
  have hrefl := Gamma_mul_sin_pi_mul (s := 1 - z) (fun n hn => by
    have := congrArg re hn
    simp only [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [mul_sub, mul_one, sin_pi_sub] at hrefl
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hinv : (Gamma z)⁻¹ = Gamma (1 - z) * sin (π * z) / π := by
    rw [hrefl, div_div_cancel_left₀ hπ, sub_sub_cancel]
  rw [hinv, norm_div, norm_mul, norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  gcongr
  · simpa using norm_Gamma_le_Gamma_re hre
  · refine (norm_sin_le_exp_abs_im _).trans_eq ?_
    simp [abs_mul, abs_of_pos Real.pi_pos]

end Complex

open Complex in
/-- The reflection formula at all half-integers:
`Γ(1/2 - k)⁻¹ = (-1)ᵏ Γ(1/2 + k) / π` for every integer `k`.
The product form is B. Braams's `Gamma_half_add_mul_Gamma_half_sub` in
`DLMF/Struve/AngerWeber/LommelSpecialValues.lean` of lean-DLMF (Apache-2.0). -/
theorem Int.inv_Gamma_one_half_sub (k : ℤ) :
    (Gamma (1 / 2 - k))⁻¹ = (-1 : ℂ) ^ k * Gamma (1 / 2 + k) / π := by
  have h := inv_Gamma_mul_inv_Gamma_one_sub (1 / 2 + k)
  -- These forms are the arguments of reflection and sine antiperiodicity, respectively.
  have hsub : (1 : ℂ) - (1 / 2 + k) = 1 / 2 - k := by ring
  have harg : (π : ℂ) * (1 / 2 + k) = π / 2 + k * π := by ring
  rw [hsub, harg, sin_antiperiodic.add_int_mul_eq, sin_pi_div_two,
    Int.cast_negOnePow, mul_one] at h
  have hΓ : Gamma (1 / 2 + k) ≠ 0 := by
    have hn : (-1 : ℂ) ^ k / π ≠ 0 := div_ne_zero (zpow_ne_zero _ (by norm_num))
      (by exact_mod_cast Real.pi_ne_zero)
    have hi : (Gamma (1 / 2 + k))⁻¹ ≠ 0 := left_ne_zero_of_mul (h ▸ hn)
    simpa only [ne_eq, inv_eq_zero] using hi
  calc
    (Gamma (1 / 2 - k))⁻¹ = Gamma (1 / 2 + k) *
        ((Gamma (1 / 2 + k))⁻¹ * (Gamma (1 / 2 - k))⁻¹) :=
      (mul_inv_cancel_left₀ hΓ _).symm
    _ = (-1 : ℂ) ^ k * Gamma (1 / 2 + k) / π := by rw [h]; ring
