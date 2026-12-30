/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Transformation
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Weber's parabolic cylinder function as a confluent hypergeometric function

Weber's function `U(a, z)` (`TauCeti.parabolicCylinderU`) is Tricomi's function `U(a, b, ·)`
(`Complex.kummerU`) at the lower parameters `b = ½` and `b = 3/2` and the argument `z²/2`:

* `U(a/2 + ¼, ½, z²/2) = 2^{a/2+¼} e^{z²/4} U(a, z)` (DLMF 13.6.12);
* `U(a/2 + ¾, 3/2, z²/2) = 2^{a/2+¾} e^{z²/4} U(a, z) / z` (DLMF 13.6.13).

The right sides are single-valued in `z`, up to the factor `1/z`, while the left sides are
multivalued in `z²/2`. On the logarithmic plane, where `z = e^w` and `z²/2 = e^{2w − log 2}`, both
identities hold for all complex `a` and `w`. On the principal branch they hold where
`log (z²/2) = 2 log z − log 2`, that is for `z ≠ 0` with `−π/2 < arg z ≤ π/2`, in particular for
`Re z > 0`. They fail at `z = −1`, for instance.

Conversely, the even and odd parts of `U(a, ·)` are Kummer's functions at `z²/2`. With Kummer's
function written as `M(a, b, z) = Γ(b) 𝐌(a, b, z)`, where `𝐌` is `Complex.regularizedHGFun`,

* `M(a/2 + ¼, ½, z²/2) = 2^{a/2−¾} Γ(a/2 + ¾) e^{z²/4} (U(a, z) + U(a, −z)) / √π` (DLMF 13.6.14);
* `M(a/2 + ¾, 3/2, z²/2) = 2^{a/2−5/4} Γ(a/2 + ¼) e^{z²/4} (U(a, −z) − U(a, z)) / (z √π)`
  (DLMF 13.6.15), for `z ≠ 0`.

These need the Gamma factor on the right to be finite. The forms divided by that factor hold for
every `a`.

## Main results

* `Complex.exp_two_mul_sub_log_two`: `e^{2w − log 2} = (e^w)²/2`, the argument `z²/2` on the
  logarithmic plane.
* `Complex.log_sq_div_two`: `log (z²/2) = 2 log z − log 2` for `z ≠ 0` with `−π/2 < arg z ≤ π/2`.
* `Complex.kummerULog_one_half_eq_parabolicCylinderU`,
  `Complex.kummerULog_three_halves_eq_parabolicCylinderU`: DLMF 13.6.12–13.6.13 on the
  logarithmic plane, for all `a` and `w`.
* `Complex.kummerU_one_half_eq_parabolicCylinderU`,
  `Complex.kummerU_three_halves_eq_parabolicCylinderU`: DLMF 13.6.12–13.6.13 on the principal
  branch, for `z ≠ 0` with `−π/2 < arg z ≤ π/2`.
* `Complex.kummerU_parabolicCylinderU`: both identities for `Re z > 0`.
* `Complex.parabolicCylinderU_eq_kummerU_one_half`,
  `Complex.parabolicCylinderU_eq_kummerU_three_halves`: the first two forms of DLMF 12.7.14, for
  `z ≠ 0` with `−π/2 < arg z ≤ π/2`.
* `Complex.regularizedHGFun_one_half_div_Gamma`,
  `Complex.mul_regularizedHGFun_three_halves_div_Gamma`:
  DLMF 13.6.14–13.6.15 divided by the Gamma factor, for all `a` and `z`.
* `Complex.Gamma_one_half_mul_regularizedHGFun`, `Complex.Gamma_three_halves_mul_regularizedHGFun`:
  DLMF 13.6.14–13.6.15.

## References

* NIST Digital Library of Mathematical Functions, §13.6(iv), <https://dlmf.nist.gov/13.6.iv>, and
  §12.7(iv), <https://dlmf.nist.gov/12.7.iv>.
* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 7, Ex. 10.4,
  p. 259.
* N. M. Temme, *Special Functions: An Introduction to the Classical Functions of Mathematical
  Physics*, Wiley, 1996, equation (7.21), p. 179.
-/

public section

open TauCeti
open scoped Real

namespace Complex

/-! ### Tricomi's function on the logarithmic plane -/

/-- The argument `z²/2` at `z = e^w`: `e^{2w − log 2} = (e^w)²/2`. -/
theorem exp_two_mul_sub_log_two (w : ℂ) : exp (2 * w - log 2) = exp w ^ 2 / 2 := by
  rw [exp_sub, exp_log two_ne_zero, ← exp_natCast_mul, Nat.cast_ofNat]

/-- **Weber's function as Tricomi's function at `b = ½`** (DLMF 13.6.12), on the logarithmic plane:
with `z = e^w`, so that `z²/2 = e^{2w − log 2}`,
`U(a/2 + ¼, ½, z²/2) = 2^{a/2+¼} e^{z²/4} U(a, z)` for all complex `a` and `w`. -/
theorem kummerULog_one_half_eq_parabolicCylinderU (a w : ℂ) :
    kummerULog (a / 2 + 1 / 4) (1 / 2) (2 * w - log 2) =
      2 ^ (a / 2 + 1 / 4) * exp (exp w ^ 2 / 4) * parabolicCylinderU a (exp w) := by
  have hb (n : ℤ) : (1 / 2 : ℂ) ≠ n := fun h => by
    have h' : (1 : ℤ) = n * 2 := by exact_mod_cast (div_eq_iff two_ne_zero).1 h
    omega
  -- the parameters of the two terms of Tricomi's bracket at `b = ½`
  have h₁ : a / 2 + 1 / 4 - 1 / 2 + 1 = a / 2 + 3 / 4 := by ring
  have h₂ : (2 : ℂ) - 1 / 2 = 3 / 2 := by norm_num
  have hs : sin (π * (1 / 2)) = 1 := by rw [mul_one_div, sin_pi_div_two]
  -- the power `(z²/2)^{½} = z 2^{−½}` in the second term
  have hp : exp ((1 - 1 / 2) * (2 * w - log 2)) = exp w * 2 ^ (-(1 / 2) : ℂ) := by
    rw [cpow_def_of_ne_zero two_ne_zero, ← exp_add]
    ring_nf
  -- the powers of `2` on the right side
  have e₁ : (2 : ℂ) ^ (a / 2 + 1 / 4) * 2 ^ (-(a / 2 + 1 / 4)) = 1 := by
    rw [← cpow_add _ _ two_ne_zero, add_neg_cancel, cpow_zero]
  have e₂ : (2 : ℂ) ^ (a / 2 + 1 / 4) * 2 ^ (-(a / 2 - 1 / 4)) = 2 * 2 ^ (-(1 / 2) : ℂ) := by
    rw [← cpow_add _ _ two_ne_zero, mul_comm (2 : ℂ),
      ← cpow_add_one_of_ne_zero two_ne_zero]
    ring_nf
  rw [kummerULog_eq_div_sin _ hb, hs, kummerUBracket_def, exp_two_mul_sub_log_two, hp, h₁, h₂,
    parabolicCylinderU_def, parabolicCylinderEven_def, parabolicCylinderOdd_def,
    Gamma_one_half_eq_sqrt, Gamma_three_halves, add_comm (3 / 4) (a / 2), add_comm (1 / 4) (a / 2)]
  set M := regularizedHGFun {a / 2 + 1 / 4} {1 / 2} (exp w ^ 2 / 2) / Gamma (a / 2 + 3 / 4)
  set N := exp w * regularizedHGFun {a / 2 + 3 / 4} {3 / 2} (exp w ^ 2 / 2) / Gamma (a / 2 + 1 / 4)
  calc _ = π * M - π * 2 ^ (-(1 / 2) : ℂ) * N := by simp only [M, N]; ring
    _ = (exp (exp w ^ 2 / 4) * exp (-exp w ^ 2 / 4)) * (√π * √π) *
        ((2 ^ (a / 2 + 1 / 4) * 2 ^ (-(a / 2 + 1 / 4))) * M -
          (2 ^ (a / 2 + 1 / 4) * 2 ^ (-(a / 2 - 1 / 4))) / 2 * N) := by
      rw [exp_sq_div_four_mul_exp_neg_sq_div_four, mul_self_ofReal_sqrt Real.pi_pos.le, e₁, e₂]
      ring
    _ = _ := by simp only [M, N]; ring

/-- **Weber's function as Tricomi's function at `b = 3/2`** (DLMF 13.6.13), on the logarithmic
plane: with `z = e^w`, so that `z²/2 = e^{2w − log 2}`,
`U(a/2 + ¾, 3/2, z²/2) = 2^{a/2+¾} e^{z²/4} U(a, z) / z` for all complex `a` and `w`. -/
theorem kummerULog_three_halves_eq_parabolicCylinderU (a w : ℂ) :
    kummerULog (a / 2 + 3 / 4) (3 / 2) (2 * w - log 2) =
      2 ^ (a / 2 + 3 / 4) * exp (exp w ^ 2 / 4) * parabolicCylinderU a (exp w) / exp w := by
  -- Kummer's second transformation maps `(a/2 + ¾, 3/2)` to `(a/2 + ¼, ½)`.
  have h₁ : a / 2 + 3 / 4 - 3 / 2 + 1 = a / 2 + 1 / 4 := by ring
  have h₂ : (2 : ℂ) - 3 / 2 = 1 / 2 := by norm_num
  have hp : exp ((1 - 3 / 2) * (2 * w - log 2)) = 2 ^ (1 / 2 : ℂ) / exp w := by
    rw [cpow_def_of_ne_zero two_ne_zero, ← exp_sub]
    ring_nf
  have h2 : (2 : ℂ) ^ (a / 2 + 3 / 4) = 2 ^ (1 / 2 : ℂ) * 2 ^ (a / 2 + 1 / 4) := by
    rw [← cpow_add _ _ two_ne_zero]
    ring_nf
  rw [kummerULog_eq_exp_mul_kummerULog_sub_add_one_two_sub, h₁, h₂, hp, h2,
    kummerULog_one_half_eq_parabolicCylinderU]
  ring

/-! ### Tricomi's function on the principal branch -/

/-- For `z ≠ 0` with `−π/2 < arg z ≤ π/2`, the principal logarithm of `z²/2` is
`2 log z − log 2`. -/
theorem log_sq_div_two {z : ℂ} (hz : z ≠ 0) (h₁ : -(π / 2) < arg z) (h₂ : arg z ≤ π / 2) :
    log (z ^ 2 / 2) = 2 * log z - log 2 := by
  have h := log_div_ofReal two_pos (pow_ne_zero 2 hz)
  rwa [ofReal_log zero_le_two, ofReal_ofNat, log_sq h₁ h₂] at h

/-- **Weber's function as Tricomi's function at `b = ½`** (DLMF 13.6.12):
`U(a/2 + ¼, ½, z²/2) = 2^{a/2+¼} e^{z²/4} U(a, z)` for every `a` and for `z ≠ 0` with
`−π/2 < arg z ≤ π/2`. -/
theorem kummerU_one_half_eq_parabolicCylinderU (a : ℂ) {z : ℂ} (hz : z ≠ 0)
    (h₁ : -(π / 2) < arg z) (h₂ : arg z ≤ π / 2) :
    kummerU (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2) =
      2 ^ (a / 2 + 1 / 4) * exp (z ^ 2 / 4) * parabolicCylinderU a z := by
  rw [kummerU_def, log_sq_div_two hz h₁ h₂, kummerULog_one_half_eq_parabolicCylinderU, exp_log hz]

/-- **Weber's function as Tricomi's function at `b = 3/2`** (DLMF 13.6.13):
`U(a/2 + ¾, 3/2, z²/2) = 2^{a/2+¾} e^{z²/4} U(a, z) / z` for every `a` and for `z ≠ 0` with
`−π/2 < arg z ≤ π/2`. -/
theorem kummerU_three_halves_eq_parabolicCylinderU (a : ℂ) {z : ℂ} (hz : z ≠ 0)
    (h₁ : -(π / 2) < arg z) (h₂ : arg z ≤ π / 2) :
    kummerU (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2) =
      2 ^ (a / 2 + 3 / 4) * exp (z ^ 2 / 4) * parabolicCylinderU a z / z := by
  rw [kummerU_def, log_sq_div_two hz h₁ h₂, kummerULog_three_halves_eq_parabolicCylinderU,
    exp_log hz]

/-- **Weber's function in the right half-plane** (DLMF 13.6.12–13.6.13): for `Re z > 0`,
`U(a/2 + ¼, ½, z²/2) = 2^{a/2+¼} e^{z²/4} U(a, z)` and
`U(a/2 + ¾, 3/2, z²/2) = 2^{a/2+¾} e^{z²/4} U(a, z) / z`. -/
theorem kummerU_parabolicCylinderU (a : ℂ) {z : ℂ} (hz : 0 < z.re) :
    kummerU (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2) =
        2 ^ (a / 2 + 1 / 4) * exp (z ^ 2 / 4) * parabolicCylinderU a z ∧
      kummerU (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2) =
        2 ^ (a / 2 + 3 / 4) * exp (z ^ 2 / 4) * parabolicCylinderU a z / z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  obtain ⟨h₁, h₂⟩ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hz))
  exact ⟨kummerU_one_half_eq_parabolicCylinderU a hz0 h₁ h₂.le,
    kummerU_three_halves_eq_parabolicCylinderU a hz0 h₁ h₂.le⟩

/-- **Weber's function through Tricomi's** (DLMF 12.7.14, first form):
`U(a, z) = 2^{−(a/2+¼)} e^{−z²/4} U(a/2 + ¼, ½, z²/2)` for every `a` and for `z ≠ 0` with
`−π/2 < arg z ≤ π/2`. -/
theorem parabolicCylinderU_eq_kummerU_one_half (a : ℂ) {z : ℂ} (hz : z ≠ 0)
    (h₁ : -(π / 2) < arg z) (h₂ : arg z ≤ π / 2) :
    parabolicCylinderU a z =
      2 ^ (-(a / 2 + 1 / 4)) * exp (-z ^ 2 / 4) * kummerU (a / 2 + 1 / 4) (1 / 2) (z ^ 2 / 2) := by
  rw [kummerU_one_half_eq_parabolicCylinderU a hz h₁ h₂, cpow_neg, neg_div, exp_neg]
  field_simp [exp_ne_zero]

/-- **Weber's function through Tricomi's** (DLMF 12.7.14, second form):
`U(a, z) = 2^{−(a/2+¾)} z e^{−z²/4} U(a/2 + ¾, 3/2, z²/2)` for every `a` and for `z ≠ 0` with
`−π/2 < arg z ≤ π/2`. -/
theorem parabolicCylinderU_eq_kummerU_three_halves (a : ℂ) {z : ℂ} (hz : z ≠ 0)
    (h₁ : -(π / 2) < arg z) (h₂ : arg z ≤ π / 2) :
    parabolicCylinderU a z =
      2 ^ (-(a / 2 + 3 / 4)) * (z * exp (-z ^ 2 / 4)) *
        kummerU (a / 2 + 3 / 4) (3 / 2) (z ^ 2 / 2) := by
  rw [kummerU_three_halves_eq_parabolicCylinderU a hz h₁ h₂, cpow_neg, neg_div, exp_neg]
  field_simp [exp_ne_zero]

/-! ### Kummer's function through the even and odd parts of Weber's function -/

/-- **The even part of Weber's function** (DLMF 13.6.14, divided by `Γ(a/2 + ¾)`): for all complex
`a` and `z`,
`𝐌(a/2 + ¼, ½, z²/2) / Γ(a/2 + ¾) = 2^{a/2−¾} e^{z²/4} (U(a, z) + U(a, −z)) / π`.
At the poles of `Γ(a/2 + ¾)` both sides are `0`. -/
theorem regularizedHGFun_one_half_div_Gamma (a z : ℂ) :
    regularizedHGFun {a / 2 + 1 / 4} {1 / 2} (z ^ 2 / 2) / Gamma (a / 2 + 3 / 4) =
      2 ^ (a / 2 - 3 / 4) * exp (z ^ 2 / 4) *
        (parabolicCylinderU a z + parabolicCylinderU a (-z)) / π := by
  have e : (2 : ℂ) ^ (a / 2 - 3 / 4) * 2 ^ (-(a / 2 + 1 / 4)) = 2⁻¹ := by
    rw [← cpow_add _ _ two_ne_zero, ← cpow_neg_one]
    ring_nf
  simp only [parabolicCylinderU_def, parabolicCylinderEven_neg_right,
    parabolicCylinderOdd_neg_right]
  rw [eq_div_iff (ofReal_ne_zero.2 Real.pi_ne_zero), parabolicCylinderEven_def,
    Gamma_one_half_eq_sqrt, add_comm (3 / 4) (a / 2)]
  set M := regularizedHGFun {a / 2 + 1 / 4} {1 / 2} (z ^ 2 / 2) / Gamma (a / 2 + 3 / 4)
  have hE := exp_sq_div_four_mul_exp_neg_sq_div_four z
  have hπ := mul_self_ofReal_sqrt Real.pi_pos.le
  -- The right side is `2 (2^{a/2−¾} 2^{−(a/2+¼)}) (e^{z²/4} e^{−z²/4}) (√π √π) M`: `e`, `hE` and
  -- `hπ` turn the three factors into `½`, `1` and `π`.
  linear_combination -(2 * M * (exp (z ^ 2 / 4) * exp (-z ^ 2 / 4)) * (√π * √π)) * e -
    M * (√π * √π) * hE - M * hπ

/-- **The odd part of Weber's function** (DLMF 13.6.15, divided by `Γ(a/2 + ¼)` and multiplied by
`z`): for all complex `a` and `z`,
`z 𝐌(a/2 + ¾, 3/2, z²/2) / Γ(a/2 + ¼) = 2^{a/2−¼} e^{z²/4} (U(a, −z) − U(a, z)) / π`.
At the poles of `Γ(a/2 + ¼)` both sides are `0`. -/
theorem mul_regularizedHGFun_three_halves_div_Gamma (a z : ℂ) :
    z * regularizedHGFun {a / 2 + 3 / 4} {3 / 2} (z ^ 2 / 2) / Gamma (a / 2 + 1 / 4) =
      2 ^ (a / 2 - 1 / 4) * exp (z ^ 2 / 4) *
        (parabolicCylinderU a (-z) - parabolicCylinderU a z) / π := by
  have e : (2 : ℂ) ^ (a / 2 - 1 / 4) * 2 ^ (-(a / 2 - 1 / 4)) = 1 := by
    rw [← cpow_add _ _ two_ne_zero, add_neg_cancel, cpow_zero]
  simp only [parabolicCylinderU_def, parabolicCylinderEven_neg_right,
    parabolicCylinderOdd_neg_right]
  rw [eq_div_iff (ofReal_ne_zero.2 Real.pi_ne_zero), parabolicCylinderOdd_def,
    Gamma_three_halves, add_comm (1 / 4) (a / 2)]
  set M := z * regularizedHGFun {a / 2 + 3 / 4} {3 / 2} (z ^ 2 / 2) / Gamma (a / 2 + 1 / 4)
  have hE := exp_sq_div_four_mul_exp_neg_sq_div_four z
  have hπ := mul_self_ofReal_sqrt Real.pi_pos.le
  -- The right side is `(2^{a/2−¼} 2^{−(a/2−¼)}) (e^{z²/4} e^{−z²/4}) (√π √π) M`: `e`, `hE` and `hπ`
  -- turn the three factors into `1`, `1` and `π`.
  linear_combination -(M * (exp (z ^ 2 / 4) * exp (-z ^ 2 / 4)) * (√π * √π)) * e -
    M * (√π * √π) * hE - M * hπ

/-- **Kummer's function at `b = ½` through Weber's** (DLMF 13.6.14): with
`M(a, b, z) = Γ(b) 𝐌(a, b, z)`,
`M(a/2 + ¼, ½, z²/2) = 2^{a/2−¾} Γ(a/2 + ¾) e^{z²/4} (U(a, z) + U(a, −z)) / √π` for every `z`,
when `a/2 + ¾` is not a pole of `Γ`. -/
theorem Gamma_one_half_mul_regularizedHGFun {a : ℂ} (ha : ∀ n : ℕ, a / 2 + 3 / 4 ≠ -n) (z : ℂ) :
    Gamma (1 / 2) * regularizedHGFun {a / 2 + 1 / 4} {1 / 2} (z ^ 2 / 2) =
      2 ^ (a / 2 - 3 / 4) * Gamma (a / 2 + 3 / 4) * exp (z ^ 2 / 4) *
        (parabolicCylinderU a z + parabolicCylinderU a (-z)) / √π := by
  have h := regularizedHGFun_one_half_div_Gamma a z
  rw [div_eq_iff (Gamma_ne_zero ha)] at h
  rw [h, Gamma_one_half_eq_sqrt, ← mul_self_ofReal_sqrt Real.pi_pos.le]
  field_simp [ofReal_sqrt_ne_zero Real.pi_pos]

/-- **Kummer's function at `b = 3/2` through Weber's** (DLMF 13.6.15): with
`M(a, b, z) = Γ(b) 𝐌(a, b, z)`,
`M(a/2 + ¾, 3/2, z²/2) = 2^{a/2−5/4} Γ(a/2 + ¼) e^{z²/4} (U(a, −z) − U(a, z)) / (z √π)` for
`z ≠ 0`, when `a/2 + ¼` is not a pole of `Γ`. -/
theorem Gamma_three_halves_mul_regularizedHGFun {a : ℂ} (ha : ∀ n : ℕ, a / 2 + 1 / 4 ≠ -n) {z : ℂ}
    (hz : z ≠ 0) :
    Gamma (3 / 2) * regularizedHGFun {a / 2 + 3 / 4} {3 / 2} (z ^ 2 / 2) =
      2 ^ (a / 2 - 5 / 4) * Gamma (a / 2 + 1 / 4) * exp (z ^ 2 / 4) *
        (parabolicCylinderU a (-z) - parabolicCylinderU a z) / (z * √π) := by
  have h := mul_regularizedHGFun_three_halves_div_Gamma a z
  have e : (2 : ℂ) ^ (a / 2 - 1 / 4) = 2 * 2 ^ (a / 2 - 5 / 4) := by
    rw [mul_comm (2 : ℂ), ← cpow_add_one_of_ne_zero two_ne_zero]
    ring_nf
  rw [div_eq_iff (Gamma_ne_zero ha), e, ← mul_self_ofReal_sqrt Real.pi_pos.le] at h
  rw [Gamma_three_halves, eq_div_iff (mul_ne_zero hz (ofReal_sqrt_ne_zero Real.pi_pos))]
  calc _ = √π * √π / 2 * (z * regularizedHGFun {a / 2 + 3 / 4} {3 / 2} (z ^ 2 / 2)) := by ring
    _ = _ := by
      rw [h]
      field_simp [ofReal_sqrt_ne_zero Real.pi_pos]

end Complex
