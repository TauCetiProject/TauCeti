/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Airy.Generalized.Basic
public import TauCeti.Analysis.SpecialFunctions.Bessel.ComplexI
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Generalized Airy functions: Bessel forms, reflections and rotations

Let `p = 1/(n + 2)` and `ζ = 2p z^{(n+2)/2}` (principal power). For `−2pπ < ph z ≤ 2pπ` the
half-argument powers are `(ζ/2)^{±p} = p^{±p} z^{±1/2}`, and `(ζ/2)² = p² z^{n+2}` always, so that
the series of `I_{±p}(ζ)` and `J_{±p}(ζ)` are the two regularized `₀F₁` series that define the
generalized Airy functions `A_n` and `B_n`, at `z` and (for odd `n`) at `−z`. The argument
`p² z^{n+2}` of those series is invariant under `z ↦ εz` whenever `ε^{n+2} = 1`, which gives the
reflection formulas for even `n` (`ε = −1`) and the rotation formulas (`ε = ω^{±1}`,
`ω = e^{2πip}`).

## Main results

* `TauCeti.generalizedAiryA_eq_besselI`, `TauCeti.generalizedAiryB_eq_besselI`:
  `A_n(z) = p z^{1/2} (I_{−p}(ζ) − I_p(ζ))` and `B_n(z) = (pz)^{1/2} (I_{−p}(ζ) + I_p(ζ))` for
  `z ≠ 0` with `−2pπ < ph z ≤ 2pπ` (DLMF 9.13.4), and their cases
  `TauCeti.generalizedAiryA_ofReal_eq_besselI`, `TauCeti.generalizedAiryB_ofReal_eq_besselI` on
  the positive real axis, with the real modified Bessel function.
* `TauCeti.generalizedAiryA_neg_eq_besselJ`, `TauCeti.generalizedAiryB_neg_eq_besselJ`: for odd
  `n`, `A_n(−z) = p z^{1/2} (J_{−p}(ζ) + J_p(ζ))` and `B_n(−z) = (pz)^{1/2} (J_{−p}(ζ) − J_p(ζ))`
  in the same sector (DLMF 9.13.6–9.13.7).
* `TauCeti.generalizedAiryA_mul_of_pow_eq_one`, `TauCeti.generalizedAiryB_mul_of_pow_eq_one`:
  `A_n(εz)` and `B_n(εz)` through `A_n(z)` and `B_n(z)` when `ε^{n+2} = 1`.
* `TauCeti.generalizedAiryA_neg_of_even`, `TauCeti.generalizedAiryB_neg_of_even`: for even `n`,
  `A_n(−z) = p^{1/2} B_n(z)` and `B_n(−z) = p^{−1/2} A_n(z)` (DLMF 9.13.6–9.13.7).
* `TauCeti.generalizedAiryA_mul_left_ode`, `TauCeti.generalizedAiryB_mul_left_ode`:
  `z ↦ A_n(εz)` and `z ↦ B_n(εz)` solve `w′′ = zⁿ w` when `ε^{n+2} = 1`.
* `TauCeti.generalizedAiryA_eq_add_of_pow_eq_one`: `A_n(z) = c₁ A_n(ε₁z) + c₂ A_n(ε₂z)` when
  `ε₁^{n+2} = ε₂^{n+2} = 1`, `c₁ + c₂ = 1` and `c₁ ε₁ + c₂ ε₂ = 1`.
* `TauCeti.generalizedAiryA_rotation_add`, `TauCeti.generalizedAiryA_rotation_sub`,
  `TauCeti.generalizedAiryA_eq_rotation`, `TauCeti.generalizedAiryB_eq_rotation`:
  `A_n(z) = (e^{−πip} A_n(ωz) + e^{πip} A_n(ω⁻¹z))/(2 cos pπ)` for `n ≠ 0` and
  `B_n(z) = i (e^{−πip} A_n(ωz) − e^{πip} A_n(ω⁻¹z))/(2 p^{1/2} sin pπ)`.

At `z = 0` the Bessel expressions vanish (Lean uses `0 ^ w = 0` for `w ≠ 0`), whereas `A_n(0)`
and `B_n(0)` do not; hence the Bessel forms require `z ≠ 0`. The sector is sharp on the left: at
`ph z = −2pπ` the power `z^{(n+2)/2}` has phase `π` instead of `−π`.

## References

* C. A. Swanson and V. B. Headley, *An extension of Airy's equation*, SIAM J. Appl. Math. 15
  (1967), 1400–1412.
* NIST Digital Library of Mathematical Functions, §9.13(i), <https://dlmf.nist.gov/9.13>.
* B. Braams, `lean-DLMF`, file `DLMF/Airy/Generalized/Properties.lean`,
  <https://github.com/bjbraams/lean-DLMF>: `generalizedAiryA_bessel`, `generalizedAiryB_bessel`,
  `generalizedAiryA_negative`, `generalizedAiryB_negative`, `generalizedAiryA_neg_of_even` and
  `generalizedAiryB_neg_of_even` there are the Bessel forms on the positive real axis and the
  reflections; the statements in a sector and the rotation formulas are written here.
-/

public section

noncomputable section

open Complex
open scoped Real

namespace TauCeti

/-- The powers of the order: `p^{1/2} p^{1/2} = p`, `p^{1−p} = p p^{−p}` and
`p^{1+p} = p p^{p}`, for every real `p`. -/
private theorem ofReal_cpow_order (p : ℝ) :
    (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (1 / 2 : ℂ) = p ∧
      (p : ℂ) ^ (1 - (p : ℂ)) = p * (p : ℂ) ^ (-(p : ℂ)) ∧
      (p : ℂ) ^ (1 + (p : ℂ)) = p * (p : ℂ) ^ (p : ℂ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have hp0 : (p : ℂ) ≠ 0 := ofReal_ne_zero.2 hp
  refine ⟨?_, ?_, ?_⟩
  · rw [← cpow_add _ _ hp0]
    norm_num
  · rw [sub_eq_add_neg, cpow_add _ _ hp0, cpow_one]
  · rw [cpow_add _ _ hp0, cpow_one]

/-- The coefficients of the two series in the Bessel forms: with `H = p z^r`, `r p = 1/2` and
`ph z · r ∈ (−π, π]`, the powers `H^{±p}` are `p^{±p} z^{±1/2}`. -/
private theorem generalizedAiry_coefficients {p r : ℝ} (hp : 0 ≤ p) (hr : r * p = 1 / 2) {z : ℂ}
    (hz : z ≠ 0) (harg : arg z * r ∈ Set.Ioc (-π) π) (F G ε : ℂ) :
    ((p : ℂ) ^ (1 - (p : ℂ)) * F + ε * ((p : ℂ) ^ (1 + (p : ℂ)) * z * G) =
      p * z ^ (1 / 2 : ℂ) * (((p : ℂ) * z ^ (r : ℂ)) ^ (-(p : ℂ)) * F +
        ε * (((p : ℂ) * z ^ (r : ℂ)) ^ (p : ℂ) * G))) ∧
    ((p : ℂ) ^ (1 / 2 : ℂ) * ((p : ℂ) ^ (-(p : ℂ)) * F + ε * ((p : ℂ) ^ (p : ℂ) * z * G)) =
      ((p : ℂ) * z) ^ (1 / 2 : ℂ) * (((p : ℂ) * z ^ (r : ℂ)) ^ (-(p : ℂ)) * F +
        ε * (((p : ℂ) * z ^ (r : ℂ)) ^ (p : ℂ) * G))) := by
  obtain ⟨-, h1, h2⟩ := ofReal_cpow_order p
  have hr' : (r : ℂ) * (p : ℂ) = 1 / 2 := by
    rw [← ofReal_mul, hr]
    norm_num
  have hs : z ^ (1 / 2 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hz
  have hzz : z ^ (1 / 2 : ℂ) * z ^ (1 / 2 : ℂ) = z := by
    rw [← cpow_add _ _ hz]
    norm_num
  rw [ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc hp harg (-(p : ℂ)),
    ofReal_mul_cpow_cpow_of_arg_mul_mem_Ioc hp harg (p : ℂ), ofReal_mul_cpow hp z, h1, h2,
    mul_neg, hr', cpow_neg z (1 / 2)]
  generalize z ^ (1 / 2 : ℂ) = s at hs hzz
  have hs' : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  constructor
  · linear_combination -((p : ℂ) * (p : ℂ) ^ (-(p : ℂ)) * F) * hs' -
      ε * (p : ℂ) * (p : ℂ) ^ (p : ℂ) * G * hzz
  · linear_combination -((p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (-(p : ℂ)) * F) * hs' -
      ε * (p : ℂ) ^ (1 / 2 : ℂ) * (p : ℂ) ^ (p : ℂ) * G * hzz

/-- Half of `ζ = 2p z^{(n+2)/2}` in the form used by `generalizedAiry_coefficients`. -/
private theorem generalizedAiryZeta_half (n : ℕ) (z : ℂ) :
    2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2) / 2 =
      (generalizedAiryOrder n : ℂ) * z ^ ((((n : ℝ) + 2) / 2 : ℝ) : ℂ) := by
  push_cast
  ring

/-- `(ζ/2)² = p² z^{n+2}` for `ζ = 2p z^{(n+2)/2}` and every `z`. -/
private theorem generalizedAiryZeta_half_sq (n : ℕ) (z : ℂ) :
    ((generalizedAiryOrder n : ℂ) * z ^ ((((n : ℝ) + 2) / 2 : ℝ) : ℂ)) ^ 2 =
      (generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2) := by
  rw [mul_pow, ← cpow_nat_mul]
  congr 1
  rw [← cpow_natCast]
  congr 1
  push_cast
  ring

/-- The sector `−2pπ < ph z ≤ 2pπ` in the form used by `generalizedAiry_coefficients`. -/
private theorem arg_mul_mem_Ioc_of_generalizedAirySector {n : ℕ} {z : ℂ}
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    arg z * (((n : ℝ) + 2) / 2) ∈ Set.Ioc (-π) π := by
  have hp : generalizedAiryOrder n * ((n : ℝ) + 2) = 1 := by
    rw [generalizedAiryOrder_def]
    field_simp
  constructor
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

/-- `p · (n + 2)/2 = 1/2`. -/
private theorem generalizedAiryOrder_half_mul (n : ℕ) :
    ((n : ℝ) + 2) / 2 * generalizedAiryOrder n = 1 / 2 := by
  rw [generalizedAiryOrder_def]
  field_simp

/-- `I_ν(ζ) = (ζ/2)^ν 𝐅(ν + 1; p² z^{n+2})` for `ζ = 2p z^{(n+2)/2}`. -/
private theorem besselI_generalizedAiryZeta (n : ℕ) (ν z : ℂ) :
    besselI ν (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) =
      ((generalizedAiryOrder n : ℂ) * z ^ ((((n : ℝ) + 2) / 2 : ℝ) : ℂ)) ^ ν *
        regularizedHGFun 0 {ν + 1} ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) := by
  rw [besselI_def, generalizedAiryZeta_half, generalizedAiryZeta_half_sq]

/-- `J_ν(ζ) = (ζ/2)^ν 𝐅(ν + 1; −p² z^{n+2})` for `ζ = 2p z^{(n+2)/2}`. -/
private theorem besselJ_generalizedAiryZeta (n : ℕ) (ν z : ℂ) :
    besselJ ν (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) =
      ((generalizedAiryOrder n : ℂ) * z ^ ((((n : ℝ) + 2) / 2 : ℝ) : ℂ)) ^ ν *
        regularizedHGFun 0 {ν + 1} (-((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2))) := by
  simp only [besselJ_def]
  rw [generalizedAiryZeta_half, generalizedAiryZeta_half_sq]

/-- **DLMF 9.13.4**: `A_n(z) = p z^{1/2} (I_{−p}(ζ) − I_p(ζ))` with `ζ = 2p z^{(n+2)/2}`, for
`z ≠ 0` with `−2pπ < ph z ≤ 2pπ`. -/
theorem generalizedAiryA_eq_besselI {n : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    generalizedAiryA n z = generalizedAiryOrder n * z ^ (1 / 2 : ℂ) *
      (besselI (-(generalizedAiryOrder n : ℂ))
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) -
        besselI (generalizedAiryOrder n)
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2))) := by
  rw [besselI_generalizedAiryZeta, besselI_generalizedAiryZeta, generalizedAiryA_def,
    neg_add_eq_sub, add_comm (generalizedAiryOrder n : ℂ) 1]
  linear_combination (generalizedAiry_coefficients (generalizedAiryOrder_pos n).le
    (generalizedAiryOrder_half_mul n) hz (arg_mul_mem_Ioc_of_generalizedAirySector hz₁ hz₂)
    (regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)} _)
    (regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)} _) (-1)).1

/-- **DLMF 9.13.4**: `B_n(z) = (pz)^{1/2} (I_{−p}(ζ) + I_p(ζ))` with `ζ = 2p z^{(n+2)/2}`, for
`z ≠ 0` with `−2pπ < ph z ≤ 2pπ`. -/
theorem generalizedAiryB_eq_besselI {n : ℕ} {z : ℂ} (hz : z ≠ 0)
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    generalizedAiryB n z = ((generalizedAiryOrder n : ℂ) * z) ^ (1 / 2 : ℂ) *
      (besselI (-(generalizedAiryOrder n : ℂ))
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) +
        besselI (generalizedAiryOrder n)
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2))) := by
  rw [besselI_generalizedAiryZeta, besselI_generalizedAiryZeta, generalizedAiryB_def,
    neg_add_eq_sub, add_comm (generalizedAiryOrder n : ℂ) 1]
  linear_combination (generalizedAiry_coefficients (generalizedAiryOrder_pos n).le
    (generalizedAiryOrder_half_mul n) hz (arg_mul_mem_Ioc_of_generalizedAirySector hz₁ hz₂)
    (regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)} _)
    (regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)} _) 1).2

/-- **DLMF 9.13.6**: for odd `n`, `A_n(−z) = p z^{1/2} (J_{−p}(ζ) + J_p(ζ))` with
`ζ = 2p z^{(n+2)/2}`, for `z ≠ 0` with `−2pπ < ph z ≤ 2pπ`. -/
theorem generalizedAiryA_neg_eq_besselJ {n : ℕ} (hn : Odd n) {z : ℂ} (hz : z ≠ 0)
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    generalizedAiryA n (-z) = generalizedAiryOrder n * z ^ (1 / 2 : ℂ) *
      (besselJ (-(generalizedAiryOrder n : ℂ))
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) +
        besselJ (generalizedAiryOrder n)
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2))) := by
  rw [besselJ_generalizedAiryZeta, besselJ_generalizedAiryZeta, generalizedAiryA_def,
    neg_add_eq_sub, add_comm (generalizedAiryOrder n : ℂ) 1, (hn.add_even even_two).neg_pow,
    mul_neg]
  linear_combination (generalizedAiry_coefficients (generalizedAiryOrder_pos n).le
    (generalizedAiryOrder_half_mul n) hz (arg_mul_mem_Ioc_of_generalizedAirySector hz₁ hz₂)
    (regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)} _)
    (regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)} _) 1).1

/-- **DLMF 9.13.7**: for odd `n`, `B_n(−z) = (pz)^{1/2} (J_{−p}(ζ) − J_p(ζ))` with
`ζ = 2p z^{(n+2)/2}`, for `z ≠ 0` with `−2pπ < ph z ≤ 2pπ`. -/
theorem generalizedAiryB_neg_eq_besselJ {n : ℕ} (hn : Odd n) {z : ℂ} (hz : z ≠ 0)
    (hz₁ : -(2 * generalizedAiryOrder n * π) < arg z)
    (hz₂ : arg z ≤ 2 * generalizedAiryOrder n * π) :
    generalizedAiryB n (-z) = ((generalizedAiryOrder n : ℂ) * z) ^ (1 / 2 : ℂ) *
      (besselJ (-(generalizedAiryOrder n : ℂ))
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2)) -
        besselJ (generalizedAiryOrder n)
          (2 * (generalizedAiryOrder n : ℂ) * z ^ (((n : ℂ) + 2) / 2))) := by
  rw [besselJ_generalizedAiryZeta, besselJ_generalizedAiryZeta, generalizedAiryB_def,
    neg_add_eq_sub, add_comm (generalizedAiryOrder n : ℂ) 1, (hn.add_even even_two).neg_pow,
    mul_neg]
  linear_combination (generalizedAiry_coefficients (generalizedAiryOrder_pos n).le
    (generalizedAiryOrder_half_mul n) hz (arg_mul_mem_Ioc_of_generalizedAirySector hz₁ hz₂)
    (regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)} _)
    (regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)} _) (-1)).2

/-- For `x ≥ 0`, `ζ = 2p x^{(n+2)/2}` is real and the complex `I_ν(ζ)` is the real
modified Bessel function. -/
private theorem ofReal_besselI_generalizedAiryZeta (n : ℕ) (ν : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (Real.besselI ν (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2)) : ℂ) =
      besselI ν (2 * (generalizedAiryOrder n : ℂ) * (x : ℂ) ^ (((n : ℂ) + 2) / 2)) := by
  rw [← besselI_ofReal _ (by have := generalizedAiryOrder_pos n; positivity)]
  push_cast [ofReal_cpow hx]
  rfl

/-- For `x ≥ 0`, the bounds `−2pπ < ph x ≤ 2pπ` hold. -/
private theorem arg_ofReal_mem_generalizedAirySector (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    -(2 * generalizedAiryOrder n * π) < arg (x : ℂ) ∧
      arg (x : ℂ) ≤ 2 * generalizedAiryOrder n * π := by
  have := mul_pos (generalizedAiryOrder_pos n) Real.pi_pos
  rw [arg_ofReal_of_nonneg hx]
  constructor <;> linarith

/-- **DLMF 9.13.4** on the positive real axis: `A_n(x) = p x^{1/2} (I_{−p}(ζ) − I_p(ζ))` with
`ζ = 2p x^{(n+2)/2}`, for `x > 0`. -/
theorem generalizedAiryA_ofReal_eq_besselI (n : ℕ) {x : ℝ} (hx : 0 < x) :
    generalizedAiryA n x = ((generalizedAiryOrder n * √x *
      (Real.besselI (-generalizedAiryOrder n) (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2))
        - Real.besselI (generalizedAiryOrder n)
          (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2))) : ℝ) : ℂ) := by
  push_cast [ofReal_besselI_generalizedAiryZeta _ _ hx.le, ofReal_sqrt_eq_cpow hx.le]
  exact generalizedAiryA_eq_besselI (ofReal_ne_zero.2 hx.ne')
    (arg_ofReal_mem_generalizedAirySector n hx.le).1
    (arg_ofReal_mem_generalizedAirySector n hx.le).2

/-- **DLMF 9.13.4** on the positive real axis: `B_n(x) = (px)^{1/2} (I_{−p}(ζ) + I_p(ζ))` with
`ζ = 2p x^{(n+2)/2}`, for `x > 0`. -/
theorem generalizedAiryB_ofReal_eq_besselI (n : ℕ) {x : ℝ} (hx : 0 < x) :
    generalizedAiryB n x = ((√(generalizedAiryOrder n * x) *
      (Real.besselI (-generalizedAiryOrder n) (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2))
        + Real.besselI (generalizedAiryOrder n)
          (2 * generalizedAiryOrder n * x ^ (((n : ℝ) + 2) / 2))) : ℝ) : ℂ) := by
  have hpx : 0 ≤ generalizedAiryOrder n * x := (mul_pos (generalizedAiryOrder_pos n) hx).le
  push_cast [ofReal_besselI_generalizedAiryZeta _ _ hx.le, ofReal_sqrt_eq_cpow hpx]
  exact generalizedAiryB_eq_besselI (ofReal_ne_zero.2 hx.ne')
    (arg_ofReal_mem_generalizedAirySector n hx.le).1
    (arg_ofReal_mem_generalizedAirySector n hx.le).2

/-- For `ε^{n+2} = 1`: `A_n(εz) = ((1 + ε) A_n(z) + (1 − ε) p^{1/2} B_n(z))/2`. -/
theorem generalizedAiryA_mul_of_pow_eq_one {n : ℕ} {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    generalizedAiryA n (ε * z) = ((1 + ε) * generalizedAiryA n z +
      (1 - ε) * ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := ofReal_cpow_order (generalizedAiryOrder n)
  simp only [generalizedAiryA_def, generalizedAiryB_def, mul_pow, hε, one_mul, h1, h2]
  linear_combination (ε - 1) / 2 *
    ((generalizedAiryOrder n : ℂ) ^ (-(generalizedAiryOrder n : ℂ)) *
        regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)}
          ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) +
      (generalizedAiryOrder n : ℂ) ^ (generalizedAiryOrder n : ℂ) * z *
        regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)}
          ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2))) * h0

/-- For `ε^{n+2} = 1`: `B_n(εz) = ((1 + ε) B_n(z) + (1 − ε) p^{−1/2} A_n(z))/2`. -/
theorem generalizedAiryB_mul_of_pow_eq_one {n : ℕ} {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    generalizedAiryB n (ε * z) = ((1 + ε) * generalizedAiryB n z +
      (1 - ε) * ((generalizedAiryOrder n : ℂ) ^ (-(1 / 2) : ℂ) * generalizedAiryA n z)) / 2 := by
  obtain ⟨h0, h1, h2⟩ := ofReal_cpow_order (generalizedAiryOrder n)
  have hq : (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2
      (ofReal_ne_zero.2 (generalizedAiryOrder_pos n).ne')
  have hinv : ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ))⁻¹ * generalizedAiryOrder n =
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) := by
    rw [inv_mul_eq_iff_eq_mul₀ hq]
    exact h0.symm
  simp only [generalizedAiryA_def, generalizedAiryB_def, mul_pow, hε, one_mul, h1, h2,
    cpow_neg (generalizedAiryOrder n : ℂ) (1 / 2)]
  linear_combination -(1 - ε) / 2 *
    ((generalizedAiryOrder n : ℂ) ^ (-(generalizedAiryOrder n : ℂ)) *
        regularizedHGFun 0 {1 - (generalizedAiryOrder n : ℂ)}
          ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2)) -
      (generalizedAiryOrder n : ℂ) ^ (generalizedAiryOrder n : ℂ) * z *
        regularizedHGFun 0 {1 + (generalizedAiryOrder n : ℂ)}
          ((generalizedAiryOrder n : ℂ) ^ 2 * z ^ (n + 2))) * hinv

/-- **DLMF 9.13.6**: for even `n`, `A_n(−z) = p^{1/2} B_n(z)`. -/
theorem generalizedAiryA_neg_of_even {n : ℕ} (hn : Even n) (z : ℂ) :
    generalizedAiryA n (-z) =
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z := by
  rw [← neg_one_mul, generalizedAiryA_mul_of_pow_eq_one (hn.add even_two).neg_one_pow]
  ring

/-- **DLMF 9.13.7**: for even `n`, `B_n(−z) = p^{−1/2} A_n(z)`. -/
theorem generalizedAiryB_neg_of_even {n : ℕ} (hn : Even n) (z : ℂ) :
    generalizedAiryB n (-z) =
      (generalizedAiryOrder n : ℂ) ^ (-(1 / 2) : ℂ) * generalizedAiryA n z := by
  rw [← neg_one_mul, generalizedAiryB_mul_of_pow_eq_one (hn.add even_two).neg_one_pow]
  ring

/-- If the entire function `w` solves `w′′ = zⁿ w` and `ε^{n+2} = 1`, then `z ↦ w(εz)` solves the
same equation. -/
private theorem iterate_deriv_two_comp_mul_left {n : ℕ} {w : ℂ → ℂ} (hw : Differentiable ℂ w)
    (hode : ∀ z, deriv^[2] w z = z ^ n * w z) {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    deriv^[2] (fun z => w (ε * z)) z = z ^ n * w (ε * z) := by
  rw [← iteratedDeriv_eq_iterate, congrFun (iteratedDeriv_comp_const_mul hw.contDiff ε) z,
    iteratedDeriv_eq_iterate, hode, mul_pow]
  linear_combination z ^ n * w (ε * z) * hε

/-- For `ε^{n+2} = 1`, the rotated function `z ↦ A_n(εz)` solves `w′′ = zⁿ w` (DLMF 9.13.1). -/
theorem generalizedAiryA_mul_left_ode {n : ℕ} {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    deriv^[2] (fun z => generalizedAiryA n (ε * z)) z = z ^ n * generalizedAiryA n (ε * z) :=
  iterate_deriv_two_comp_mul_left (differentiable_generalizedAiryA n) (generalizedAiryA_ode n)
    hε z

/-- For `ε^{n+2} = 1`, the rotated function `z ↦ B_n(εz)` solves `w′′ = zⁿ w` (DLMF 9.13.1). -/
theorem generalizedAiryB_mul_left_ode {n : ℕ} {ε : ℂ} (hε : ε ^ (n + 2) = 1) (z : ℂ) :
    deriv^[2] (fun z => generalizedAiryB n (ε * z)) z = z ^ n * generalizedAiryB n (ε * z) :=
  iterate_deriv_two_comp_mul_left (differentiable_generalizedAiryB n) (generalizedAiryB_ode n)
    hε z

/-- The rotation `ω = e^{2πip}` and its integer powers are `(n + 2)`-th roots of unity. -/
theorem exp_two_mul_generalizedAiryOrder_mul_pi_mul_I_zpow_pow (n : ℕ) (j : ℤ) :
    (exp (2 * (generalizedAiryOrder n * π * I)) ^ j) ^ (n + 2) = 1 := by
  have hp : (generalizedAiryOrder n : ℂ) * ((n : ℂ) + 2) = 1 := by
    rw [generalizedAiryOrder_def]
    push_cast
    exact one_div_mul_cancel (by norm_cast)
  rw [← exp_intCast_mul, ← exp_natCast_mul]
  refine exp_eq_one_iff.2 ⟨j, ?_⟩
  push_cast
  linear_combination (j * (2 * π * I)) * hp

/-- **Connection between rotated solutions**: `A_n(z) = c₁ A_n(ε₁z) + c₂ A_n(ε₂z)` whenever
`ε₁^{n+2} = ε₂^{n+2} = 1`, `c₁ + c₂ = 1` and `c₁ ε₁ + c₂ ε₂ = 1`. -/
theorem generalizedAiryA_eq_add_of_pow_eq_one {n : ℕ} {ε₁ ε₂ c₁ c₂ : ℂ} (h₁ : ε₁ ^ (n + 2) = 1)
    (h₂ : ε₂ ^ (n + 2) = 1) (hc : c₁ + c₂ = 1) (hcε : c₁ * ε₁ + c₂ * ε₂ = 1) (z : ℂ) :
    generalizedAiryA n z =
      c₁ * generalizedAiryA n (ε₁ * z) + c₂ * generalizedAiryA n (ε₂ * z) := by
  rw [generalizedAiryA_mul_of_pow_eq_one h₁, generalizedAiryA_mul_of_pow_eq_one h₂]
  linear_combination (-(generalizedAiryA n z +
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) / 2) * hc -
    (generalizedAiryA n z -
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) / 2 * hcε

/-- The two rotated values `A_n(ωz)` and `A_n(ω⁻¹z)`, `ω = e^{2πip}`, with their weights
`e^{∓πip}`, in terms of `u = e^{πip}`, `u⁻¹ = e^{−πip}`, `A_n(z)` and `B_n(z)`. -/
private theorem generalizedAiryA_rotation_pair (n : ℕ) (z : ℂ) :
    exp (-(generalizedAiryOrder n * π * I)) *
        generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) =
      ((exp (-(generalizedAiryOrder n * π * I)) + exp (generalizedAiryOrder n * π * I)) *
          generalizedAiryA n z +
        (exp (-(generalizedAiryOrder n * π * I)) - exp (generalizedAiryOrder n * π * I)) *
          ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) / 2 ∧
    exp (generalizedAiryOrder n * π * I) *
        generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z) =
      ((exp (generalizedAiryOrder n * π * I) + exp (-(generalizedAiryOrder n * π * I))) *
          generalizedAiryA n z +
        (exp (generalizedAiryOrder n * π * I) - exp (-(generalizedAiryOrder n * π * I))) *
          ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) / 2 := by
  have h₁ := exp_two_mul_generalizedAiryOrder_mul_pi_mul_I_zpow_pow n 1
  have h₂ := exp_two_mul_generalizedAiryOrder_mul_pi_mul_I_zpow_pow n (-1)
  rw [zpow_one] at h₁
  rw [zpow_neg_one] at h₂
  have hu : exp (-(generalizedAiryOrder n * π * I)) *
      exp (2 * (generalizedAiryOrder n * π * I)) = exp (generalizedAiryOrder n * π * I) := by
    rw [← exp_add]
    ring_nf
  have hv : exp (generalizedAiryOrder n * π * I) *
      (exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ =
        exp (-(generalizedAiryOrder n * π * I)) := by
    rw [← exp_neg, ← exp_add]
    ring_nf
  rw [generalizedAiryA_mul_of_pow_eq_one h₁, generalizedAiryA_mul_of_pow_eq_one h₂]
  constructor
  · linear_combination (generalizedAiryA n z -
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) / 2 * hu
  · linear_combination (generalizedAiryA n z -
      (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) / 2 * hv

/-- With `ω = e^{2πip}`: `e^{−πip} A_n(ωz) + e^{πip} A_n(ω⁻¹z) = 2 cos(pπ) A_n(z)`. -/
theorem generalizedAiryA_rotation_add (n : ℕ) (z : ℂ) :
    exp (-(generalizedAiryOrder n * π * I)) *
        generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) +
      exp (generalizedAiryOrder n * π * I) *
        generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z) =
      2 * cos (generalizedAiryOrder n * π) * generalizedAiryA n z := by
  obtain ⟨h₁, h₂⟩ := generalizedAiryA_rotation_pair n z
  rw [h₁, h₂, two_cos, neg_mul]
  ring

/-- With `ω = e^{2πip}`:
`e^{−πip} A_n(ωz) − e^{πip} A_n(ω⁻¹z) = −2i sin(pπ) p^{1/2} B_n(z)`. -/
theorem generalizedAiryA_rotation_sub (n : ℕ) (z : ℂ) :
    exp (-(generalizedAiryOrder n * π * I)) *
        generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) -
      exp (generalizedAiryOrder n * π * I) *
        generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z) =
      -(2 * I * sin (generalizedAiryOrder n * π) *
        ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) := by
  obtain ⟨h₁, h₂⟩ := generalizedAiryA_rotation_pair n z
  rw [h₁, h₂, mul_comm 2 I, mul_assoc I 2, two_sin, neg_mul]
  linear_combination (exp (-(generalizedAiryOrder n * π * I)) -
    exp (generalizedAiryOrder n * π * I)) *
      ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z) * I_sq

/-- **Rotation formula for `A_n`**: for `n ≠ 0` and `ω = e^{2πip}`,
`A_n(z) = (e^{−πip} A_n(ωz) + e^{πip} A_n(ω⁻¹z))/(2 cos pπ)`. -/
theorem generalizedAiryA_eq_rotation {n : ℕ} (hn : n ≠ 0) (z : ℂ) :
    generalizedAiryA n z =
      (exp (-(generalizedAiryOrder n * π * I)) *
          generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) +
        exp (generalizedAiryOrder n * π * I) *
          generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z)) /
        (2 * cos (generalizedAiryOrder n * π)) := by
  have hp : generalizedAiryOrder n * π < π / 2 := by
    have h2 : generalizedAiryOrder n < 1 / 2 := by
      rw [generalizedAiryOrder_def]
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      gcongr
      linarith
    nlinarith [Real.pi_pos]
  have hcos : cos (generalizedAiryOrder n * π) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_cos]
    exact ofReal_ne_zero.2 (Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [generalizedAiryOrder_pos n, Real.pi_pos], hp⟩).ne'
  rw [generalizedAiryA_rotation_add, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hcos)]

/-- **Rotation formula for `B_n`**: with `ω = e^{2πip}`,
`B_n(z) = i (e^{−πip} A_n(ωz) − e^{πip} A_n(ω⁻¹z))/(2 p^{1/2} sin pπ)`. -/
theorem generalizedAiryB_eq_rotation (n : ℕ) (z : ℂ) :
    generalizedAiryB n z =
      I * (exp (-(generalizedAiryOrder n * π * I)) *
          generalizedAiryA n (exp (2 * (generalizedAiryOrder n * π * I)) * z) -
        exp (generalizedAiryOrder n * π * I) *
          generalizedAiryA n ((exp (2 * (generalizedAiryOrder n * π * I)))⁻¹ * z)) /
        (2 * (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * sin (generalizedAiryOrder n * π)) := by
  have hp0 := generalizedAiryOrder_pos n
  have hsin : sin (generalizedAiryOrder n * π) ≠ 0 := by
    rw [← ofReal_mul, ← ofReal_sin]
    exact ofReal_ne_zero.2 (Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by nlinarith [generalizedAiryOrder_lt_one n, Real.pi_pos])).ne'
  have hq : (generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) ≠ 0 :=
    (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 (ofReal_ne_zero.2 hp0.ne')
  rw [generalizedAiryA_rotation_sub, eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hq) hsin)]
  linear_combination (2 * sin (generalizedAiryOrder n * π) *
    ((generalizedAiryOrder n : ℂ) ^ (1 / 2 : ℂ) * generalizedAiryB n z)) * I_sq

end TauCeti
