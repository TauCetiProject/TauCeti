/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Theta.Basic
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Group.Units.PowEq

/-!
# Checks for the theta function of the Tate curve: the calibration at `N = 3`

Let `θ` be the theta function with parameter `q = q₃³` (`TauCeti.tateTheta`), for a unit `q₃` of
a normed field `K`, and let `ζ` be a unit of `K`, a cube root of unity where so stated. The
calibration of the Weil pairing at `N = 3` compares two functions on `Kˣ`: the function
`g_T(t) = θ(t³ / ζ) / θ(t³)` of the point `T = ζ`, and the function
`g_S(t) = t⁻¹ θ(t³ / q₃) / θ(t³)` of the point `S = q₃`. Both are quotients in `K`, equal to `0`
where `θ(t³) = 0`, and these checks are identities between their values on `Kˣ`.

For a cube root of unity `ζ`, both functions are invariant under `t ↦ q t`, so they descend to the
multiplicative quotient `Kˣ / q^ℤ`. When `K` is complete with respect to a non-archimedean absolute
value and `‖q‖ < 1`, this quotient is the Tate curve with parameter `q`, whose theta function is `θ`
(`TauCeti.hasSum_tateTheta`), and for `ζ ≠ 1` the images of `S` and `T` are points of order `3`.

## Main results

* `thetaRatio_q₃_mul`, `thetaRatio_q₃_pow_three_mul`, `thetaRatio_ζ_mul`: `g_T(q₃ t) = ζ g_T(t)`
  for every unit `ζ`, and for a cube root of unity `ζ`, `g_T(q t) = g_T(t)` and `g_T(ζ t) = g_T(t)`.
* `thetaRatioForS_q₃_mul`, `thetaRatioForS_q₃_pow_three_mul`, `thetaRatioForS_ζ_mul`,
  `thetaRatioForS_ζ_mul_ne`: `g_S(q₃ t) = g_S(t)`, so `g_S(q t) = g_S(t)`, and for a cube root of
  unity `ζ`, `g_S(ζ t) = ζ⁻¹ g_S(t)`, which for `ζ ≠ 1` is not `ζ g_S(t)` wherever `g_S(t) ≠ 0`.

So where the functions do not vanish, `g_T(q₃ t) / g_T(t) = ζ`, the exchanged ratio
`g_S(ζ t) / g_S(t) = ζ⁻¹` is a different value for `ζ ≠ 1`, and for `S = T` the ratio is `1`.
When `ζ` is a cube root of unity and `Kˣ / q^ℤ` is the Tate curve, these are the ratios
`τ_S^* g_T / g_T`, `τ_T^* g_S / g_S` and `τ_T^* g_T / g_T` of the calibration.

## References

* J. Tate, *A review of non-Archimedean elliptic functions*, in *Elliptic curves, modular forms,
  & Fermat's last theorem* (Hong Kong, 1993), International Press (1995), 162–184.
-/

public section

namespace TauCeti.Examples.TateTheta

variable {K : Type*} [NormedField K]

/-- The function `g_T(t) = θ(t³ / ζ) / θ(t³)` on `Kˣ` of the point `T = ζ`, where `θ` is the theta
function with parameter `q = q₃³` (`TauCeti.tateTheta`). As a quotient in `K`, it is `0` where
`θ(t³) = 0`. -/
noncomputable def thetaRatio (q₃ ζ t : Kˣ) : K :=
  tateTheta (q₃ ^ 3) (t ^ 3 * ζ⁻¹) / tateTheta (q₃ ^ 3) (t ^ 3)

/-- The defining quotient of `g_T`. -/
theorem thetaRatio_def (q₃ ζ t : Kˣ) :
    thetaRatio q₃ ζ t = tateTheta (q₃ ^ 3) (t ^ 3 * ζ⁻¹) / tateTheta (q₃ ^ 3) (t ^ 3) :=
  (rfl)

/-- The function `g_S(t) = t⁻¹ θ(t³ / q₃) / θ(t³)` on `Kˣ` of the point `S = q₃`, where `θ` is the
theta function with parameter `q = q₃³`. As a quotient in `K`, it is `0` where `θ(t³) = 0`. -/
noncomputable def thetaRatioForS (q₃ t : Kˣ) : K :=
  (t : K)⁻¹ * (tateTheta (q₃ ^ 3) (t ^ 3 * q₃⁻¹) / tateTheta (q₃ ^ 3) (t ^ 3))

/-- The defining formula of `g_S`. -/
theorem thetaRatioForS_def (q₃ t : Kˣ) :
    thetaRatioForS q₃ t =
      (t : K)⁻¹ * (tateTheta (q₃ ^ 3) (t ^ 3 * q₃⁻¹) / tateTheta (q₃ ^ 3) (t ^ 3)) :=
  (rfl)

/-- **`g_T(q₃ t) = ζ g_T(t)`** for every unit `ζ`: with `q = q₃³`, `(q₃ t)³ = q t³`, and
translation by `q` multiplies `θ(t³ a) / θ(t³)` by `a⁻¹`
(`TauCeti.tateTheta_self_mul_div_tateTheta_self_mul`). So `g_T(q₃ t) / g_T(t) = ζ` wherever
`g_T(t) ≠ 0`. -/
theorem thetaRatio_q₃_mul (q₃ ζ t : Kˣ) : thetaRatio q₃ ζ (q₃ * t) = ζ * thetaRatio q₃ ζ t := by
  simp only [thetaRatio_def, mul_pow, mul_assoc, tateTheta_self_mul_div_tateTheta_self_mul,
    Units.val_inv_eq_inv_val, inv_inv]

/-- **`g_T(q t) = g_T(t)` for a cube root of unity `ζ`**: with `q = q₃³`, translation by `q₃` three
times multiplies `g_T` by `ζ³ = 1`. So `g_T` descends to `Kˣ / q^ℤ`. -/
theorem thetaRatio_q₃_pow_three_mul (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) :
    thetaRatio q₃ ζ (q₃ ^ 3 * t) = thetaRatio q₃ ζ t := by
  simp only [pow_three, mul_assoc, thetaRatio_q₃_mul]
  linear_combination thetaRatio q₃ ζ t * Units.val_pow_eq_one.mpr hζ

/-- **`g_T(ζ t) = g_T(t)` for a cube root of unity `ζ`**, since `(ζ t)³ = t³`. -/
theorem thetaRatio_ζ_mul (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) :
    thetaRatio q₃ ζ (ζ * t) = thetaRatio q₃ ζ t := by
  simp only [thetaRatio_def, mul_pow, hζ, one_mul]

/-- **`g_S(q₃ t) = g_S(t)`**: translation by `q` multiplies `θ(t³ / q₃) / θ(t³)` by `q₃`, which the
factor `t⁻¹` cancels. -/
theorem thetaRatioForS_q₃_mul (q₃ t : Kˣ) :
    thetaRatioForS q₃ (q₃ * t) = thetaRatioForS q₃ t := by
  simp only [thetaRatioForS_def, mul_pow, mul_assoc, tateTheta_self_mul_div_tateTheta_self_mul,
    Units.val_inv_eq_inv_val, inv_inv, Units.val_mul, mul_inv_rev,
    inv_mul_cancel_left₀ q₃.ne_zero]

/-- **`g_S(q t) = g_S(t)`** with `q = q₃³`: translation by `q₃` three times
(`thetaRatioForS_q₃_mul`). So `g_S` descends to `Kˣ / q^ℤ`. -/
theorem thetaRatioForS_q₃_pow_three_mul (q₃ t : Kˣ) :
    thetaRatioForS q₃ (q₃ ^ 3 * t) = thetaRatioForS q₃ t := by
  simp only [pow_three, mul_assoc, thetaRatioForS_q₃_mul]

/-- **`g_S(ζ t) = ζ⁻¹ g_S(t)` for a cube root of unity `ζ`**, since `(ζ t)³ = t³`. So the exchanged
ratio is `g_S(ζ t) / g_S(t) = ζ⁻¹` wherever `g_S(t) ≠ 0`. -/
theorem thetaRatioForS_ζ_mul (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) :
    thetaRatioForS q₃ (ζ * t) = (ζ : K)⁻¹ * thetaRatioForS q₃ t := by
  simp only [thetaRatioForS_def, mul_pow, hζ, one_mul, Units.val_mul, mul_inv, mul_assoc]

/-- **The exchanged ratio is a different value**: for a cube root of unity `ζ ≠ 1`,
`g_S(ζ t) ≠ ζ g_S(t)` wherever `g_S(t) ≠ 0`. Indeed `ζ⁻¹ = ζ` would give `ζ² = 1`, and then
`ζ = ζ³ = 1`. -/
theorem thetaRatioForS_ζ_mul_ne (q₃ ζ t : Kˣ) (hζ : ζ ^ 3 = 1) (hζ1 : ζ ≠ 1)
    (ht : thetaRatioForS q₃ t ≠ 0) :
    thetaRatioForS q₃ (ζ * t) ≠ ζ * thetaRatioForS q₃ t := by
  rw [thetaRatioForS_ζ_mul q₃ ζ t hζ]
  intro h
  have hinv : (ζ : K)⁻¹ = ζ := mul_right_cancel₀ ht h
  have h2 : (ζ : K) * ζ = 1 := by simpa only [hinv] using mul_inv_cancel₀ ζ.ne_zero
  exact hζ1 (Units.val_eq_one.mp
    (by linear_combination Units.val_pow_eq_one.mpr hζ - (ζ : K) * h2))

end TauCeti.Examples.TateTheta
