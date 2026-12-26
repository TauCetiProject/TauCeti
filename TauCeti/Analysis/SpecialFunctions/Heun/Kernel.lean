/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Trigonometric
public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.SecondDerivative.Prod

/-!
# Kernels of Heun's equation in angular variables

A kernel of Heun's equation is a function `K(z, t)` with `D_z K = D_t K`, where `D` is Heun's
operator `TauCeti.heunOperator` (with `ε = α + β + 1 - γ - δ`) acting on the indicated variable
(DLMF 31.10.3). Introduce angular variables `(θ, φ)` by

`z t = a cos² θ`, `(z - 1)(t - 1) = (1 - a) sin² θ sin² φ`

(the first and third relations of DLMF 31.10.7; the second, `-(z - a)(t - a) =
a (1 - a) sin² θ cos² φ`, follows from them for `a ≠ 0`). Then, as a function of `(θ, φ)`,

`sin² θ (K_θθ + ((1 - 2γ) tan θ + (2(δ + ε) - 1) cot θ) K_θ - 4αβ K)
  + K_φφ + ((2δ - 1) cot φ - (2ε - 1) tan φ) K_φ = (4 sin² θ / (t - z)) (D_z K - D_t K)`

wherever `z ≠ t` and `sin θ`, `cos θ`, `sin φ`, `cos φ` are nonzero. Hence `D_z K = D_t K` holds
at `(z, t)` if and only if the left side vanishes at `(θ, φ)`: this is DLMF 31.10.8, with the
coefficient of `K_φ` corrected (DLMF prints `(1 - 2δ) cot φ - (1 - 2ε) tan φ`). No condition on
`a` is needed, and the relations need only hold near the point.

The proof differentiates the two relations implicitly along the coordinate lines, which
determines the first and second derivatives of `z` and `t` in `θ` and `φ`, and combines them
with the second-order chain rule `ContDiffAt.deriv_deriv_comp_prodMk`.

## Main results

* `TauCeti.heunKernel_angular_eq_mul_sub`: the angular operator of DLMF 31.10.8 applied to
  `K(z(θ, φ), t(θ, φ))` is `4 sin² θ / (t - z)` times `D_z K - D_t K`.
* `TauCeti.heunOperator_eq_heunOperator_iff_heunKernel_angular_eq_zero`: the kernel equation
  `D_z K = D_t K` holds at `(z, t)` if and only if the angular equation 31.10.8 holds at
  `(θ, φ)`.

## References

* A. Ronveaux (ed.), *Heun's Differential Equations*, Oxford University Press, 1995, Part A,
  §6.2, (6.2.11)–(6.2.16), pp. 68–70.
* *NIST Digital Library of Mathematical Functions*, §31.10, equations 31.10.7–31.10.8.

The algebraic part of the proof is adapted from B. Braams, `lean-DLMF`, file
`DLMF/Heun/KernelAngles.lean` <https://github.com/bjbraams/lean-DLMF>.
-/

public section

open Complex Filter
open scoped Topology

namespace TauCeti

namespace HeunKernel

/-- The first-order coefficient identities of 31.10.8 (the coefficients of the second
derivatives of `𝒦`), from the solved first derivatives of `z, t` along the coordinate lines. -/
private theorem coefficient_identities_first {a Z T C u CP v zt tt zp tp : ℂ}
    (hTZ : T - Z ≠ 0) (hC : C = 1 - u) (hCP : CP = 1 - v)
    (hT : T = 1 + a * C - (1 - a) * u * v - Z)
    (hz2 : Z ^ 2 = (1 + a * C - (1 - a) * u * v) * Z - a * C)
    (hzt : zt = (-2 * a - Z * (-2 * a - 2 * (1 - a) * v)) / (T - Z))
    (htt : tt = -2 * a - 2 * (1 - a) * v - zt) (hzp : zp = -Z * (-2 * (1 - a) * u) / (T - Z))
    (htp : tp = -2 * (1 - a) * u - zp) :
    u * (C * u * zt ^ 2) + CP * v * zp ^ 2 = 4 * u / (T - Z) * (Z * (Z - 1) * (Z - a)) ∧
    u * (C * u * tt ^ 2) + CP * v * tp ^ 2 = -4 * u / (T - Z) * (T * (T - 1) * (T - a)) ∧
    u * (C * u * zt * tt) + CP * v * zp * tp = 0 := by
  subst htt htp hzt hzp hC hCP
  obtain ⟨D, rfl⟩ : ∃ D, T = Z + D := ⟨T - Z, by ring⟩
  have hD : D ≠ 0 := by simpa using hTZ
  have hDr : D = 1 + a * (1 - u) - (1 - a) * u * v - 2 * Z := by linear_combination hT
  clear hT hTZ
  rw [show Z + D - Z = D by ring]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    linear_combination (4 * Z * u * (-Z + a) * (Z - 1)) * hDr + (4 * u * (2 * Z ^ 2 + Z * a * u * v
      - Z * a * u - Z * a - Z * u * v - Z + a * u)) * hz2
  · field_simp
    linear_combination (-4 * u * (-D ^ 3 - D ^ 2 * Z - D ^ 2 * a * u * v + D ^ 2 * a * u + D ^ 2 * u
      * v - D * Z ^ 2 + D * Z * a * u * v - D * Z * a * u + D * Z * a - D * Z * u * v + D * Z + D *
      a * u - D * a + Z ^ 3 - 3 * Z ^ 2 * a * u * v + 3 * Z ^ 2 * a * u - 2 * Z ^ 2 * a + 3 * Z ^ 2
      * u * v - 2 * Z ^ 2 + 3 * Z * a ^ 2 * u ^ 2 * v ^ 2 - 6 * Z * a ^ 2 * u ^ 2 * v + 3 * Z * a ^
      2 * u ^ 2 + 4 * Z * a ^ 2 * u * v - 4 * Z * a ^ 2 * u + Z * a ^ 2 - 6 * Z * a * u ^ 2 * v ^ 2
      + 6 * Z * a * u ^ 2 * v - 4 * Z * a * u + 3 * Z * a + 3 * Z * u ^ 2 * v ^ 2 - 4 * Z * u * v +
      Z + 3 * a ^ 2 * u ^ 2 * v - 3 * a ^ 2 * u ^ 2 - 3 * a ^ 2 * u * v + 4 * a ^ 2 * u - a ^ 2 - 3
      * a * u ^ 2 * v + 3 * a * u * v + a * u - a)) * hDr + (4 * u * (2 * Z ^ 2 - 5 * Z * a * u * v
      + 5 * Z * a * u - 3 * Z * a + 5 * Z * u * v - 3 * Z + 3 * a ^ 2 * u ^ 2 * v ^ 2 - 6 * a ^ 2 *
      u ^ 2 * v + 3 * a ^ 2 * u ^ 2 + 4 * a ^ 2 * u * v - 4 * a ^ 2 * u + a ^ 2 - 6 * a * u ^ 2 * v
      ^ 2 + 6 * a * u ^ 2 * v - 3 * a * u + 2 * a + 3 * u ^ 2 * v ^ 2 - 4 * u * v + 1)) * hz2
  · field_simp
    linear_combination (4 * u ^ 2 * (Z * a ^ 2 * u * v ^ 2 - 2 * Z * a ^ 2 * u * v + Z * a ^ 2 * u +
      Z * a ^ 2 * v - Z * a ^ 2 - 2 * Z * a * u * v ^ 2 + 2 * Z * a * u * v + Z * u * v ^ 2 - Z * v
      + a ^ 2 * u * v - a ^ 2 * u - a ^ 2 * v + a ^ 2 - a * u * v + a * v)) * hDr + (-4 * u ^ 2 * (a
      ^ 2 * u * v ^ 2 - 2 * a ^ 2 * u * v + a ^ 2 * u + a ^ 2 * v - a ^ 2 - 2 * a * u * v ^ 2 + 2 *
      a * u * v + u * v ^ 2 - v)) * hz2

/-- The coefficient identity of 31.10.8 for the first derivative of `𝒦` in `z`, from the solved
first and second derivatives of `z, t` along the coordinate lines. -/
private theorem coefficient_identity_z {a γ δ ε Z T C u CP v zt tt zp tp Ztt Zpp : ℂ}
    (hTZ : T - Z ≠ 0) (hC : C = 1 - u) (hCP : CP = 1 - v)
    (hT : T = 1 + a * C - (1 - a) * u * v - Z)
    (hz2 : Z ^ 2 = (1 + a * C - (1 - a) * u * v) * Z - a * C)
    (hzt : zt = (-2 * a - Z * (-2 * a - 2 * (1 - a) * v)) / (T - Z))
    (htt : tt = -2 * a - 2 * (1 - a) * v - zt) (hzp : zp = -Z * (-2 * (1 - a) * u) / (T - Z))
    (htp : tp = -2 * (1 - a) * u - zp)
    (hZtt : Ztt = (-2 * a * (C - u) - 2 * (C * u * zt * tt) -
      Z * (-2 * a * (C - u) - 2 * (1 - a) * (C - u) * v)) / (T - Z))
    (hZpp : Zpp = (-2 * (CP * v * zp * tp) - Z * (-2 * (1 - a) * u * (CP - v))) / (T - Z)) :
    u * (Ztt + ((1 - 2 * γ) * u + (2 * δ + 2 * ε - 1) * C) * zt) + Zpp +
        ((2 * δ - 1) * CP - (2 * ε - 1) * v) * zp =
      4 * u / (T - Z) * (γ * (Z - 1) * (Z - a) + δ * Z * (Z - a) + ε * Z * (Z - 1)) := by
  subst hZtt hZpp htt htp hzt hzp hC hCP
  obtain ⟨D, rfl⟩ : ∃ D, T = Z + D := ⟨T - Z, by ring⟩
  have hD : D ≠ 0 := by simpa using hTZ
  have hDr : D = 1 + a * (1 - u) - (1 - a) * u * v - 2 * Z := by linear_combination hT
  clear hT hTZ
  rw [show Z + D - Z = D by ring]
  field_simp
  linear_combination (4 * u * (-D * Z ^ 2 * δ - D * Z ^ 2 * ε - D * Z ^ 2 * γ + D * Z * a * δ * u
    * v - D * Z * a * δ * u + D * Z * a * δ + D * Z * a * ε * u * v - D * Z * a * ε * u + D * Z *
    a * ε + D * Z * a * γ * u * v - D * Z * a * γ * u + D * Z * a * γ - D * Z * δ * u * v + D * Z
    * δ - D * Z * ε * u * v + D * Z * ε - D * Z * γ * u * v + D * Z * γ + D * a * δ * u - D * a *
    δ + D * a * ε * u - D * a * ε + D * a * γ * u - D * a * γ + 2 * Z ^ 3 * δ + 2 * Z ^ 3 * ε + 2
    * Z ^ 3 * γ - 3 * Z ^ 2 * a * δ * u * v + 3 * Z ^ 2 * a * δ * u - 3 * Z ^ 2 * a * δ - 3 * Z ^
    2 * a * ε * u * v + 3 * Z ^ 2 * a * ε * u - 3 * Z ^ 2 * a * ε - 3 * Z ^ 2 * a * γ * u * v + 3
    * Z ^ 2 * a * γ * u - 3 * Z ^ 2 * a * γ + 3 * Z ^ 2 * δ * u * v - 3 * Z ^ 2 * δ + 3 * Z ^ 2 *
    ε * u * v - 3 * Z ^ 2 * ε + 3 * Z ^ 2 * γ * u * v - 3 * Z ^ 2 * γ + Z * a ^ 2 * δ * u ^ 2 * v
    ^ 2 - 2 * Z * a ^ 2 * δ * u ^ 2 * v + Z * a ^ 2 * δ * u ^ 2 + 2 * Z * a ^ 2 * δ * u * v - 2 *
    Z * a ^ 2 * δ * u + Z * a ^ 2 * δ + Z * a ^ 2 * ε * u ^ 2 * v ^ 2 - 2 * Z * a ^ 2 * ε * u ^ 2
    * v + Z * a ^ 2 * ε * u ^ 2 + 2 * Z * a ^ 2 * ε * u * v - 2 * Z * a ^ 2 * ε * u + Z * a ^ 2 *
    ε + Z * a ^ 2 * γ * u ^ 2 * v ^ 2 - 2 * Z * a ^ 2 * γ * u ^ 2 * v + Z * a ^ 2 * γ * u ^ 2 + 2
    * Z * a ^ 2 * γ * u * v - 2 * Z * a ^ 2 * γ * u + Z * a ^ 2 * γ - 2 * Z * a ^ 2 * u ^ 2 * v ^
    2 + 4 * Z * a ^ 2 * u ^ 2 * v - 2 * Z * a ^ 2 * u ^ 2 - 2 * Z * a ^ 2 * u * v + 2 * Z * a ^ 2
    * u - 2 * Z * a * δ * u ^ 2 * v ^ 2 + 2 * Z * a * δ * u ^ 2 * v - 4 * Z * a * δ * u + 4 * Z *
    a * δ - 2 * Z * a * ε * u ^ 2 * v ^ 2 + 2 * Z * a * ε * u ^ 2 * v - 4 * Z * a * ε * u + 4 * Z
    * a * ε - 2 * Z * a * γ * u ^ 2 * v ^ 2 + 2 * Z * a * γ * u ^ 2 * v - 4 * Z * a * γ * u + 4 *
    Z * a * γ + 4 * Z * a * u ^ 2 * v ^ 2 - 4 * Z * a * u ^ 2 * v + Z * δ * u ^ 2 * v ^ 2 - 2 * Z
    * δ * u * v + Z * δ + Z * ε * u ^ 2 * v ^ 2 - 2 * Z * ε * u * v + Z * ε + Z * γ * u ^ 2 * v ^
    2 - 2 * Z * γ * u * v + Z * γ - 2 * Z * u ^ 2 * v ^ 2 + 2 * Z * u * v + a ^ 2 * δ * u ^ 2 * v
    - a ^ 2 * δ * u ^ 2 - a ^ 2 * δ * u * v + 2 * a ^ 2 * δ * u - a ^ 2 * δ + a ^ 2 * ε * u ^ 2 *
    v - a ^ 2 * ε * u ^ 2 - a ^ 2 * ε * u * v + 2 * a ^ 2 * ε * u - a ^ 2 * ε + a ^ 2 * γ * u ^ 2
    * v - a ^ 2 * γ * u ^ 2 - a ^ 2 * γ * u * v + 2 * a ^ 2 * γ * u - a ^ 2 * γ - 2 * a ^ 2 * u ^
    2 * v + 2 * a ^ 2 * u ^ 2 + 2 * a ^ 2 * u * v - 2 * a ^ 2 * u - a * δ * u ^ 2 * v + a * δ * u
    * v + a * δ * u - a * δ - a * ε * u ^ 2 * v + a * ε * u * v + a * ε * u - a * ε - a * γ * u ^
    2 * v + a * γ * u * v + a * γ * u - a * γ + 2 * a * u ^ 2 * v - 2 * a * u * v)) * hDr + (-4 *
    u * (4 * Z ^ 2 * δ + 4 * Z ^ 2 * ε + 4 * Z ^ 2 * γ - 4 * Z * a * δ * u * v + 4 * Z * a * δ * u
    - 4 * Z * a * δ - 4 * Z * a * ε * u * v + 4 * Z * a * ε * u - 4 * Z * a * ε - 4 * Z * a * γ *
    u * v + 4 * Z * a * γ * u - 4 * Z * a * γ + 4 * Z * δ * u * v - 4 * Z * δ + 4 * Z * ε * u * v
    - 4 * Z * ε + 4 * Z * γ * u * v - 4 * Z * γ + a ^ 2 * δ * u ^ 2 * v ^ 2 - 2 * a ^ 2 * δ * u ^
    2 * v + a ^ 2 * δ * u ^ 2 + 2 * a ^ 2 * δ * u * v - 2 * a ^ 2 * δ * u + a ^ 2 * δ + a ^ 2 * ε
    * u ^ 2 * v ^ 2 - 2 * a ^ 2 * ε * u ^ 2 * v + a ^ 2 * ε * u ^ 2 + 2 * a ^ 2 * ε * u * v - 2 *
    a ^ 2 * ε * u + a ^ 2 * ε + a ^ 2 * γ * u ^ 2 * v ^ 2 - 2 * a ^ 2 * γ * u ^ 2 * v + a ^ 2 * γ
    * u ^ 2 + 2 * a ^ 2 * γ * u * v - 2 * a ^ 2 * γ * u + a ^ 2 * γ - 2 * a ^ 2 * u ^ 2 * v ^ 2 +
    4 * a ^ 2 * u ^ 2 * v - 2 * a ^ 2 * u ^ 2 - 2 * a ^ 2 * u * v + 2 * a ^ 2 * u - 2 * a * δ * u
    ^ 2 * v ^ 2 + 2 * a * δ * u ^ 2 * v - 2 * a * δ * u + 2 * a * δ - 2 * a * ε * u ^ 2 * v ^ 2 +
    2 * a * ε * u ^ 2 * v - 2 * a * ε * u + 2 * a * ε - 2 * a * γ * u ^ 2 * v ^ 2 + 2 * a * γ * u
    ^ 2 * v - 2 * a * γ * u + 2 * a * γ + 4 * a * u ^ 2 * v ^ 2 - 4 * a * u ^ 2 * v + δ * u ^ 2 *
    v ^ 2 - 2 * δ * u * v + δ + ε * u ^ 2 * v ^ 2 - 2 * ε * u * v + ε + γ * u ^ 2 * v ^ 2 - 2 * γ
    * u * v + γ - 2 * u ^ 2 * v ^ 2 + 2 * u * v)) * hz2

/-- The coefficient identity of 31.10.8 for the first derivative of `𝒦` in `t`, from the solved
first and second derivatives of `z, t` along the coordinate lines. -/
private theorem coefficient_identity_t {a γ δ ε Z T C u CP v zt tt zp tp Ztt Ttt Zpp Tpp : ℂ}
    (hTZ : T - Z ≠ 0) (hC : C = 1 - u) (hCP : CP = 1 - v)
    (hT : T = 1 + a * C - (1 - a) * u * v - Z)
    (hz2 : Z ^ 2 = (1 + a * C - (1 - a) * u * v) * Z - a * C)
    (hzt : zt = (-2 * a - Z * (-2 * a - 2 * (1 - a) * v)) / (T - Z))
    (htt : tt = -2 * a - 2 * (1 - a) * v - zt) (hzp : zp = -Z * (-2 * (1 - a) * u) / (T - Z))
    (htp : tp = -2 * (1 - a) * u - zp)
    (hZtt : Ztt = (-2 * a * (C - u) - 2 * (C * u * zt * tt) -
      Z * (-2 * a * (C - u) - 2 * (1 - a) * (C - u) * v)) / (T - Z))
    (hZpp : Zpp = (-2 * (CP * v * zp * tp) - Z * (-2 * (1 - a) * u * (CP - v))) / (T - Z))
    (hTtt : Ttt = -2 * a * (C - u) - 2 * (1 - a) * (C - u) * v - Ztt)
    (hTpp : Tpp = -2 * (1 - a) * u * (CP - v) - Zpp) :
    u * (Ttt + ((1 - 2 * γ) * u + (2 * δ + 2 * ε - 1) * C) * tt) + Tpp +
        ((2 * δ - 1) * CP - (2 * ε - 1) * v) * tp =
      -4 * u / (T - Z) * (γ * (T - 1) * (T - a) + δ * T * (T - a) + ε * T * (T - 1)) := by
  subst hTtt hTpp hZtt hZpp htt htp hzt hzp hC hCP
  obtain ⟨D, rfl⟩ : ∃ D, T = Z + D := ⟨T - Z, by ring⟩
  have hD : D ≠ 0 := by simpa using hTZ
  have hDr : D = 1 + a * (1 - u) - (1 - a) * u * v - 2 * Z := by linear_combination hT
  clear hT hTZ
  rw [show Z + D - Z = D by ring]
  field_simp
  linear_combination (-4 * u * (-D ^ 3 * δ - D ^ 3 * ε - D ^ 3 * γ - D * Z ^ 2 * δ - D * Z ^ 2 * ε
    - D * Z ^ 2 * γ + D * Z * a * δ * u * v - D * Z * a * δ * u + D * Z * a * δ + D * Z * a * ε *
    u * v - D * Z * a * ε * u + D * Z * a * ε + D * Z * a * γ * u * v - D * Z * a * γ * u + D * Z
    * a * γ - D * Z * δ * u * v + D * Z * δ - D * Z * ε * u * v + D * Z * ε - D * Z * γ * u * v +
    D * Z * γ + D * a * δ * u - D * a * δ + D * a * ε * u - D * a * ε + D * a * γ * u - D * a * γ
    + 2 * Z ^ 3 * δ + 2 * Z ^ 3 * ε + 2 * Z ^ 3 * γ - 3 * Z ^ 2 * a * δ * u * v + 3 * Z ^ 2 * a *
    δ * u - 3 * Z ^ 2 * a * δ - 3 * Z ^ 2 * a * ε * u * v + 3 * Z ^ 2 * a * ε * u - 3 * Z ^ 2 * a
    * ε - 3 * Z ^ 2 * a * γ * u * v + 3 * Z ^ 2 * a * γ * u - 3 * Z ^ 2 * a * γ + 3 * Z ^ 2 * δ *
    u * v - 3 * Z ^ 2 * δ + 3 * Z ^ 2 * ε * u * v - 3 * Z ^ 2 * ε + 3 * Z ^ 2 * γ * u * v - 3 * Z
    ^ 2 * γ + Z * a ^ 2 * δ * u ^ 2 * v ^ 2 - 2 * Z * a ^ 2 * δ * u ^ 2 * v + Z * a ^ 2 * δ * u ^
    2 + 2 * Z * a ^ 2 * δ * u * v - 2 * Z * a ^ 2 * δ * u + Z * a ^ 2 * δ + Z * a ^ 2 * ε * u ^ 2
    * v ^ 2 - 2 * Z * a ^ 2 * ε * u ^ 2 * v + Z * a ^ 2 * ε * u ^ 2 + 2 * Z * a ^ 2 * ε * u * v -
    2 * Z * a ^ 2 * ε * u + Z * a ^ 2 * ε + Z * a ^ 2 * γ * u ^ 2 * v ^ 2 - 2 * Z * a ^ 2 * γ * u
    ^ 2 * v + Z * a ^ 2 * γ * u ^ 2 + 2 * Z * a ^ 2 * γ * u * v - 2 * Z * a ^ 2 * γ * u + Z * a ^
    2 * γ - 2 * Z * a ^ 2 * u ^ 2 * v ^ 2 + 4 * Z * a ^ 2 * u ^ 2 * v - 2 * Z * a ^ 2 * u ^ 2 - 2
    * Z * a ^ 2 * u * v + 2 * Z * a ^ 2 * u - 2 * Z * a * δ * u ^ 2 * v ^ 2 + 2 * Z * a * δ * u ^
    2 * v - 4 * Z * a * δ * u + 4 * Z * a * δ - 2 * Z * a * ε * u ^ 2 * v ^ 2 + 2 * Z * a * ε * u
    ^ 2 * v - 4 * Z * a * ε * u + 4 * Z * a * ε - 2 * Z * a * γ * u ^ 2 * v ^ 2 + 2 * Z * a * γ *
    u ^ 2 * v - 4 * Z * a * γ * u + 4 * Z * a * γ + 4 * Z * a * u ^ 2 * v ^ 2 - 4 * Z * a * u ^ 2
    * v + Z * δ * u ^ 2 * v ^ 2 - 2 * Z * δ * u * v + Z * δ + Z * ε * u ^ 2 * v ^ 2 - 2 * Z * ε *
    u * v + Z * ε + Z * γ * u ^ 2 * v ^ 2 - 2 * Z * γ * u * v + Z * γ - 2 * Z * u ^ 2 * v ^ 2 + 2
    * Z * u * v + a ^ 2 * δ * u ^ 2 * v - a ^ 2 * δ * u ^ 2 - a ^ 2 * δ * u * v + 2 * a ^ 2 * δ *
    u - a ^ 2 * δ + a ^ 2 * ε * u ^ 2 * v - a ^ 2 * ε * u ^ 2 - a ^ 2 * ε * u * v + 2 * a ^ 2 * ε
    * u - a ^ 2 * ε + a ^ 2 * γ * u ^ 2 * v - a ^ 2 * γ * u ^ 2 - a ^ 2 * γ * u * v + 2 * a ^ 2 *
    γ * u - a ^ 2 * γ - 2 * a ^ 2 * u ^ 2 * v + 2 * a ^ 2 * u ^ 2 + 2 * a ^ 2 * u * v - 2 * a ^ 2
    * u - a * δ * u ^ 2 * v + a * δ * u * v + a * δ * u - a * δ - a * ε * u ^ 2 * v + a * ε * u *
    v + a * ε * u - a * ε - a * γ * u ^ 2 * v + a * γ * u * v + a * γ * u - a * γ + 2 * a * u ^ 2
    * v - 2 * a * u * v)) * hDr + (4 * u * (4 * Z ^ 2 * δ + 4 * Z ^ 2 * ε + 4 * Z ^ 2 * γ - 4 * Z
    * a * δ * u * v + 4 * Z * a * δ * u - 4 * Z * a * δ - 4 * Z * a * ε * u * v + 4 * Z * a * ε *
    u - 4 * Z * a * ε - 4 * Z * a * γ * u * v + 4 * Z * a * γ * u - 4 * Z * a * γ + 4 * Z * δ * u
    * v - 4 * Z * δ + 4 * Z * ε * u * v - 4 * Z * ε + 4 * Z * γ * u * v - 4 * Z * γ + a ^ 2 * δ *
    u ^ 2 * v ^ 2 - 2 * a ^ 2 * δ * u ^ 2 * v + a ^ 2 * δ * u ^ 2 + 2 * a ^ 2 * δ * u * v - 2 * a
    ^ 2 * δ * u + a ^ 2 * δ + a ^ 2 * ε * u ^ 2 * v ^ 2 - 2 * a ^ 2 * ε * u ^ 2 * v + a ^ 2 * ε *
    u ^ 2 + 2 * a ^ 2 * ε * u * v - 2 * a ^ 2 * ε * u + a ^ 2 * ε + a ^ 2 * γ * u ^ 2 * v ^ 2 - 2
    * a ^ 2 * γ * u ^ 2 * v + a ^ 2 * γ * u ^ 2 + 2 * a ^ 2 * γ * u * v - 2 * a ^ 2 * γ * u + a ^
    2 * γ - 2 * a ^ 2 * u ^ 2 * v ^ 2 + 4 * a ^ 2 * u ^ 2 * v - 2 * a ^ 2 * u ^ 2 - 2 * a ^ 2 * u
    * v + 2 * a ^ 2 * u - 2 * a * δ * u ^ 2 * v ^ 2 + 2 * a * δ * u ^ 2 * v - 2 * a * δ * u + 2 *
    a * δ - 2 * a * ε * u ^ 2 * v ^ 2 + 2 * a * ε * u ^ 2 * v - 2 * a * ε * u + 2 * a * ε - 2 * a
    * γ * u ^ 2 * v ^ 2 + 2 * a * γ * u ^ 2 * v - 2 * a * γ * u + 2 * a * γ + 4 * a * u ^ 2 * v ^
    2 - 4 * a * u ^ 2 * v + δ * u ^ 2 * v ^ 2 - 2 * δ * u * v + δ + ε * u ^ 2 * v ^ 2 - 2 * ε * u
    * v + ε + γ * u ^ 2 * v ^ 2 - 2 * γ * u * v + γ - 2 * u ^ 2 * v ^ 2 + 2 * u * v)) * hz2

/-- The algebraic core of 31.10.8. The quantities `zt, tt` (resp. `zp, tp`) are the first
partial derivatives of `z, t` in `θ` divided by `cos θ sin θ` (resp. in `φ` divided by
`cos φ sin φ`), `Ztt, Ttt, Zpp, Tpp` the second partial derivatives, `u = sin²θ`, `C = cos²θ`,
`v = sin²φ`, `CP = cos²φ`. The hypotheses are the relations 31.10.7 and their first and second
derivatives along the coordinate lines; the conclusions are the coefficient identities of the
change of variables, with factor `4u/(t - z)`. -/
private theorem coefficient_identities {a γ δ ε Z T C u CP v zt tt zp tp Ztt Ttt Zpp Tpp : ℂ}
    (hTZ : T - Z ≠ 0) (hC : C = 1 - u) (hCP : CP = 1 - v)
    (r1 : Z * T = a * C) (r2 : (Z - 1) * (T - 1) = (1 - a) * u * v)
    (a1 : zt * T + Z * tt = -2 * a) (b1 : zt * (T - 1) + (Z - 1) * tt = 2 * (1 - a) * v)
    (a2 : Ztt * T + 2 * (C * u * zt * tt) + Z * Ttt = -2 * a * (C - u))
    (b2 : Ztt * (T - 1) + 2 * (C * u * zt * tt) + (Z - 1) * Ttt = 2 * (1 - a) * (C - u) * v)
    (c1 : zp * T + Z * tp = 0) (d1 : zp * (T - 1) + (Z - 1) * tp = 2 * (1 - a) * u)
    (c2 : Zpp * T + 2 * (CP * v * zp * tp) + Z * Tpp = 0)
    (d2 : Zpp * (T - 1) + 2 * (CP * v * zp * tp) + (Z - 1) * Tpp = 2 * (1 - a) * u * (CP - v)) :
    u * (C * u * zt ^ 2) + CP * v * zp ^ 2 = 4 * u / (T - Z) * (Z * (Z - 1) * (Z - a)) ∧
    u * (C * u * tt ^ 2) + CP * v * tp ^ 2 = -4 * u / (T - Z) * (T * (T - 1) * (T - a)) ∧
    u * (C * u * zt * tt) + CP * v * zp * tp = 0 ∧
    u * (Ztt + ((1 - 2 * γ) * u + (2 * δ + 2 * ε - 1) * C) * zt) + Zpp +
        ((2 * δ - 1) * CP - (2 * ε - 1) * v) * zp =
      4 * u / (T - Z) * (γ * (Z - 1) * (Z - a) + δ * Z * (Z - a) + ε * Z * (Z - 1)) ∧
    u * (Ttt + ((1 - 2 * γ) * u + (2 * δ + 2 * ε - 1) * C) * tt) + Tpp +
        ((2 * δ - 1) * CP - (2 * ε - 1) * v) * tp =
      -4 * u / (T - Z) * (γ * (T - 1) * (T - a) + δ * T * (T - a) + ε * T * (T - 1)) := by
  have hT : T = 1 + a * C - (1 - a) * u * v - Z := by linear_combination r1 - r2
  have hz2 : Z ^ 2 = (1 + a * C - (1 - a) * u * v) * Z - a * C := by
    linear_combination -r1 + Z * hT
  have hzt : zt = (-2 * a - Z * (-2 * a - 2 * (1 - a) * v)) / (T - Z) := by
    rw [eq_div_iff hTZ]; linear_combination a1 - Z * (a1 - b1)
  have htt : tt = -2 * a - 2 * (1 - a) * v - zt := by linear_combination a1 - b1
  have hzp : zp = -Z * (-2 * (1 - a) * u) / (T - Z) := by
    rw [eq_div_iff hTZ]; linear_combination c1 - Z * (c1 - d1)
  have htp : tp = -2 * (1 - a) * u - zp := by linear_combination c1 - d1
  have hZtt : Ztt = (-2 * a * (C - u) - 2 * (C * u * zt * tt) -
      Z * (-2 * a * (C - u) - 2 * (1 - a) * (C - u) * v)) / (T - Z) := by
    rw [eq_div_iff hTZ]; linear_combination a2 - Z * (a2 - b2)
  have hTtt : Ttt = -2 * a * (C - u) - 2 * (1 - a) * (C - u) * v - Ztt := by
    linear_combination a2 - b2
  have hZpp : Zpp = (-2 * (CP * v * zp * tp) - Z * (-2 * (1 - a) * u * (CP - v))) /
      (T - Z) := by
    rw [eq_div_iff hTZ]; linear_combination c2 - Z * (c2 - d2)
  have hTpp : Tpp = -2 * (1 - a) * u * (CP - v) - Zpp := by linear_combination c2 - d2
  obtain ⟨h1, h2, h3⟩ := coefficient_identities_first hTZ hC hCP hT hz2 hzt htt hzp htp
  exact ⟨h1, h2, h3, coefficient_identity_z hTZ hC hCP hT hz2 hzt htt hzp htp hZtt hZpp,
    coefficient_identity_t hTZ hC hCP hT hz2 hzt htt hzp htp hZtt hZpp hTtt hTpp⟩

/-- Implicit differentiation of a relation `f g = h k` holding near `x`, to first and second
order. -/
private theorem deriv_mul_eq_deriv_mul {f g h k : ℂ → ℂ} {x : ℂ} (hf : ContDiffAt ℂ 2 f x)
    (hg : ContDiffAt ℂ 2 g x) (hh : ContDiffAt ℂ 2 h x) (hk : ContDiffAt ℂ 2 k x)
    (hrel : ∀ᶠ y in 𝓝 x, f y * g y = h y * k y) :
    deriv f x * g x + f x * deriv g x = deriv h x * k x + h x * deriv k x ∧
      deriv (deriv f) x * g x + 2 * (deriv f x * deriv g x) + f x * deriv (deriv g) x =
        deriv (deriv h) x * k x + 2 * (deriv h x * deriv k x) + h x * deriv (deriv k) x := by
  have hrel' : (fun y ↦ f y * g y) =ᶠ[𝓝 x] fun y ↦ h y * k y := hrel
  refine ⟨?_, ?_⟩
  · rw [← deriv_fun_mul (hf.differentiableAt two_ne_zero) (hg.differentiableAt two_ne_zero),
      hrel'.deriv_eq, deriv_fun_mul (hh.differentiableAt two_ne_zero)
        (hk.differentiableAt two_ne_zero)]
  · have h1 := iteratedDeriv_two_fun_mul hf hg
    have h2 := iteratedDeriv_two_fun_mul hh hk
    rw [hrel'.iteratedDeriv_eq 2, h2] at h1
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h1.symm

/-- A function of `(θ, φ)` that is `C²` at a point is `C²` along both coordinate lines through
it. -/
private theorem contDiffAt_coordinate_lines {F : ℂ → ℂ → ℂ} {θ φ : ℂ}
    (hF : ContDiffAt ℂ 2 (fun p : ℂ × ℂ ↦ F p.1 p.2) (θ, φ)) :
    ContDiffAt ℂ 2 (fun σ ↦ F σ φ) θ ∧ ContDiffAt ℂ 2 (fun σ ↦ F θ σ) φ :=
  ⟨ContDiffAt.comp (g := fun p : ℂ × ℂ ↦ F p.1 p.2) θ hF (contDiffAt_id.prodMk contDiffAt_const),
    ContDiffAt.comp (g := fun p : ℂ × ℂ ↦ F p.1 p.2) φ hF (contDiffAt_const.prodMk contDiffAt_id)⟩

/-- Implicit differentiation of the relations `z t = a cos² θ`,
`(z - 1)(t - 1) = (1 - a) sin² θ sin² φ` along the coordinate lines through `(θ, φ)`, with the
first derivatives of `z`, `t` in `θ` (resp. `φ`) written as `cos θ sin θ` (resp. `cos φ sin φ`)
times reduced derivatives `zt`, `tt` (resp. `zp`, `tp`). -/
private theorem exists_coordinate_derivative_relations {a θ φ : ℂ} {Z T : ℂ → ℂ → ℂ}
    (hZ : ContDiffAt ℂ 2 (fun p : ℂ × ℂ ↦ Z p.1 p.2) (θ, φ))
    (hT : ContDiffAt ℂ 2 (fun p : ℂ × ℂ ↦ T p.1 p.2) (θ, φ))
    (hrel : ∀ᶠ p : ℂ × ℂ in 𝓝 (θ, φ), Z p.1 p.2 * T p.1 p.2 = a * cos p.1 ^ 2 ∧
      (Z p.1 p.2 - 1) * (T p.1 p.2 - 1) = (1 - a) * sin p.1 ^ 2 * sin p.2 ^ 2)
    (hZT : Z θ φ ≠ T θ φ) :
    ∃ zt tt zp tp : ℂ,
      deriv (fun σ ↦ Z σ φ) θ = cos θ * sin θ * zt ∧
      deriv (fun σ ↦ T σ φ) θ = cos θ * sin θ * tt ∧
      deriv (fun σ ↦ Z θ σ) φ = cos φ * sin φ * zp ∧
      deriv (fun σ ↦ T θ σ) φ = cos φ * sin φ * tp ∧
      zt * T θ φ + Z θ φ * tt = -2 * a ∧
      zt * (T θ φ - 1) + (Z θ φ - 1) * tt = 2 * (1 - a) * sin φ ^ 2 ∧
      deriv (deriv fun σ ↦ Z σ φ) θ * T θ φ + 2 * (cos θ ^ 2 * sin θ ^ 2 * zt * tt) +
          Z θ φ * deriv (deriv fun σ ↦ T σ φ) θ = -2 * a * (cos θ ^ 2 - sin θ ^ 2) ∧
      deriv (deriv fun σ ↦ Z σ φ) θ * (T θ φ - 1) + 2 * (cos θ ^ 2 * sin θ ^ 2 * zt * tt) +
          (Z θ φ - 1) * deriv (deriv fun σ ↦ T σ φ) θ =
        2 * (1 - a) * (cos θ ^ 2 - sin θ ^ 2) * sin φ ^ 2 ∧
      zp * T θ φ + Z θ φ * tp = 0 ∧
      zp * (T θ φ - 1) + (Z θ φ - 1) * tp = 2 * (1 - a) * sin θ ^ 2 ∧
      deriv (deriv fun σ ↦ Z θ σ) φ * T θ φ + 2 * (cos φ ^ 2 * sin φ ^ 2 * zp * tp) +
          Z θ φ * deriv (deriv fun σ ↦ T θ σ) φ = 0 ∧
      deriv (deriv fun σ ↦ Z θ σ) φ * (T θ φ - 1) + 2 * (cos φ ^ 2 * sin φ ^ 2 * zp * tp) +
          (Z θ φ - 1) * deriv (deriv fun σ ↦ T θ σ) φ =
        2 * (1 - a) * sin θ ^ 2 * (cos φ ^ 2 - sin φ ^ 2) := by
  have hrθ := (by fun_prop : ContinuousAt (fun σ : ℂ ↦ (σ, φ)) θ).tendsto.eventually hrel
  have hrφ := (by fun_prop : ContinuousAt (fun σ : ℂ ↦ (θ, σ)) φ).tendsto.eventually hrel
  obtain ⟨hZθ, hZφ⟩ := contDiffAt_coordinate_lines hZ
  obtain ⟨hTθ, hTφ⟩ := contDiffAt_coordinate_lines hT
  have hcos (c : ℂ) {x : ℂ} : ContDiffAt ℂ 2 (fun σ ↦ c * cos σ) x := by fun_prop
  have hsin (c : ℂ) {x : ℂ} : ContDiffAt ℂ 2 (fun σ ↦ c * sin σ) x := by fun_prop
  obtain ⟨A1, A2⟩ := deriv_mul_eq_deriv_mul hZθ hTθ (hcos a) (hcos 1)
    (hrθ.mono fun σ h ↦ h.1.trans (by ring))
  obtain ⟨B1, B2⟩ := deriv_mul_eq_deriv_mul (hZθ.sub contDiffAt_const)
    (hTθ.sub contDiffAt_const) (hsin ((1 - a) * sin φ ^ 2)) (hsin 1)
    (hrθ.mono fun σ h ↦ h.2.trans (by ring))
  obtain ⟨C1, C2⟩ := deriv_mul_eq_deriv_mul hZφ hTφ (contDiffAt_const (c := a * cos θ ^ 2))
    (contDiffAt_const (c := (1 : ℂ))) (hrφ.mono fun σ h ↦ h.1.trans (by ring))
  obtain ⟨D1, D2⟩ := deriv_mul_eq_deriv_mul (hZφ.sub contDiffAt_const)
    (hTφ.sub contDiffAt_const) (hsin ((1 - a) * sin θ ^ 2)) (hsin 1)
    (hrφ.mono fun σ h ↦ h.2.trans (by ring))
  simp only [deriv_const_mul_field', Complex.deriv_sin, Complex.deriv_cos', deriv.fun_neg',
    deriv_const', deriv_sub_const_fun] at A1 A2 B1 B2 C1 C2 D1 D2
  set Zt := deriv (fun σ ↦ Z σ φ) θ
  set Tt := deriv (fun σ ↦ T σ φ) θ
  set Zp := deriv (fun σ ↦ Z θ σ) φ
  set Tp := deriv (fun σ ↦ T θ σ) φ
  set Z0 := Z θ φ
  set T0 := T θ φ
  have hTZ : T0 - Z0 ≠ 0 := sub_ne_zero.2 hZT.symm
  -- solve the first-order relations for the derivatives
  have hZt :
      Zt = cos θ * sin θ * ((-2 * a - Z0 * (-2 * a - 2 * (1 - a) * sin φ ^ 2)) / (T0 - Z0)) := by
    field_simp
    linear_combination (1 - Z0) * A1 + Z0 * B1
  have hTt : Tt = cos θ * sin θ * (-2 * a - 2 * (1 - a) * sin φ ^ 2 -
      (-2 * a - Z0 * (-2 * a - 2 * (1 - a) * sin φ ^ 2)) / (T0 - Z0)) := by
    linear_combination A1 - B1 - hZt
  have hZp : Zp = cos φ * sin φ * (-Z0 * (-2 * (1 - a) * sin θ ^ 2) / (T0 - Z0)) := by
    field_simp
    linear_combination (1 - Z0) * C1 + Z0 * D1
  have hTp : Tp = cos φ * sin φ * (-2 * (1 - a) * sin θ ^ 2 -
      -Z0 * (-2 * (1 - a) * sin θ ^ 2) / (T0 - Z0)) := by
    linear_combination C1 - D1 - hZp
  rw [hZt, hTt] at A2 B2
  rw [hZp, hTp] at C2 D2
  exact ⟨_, _, _, _, hZt, hTt, hZp, hTp, by field_simp; ring, by field_simp; ring,
    by linear_combination A2, by linear_combination B2, by field_simp; ring, by field_simp; ring,
    by linear_combination C2, by linear_combination D2⟩

end HeunKernel

open HeunKernel in
/-- **The kernel equation in angular variables** (DLMF 31.10.7–31.10.8, with the coefficient of
`∂K/∂φ` corrected). Let `z = Z θ φ`, `t = T θ φ` satisfy `z t = a cos² θ` and
`(z - 1)(t - 1) = (1 - a) sin² θ sin² φ` near `(θ, φ)`, with `z ≠ t` and `sin θ`, `cos θ`,
`sin φ`, `cos φ` nonzero. For `K` that is `C²` at `(z, t)` and `ε = α + β + 1 - γ - δ`, the
function `𝒦(θ, φ) = K(z, t)` satisfies

`sin² θ (𝒦_θθ + ((1 - 2γ) tan θ + (2(δ + ε) - 1) cot θ) 𝒦_θ - 4αβ 𝒦)
  + 𝒦_φφ + ((2δ - 1) cot φ - (2ε - 1) tan φ) 𝒦_φ = (4 sin² θ / (t - z)) (D_z K - D_t K)`,

where `D` is Heun's operator acting on the indicated variable. -/
theorem heunKernel_angular_eq_mul_sub {a α β γ δ θ φ : ℂ} {Z T K : ℂ → ℂ → ℂ}
    (hZ : ContDiffAt ℂ 2 (fun p : ℂ × ℂ ↦ Z p.1 p.2) (θ, φ))
    (hT : ContDiffAt ℂ 2 (fun p : ℂ × ℂ ↦ T p.1 p.2) (θ, φ))
    (hrel : ∀ᶠ p : ℂ × ℂ in 𝓝 (θ, φ), Z p.1 p.2 * T p.1 p.2 = a * cos p.1 ^ 2 ∧
      (Z p.1 p.2 - 1) * (T p.1 p.2 - 1) = (1 - a) * sin p.1 ^ 2 * sin p.2 ^ 2)
    (hZT : Z θ φ ≠ T θ φ) (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (hs' : sin φ ≠ 0)
    (hc' : cos φ ≠ 0) (hK : ContDiffAt ℂ 2 (fun p : ℂ × ℂ ↦ K p.1 p.2) (Z θ φ, T θ φ)) :
    sin θ ^ 2 * (deriv (deriv fun θ' ↦ K (Z θ' φ) (T θ' φ)) θ +
          ((1 - 2 * γ) * tan θ + (2 * (δ + heunEps α β γ δ) - 1) * cot θ) *
            deriv (fun θ' ↦ K (Z θ' φ) (T θ' φ)) θ - 4 * α * β * K (Z θ φ) (T θ φ)) +
        deriv (deriv fun φ' ↦ K (Z θ φ') (T θ φ')) φ +
        ((2 * δ - 1) * cot φ - (2 * heunEps α β γ δ - 1) * tan φ) *
          deriv (fun φ' ↦ K (Z θ φ') (T θ φ')) φ =
      4 * sin θ ^ 2 / (T θ φ - Z θ φ) *
        (heunOperator a α β γ δ (fun z ↦ K z (T θ φ)) (Z θ φ) -
          heunOperator a α β γ δ (K (Z θ φ)) (T θ φ)) := by
  obtain ⟨hZθ, hZφ⟩ := contDiffAt_coordinate_lines hZ
  obtain ⟨hTθ, hTφ⟩ := contDiffAt_coordinate_lines hT
  -- the chain rule along the two coordinate lines
  have Dθ1 := (hK.differentiableAt two_ne_zero).deriv_comp_prodMk (x := fun σ ↦ Z σ φ)
    (y := fun σ ↦ T σ φ) (hZθ.differentiableAt two_ne_zero) (hTθ.differentiableAt two_ne_zero)
  have Dθ2 := hK.deriv_deriv_comp_prodMk (x := fun σ ↦ Z σ φ) (y := fun σ ↦ T σ φ) hZθ hTθ
  have Dφ1 := (hK.differentiableAt two_ne_zero).deriv_comp_prodMk (x := fun σ ↦ Z θ σ)
    (y := fun σ ↦ T θ σ) (hZφ.differentiableAt two_ne_zero) (hTφ.differentiableAt two_ne_zero)
  have Dφ2 := hK.deriv_deriv_comp_prodMk (x := fun σ ↦ Z θ σ) (y := fun σ ↦ T θ σ) hZφ hTφ
  dsimp only at Dθ1 Dθ2 Dφ1 Dφ2
  rw [Dθ1, Dθ2, Dφ1, Dφ2, heunOperator_apply, heunOperator_apply]
  obtain ⟨zt, tt, zp, tp, hzt, htt, hzp, htp, a1, b1, a2, b2, c1, d1, c2, d2⟩ :=
    exists_coordinate_derivative_relations hZ hT hrel hZT
  obtain ⟨r1, r2⟩ := hrel.self_of_nhds
  simp only [smul_eq_mul, tan_eq_sin_div_cos, cot_eq_cos_div_sin] at r1 r2 ⊢
  rw [hzt, htt, hzp, htp]
  set s := sin θ
  set c := cos θ
  set s' := sin φ
  set c' := cos φ
  set Z0 := Z θ φ
  set T0 := T θ φ
  have hC : c ^ 2 = 1 - s ^ 2 := by linear_combination sin_sq_add_cos_sq θ
  have hCP : c' ^ 2 = 1 - s' ^ 2 := by linear_combination sin_sq_add_cos_sq φ
  have hTZ : T0 - Z0 ≠ 0 := sub_ne_zero.2 (Ne.symm hZT)
  obtain ⟨Ezz, Ett, Ezt, Ez, Et⟩ := coefficient_identities (γ := γ) (δ := δ)
    (ε := heunEps α β γ δ) hTZ hC hCP r1 (by linear_combination r2) a1 b1 a2 b2 c1 d1 c2 d2
  have key1 (w : ℂ) : ((1 - 2 * γ) * (s / c) + (2 * (δ + heunEps α β γ δ) - 1) * (c / s)) *
      (c * s * w) = ((1 - 2 * γ) * s ^ 2 + (2 * δ + 2 * heunEps α β γ δ - 1) * c ^ 2) * w := by
    field_simp
  have key2 (w : ℂ) : ((2 * δ - 1) * (c' / s') - (2 * heunEps α β γ δ - 1) * (s' / c')) *
      (c' * s' * w) = ((2 * δ - 1) * c' ^ 2 - (2 * heunEps α β γ δ - 1) * s' ^ 2) * w := by
    field_simp
  have eK : 4 * s ^ 2 / (T0 - Z0) * (T0 - Z0) = 4 * s ^ 2 := by field_simp
  set H11 := deriv (deriv fun u ↦ K u T0) Z0
  set H22 := deriv (deriv fun v ↦ K Z0 v) T0
  set H12 := fderiv ℂ (fderiv ℂ fun p : ℂ × ℂ ↦ K p.1 p.2) (Z0, T0) (1, 0) (0, 1) +
    fderiv ℂ (fderiv ℂ fun p : ℂ × ℂ ↦ K p.1 p.2) (Z0, T0) (0, 1) (1, 0)
  set g1 := deriv (fun u ↦ K u T0) Z0
  set g2 := deriv (fun v ↦ K Z0 v) T0
  linear_combination H11 * Ezz + H22 * Ett + H12 * Ezt + g1 * Ez + g2 * Et +
    s ^ 2 * key1 (zt * g1 + tt * g2) + key2 (zp * g1 + tp * g2) + α * β * K Z0 T0 * eK

/-- **The kernel equation is equivalent to its angular form** (DLMF 31.10.7–31.10.8, with the
coefficient of `∂K/∂φ` corrected). Under the hypotheses of `heunKernel_angular_eq_mul_sub`,
`D_z K = D_t K` holds at `(z, t) = (Z θ φ, T θ φ)` if and only if `𝒦(θ, φ) = K(z, t)` satisfies

`sin² θ (𝒦_θθ + ((1 - 2γ) tan θ + (2(δ + ε) - 1) cot θ) 𝒦_θ - 4αβ 𝒦)
  + 𝒦_φφ + ((2δ - 1) cot φ - (2ε - 1) tan φ) 𝒦_φ = 0`

at `(θ, φ)`, where `ε = α + β + 1 - γ - δ`. -/
theorem heunOperator_eq_heunOperator_iff_heunKernel_angular_eq_zero {a α β γ δ θ φ : ℂ}
    {Z T K : ℂ → ℂ → ℂ} (hZ : ContDiffAt ℂ 2 (fun p : ℂ × ℂ ↦ Z p.1 p.2) (θ, φ))
    (hT : ContDiffAt ℂ 2 (fun p : ℂ × ℂ ↦ T p.1 p.2) (θ, φ))
    (hrel : ∀ᶠ p : ℂ × ℂ in 𝓝 (θ, φ), Z p.1 p.2 * T p.1 p.2 = a * cos p.1 ^ 2 ∧
      (Z p.1 p.2 - 1) * (T p.1 p.2 - 1) = (1 - a) * sin p.1 ^ 2 * sin p.2 ^ 2)
    (hZT : Z θ φ ≠ T θ φ) (hs : sin θ ≠ 0) (hc : cos θ ≠ 0) (hs' : sin φ ≠ 0)
    (hc' : cos φ ≠ 0) (hK : ContDiffAt ℂ 2 (fun p : ℂ × ℂ ↦ K p.1 p.2) (Z θ φ, T θ φ)) :
    heunOperator a α β γ δ (fun z ↦ K z (T θ φ)) (Z θ φ) =
        heunOperator a α β γ δ (K (Z θ φ)) (T θ φ) ↔
      sin θ ^ 2 * (deriv (deriv fun θ' ↦ K (Z θ' φ) (T θ' φ)) θ +
          ((1 - 2 * γ) * tan θ + (2 * (δ + heunEps α β γ δ) - 1) * cot θ) *
            deriv (fun θ' ↦ K (Z θ' φ) (T θ' φ)) θ - 4 * α * β * K (Z θ φ) (T θ φ)) +
        deriv (deriv fun φ' ↦ K (Z θ φ') (T θ φ')) φ +
        ((2 * δ - 1) * cot φ - (2 * heunEps α β γ δ - 1) * tan φ) *
          deriv (fun φ' ↦ K (Z θ φ') (T θ φ')) φ = 0 := by
  have hfac : 4 * sin θ ^ 2 / (T θ φ - Z θ φ) ≠ 0 :=
    div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)) (sub_ne_zero.2 hZT.symm)
  rw [heunKernel_angular_eq_mul_sub hZ hT hrel hZT hs hc hs' hc' hK, mul_eq_zero, sub_eq_zero,
    or_iff_right hfac]

end TauCeti
