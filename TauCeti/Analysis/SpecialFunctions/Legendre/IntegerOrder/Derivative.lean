/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Derivative.Basic
import TauCeti.Analysis.SpecialFunctions.Legendre.IntegerOrder.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Legendre functions of the first kind of integer order as derivatives

For `m : ℕ` and every complex degree `ν`, the Ferrers function and the associated Legendre function
of the first kind of order `m` are elementary factors times the `m`-th derivative of the function
of order `0` (DLMF 14.6.1, 14.6.3). The first identity holds for `1 - z ∈ slitPlane` and the
second for `z - 1 ∈ slitPlane`.

`ferrersP ν m z = (-1)^m (1 - z²)^{m/2} (d/dz)^m ferrersP ν 0 z`,
`P^m_ν(z) = (z - 1)^{m/2} (z + 1)^{m/2} (d/dz)^m P_ν(z)`.

The ratio `Γ(ν + m + 1) / Γ(ν - m + 1)` in DLMF 14.3.4 and 14.3.8 is written as the Pochhammer
polynomial `(ν - m + 1)_{2m}`, which equals it wherever both Gamma values are defined, so the
formulas hold for every `ν`. In the second formula `(z - 1)^{m/2} (z + 1)^{m/2}` is the branch of
`(z² - 1)^{m/2}` that is holomorphic on `ℂ \ (-∞, 1]` and positive on `(1, ∞)`.

## Main results

* `Complex.iteratedDeriv_ferrersP_zero_order`,
  `Complex.iteratedDeriv_associatedLegendreP_zero_order`: derivatives at order `0`.
* `Complex.ferrersP_nat_order_eq_iteratedDeriv`,
  `Complex.associatedLegendreP_nat_order_eq_iteratedDeriv`: DLMF 14.6.1 and 14.6.3.

## Implementation notes

The proof uses the hypergeometric formulas
`Complex.ferrersP_nat_order_eq_mul_regularizedGaussHypergeometric`
and `Complex.associatedLegendreP_nat_order_eq_mul_regularizedGaussHypergeometric` from
`TauCeti.Analysis.SpecialFunctions.Legendre.IntegerOrder.Basic` (DLMF 14.3.4 and 14.3.8).
The derivatives are those of the regularized Gauss function (DLMF 15.5.2). For `1 + z ∉ slitPlane`
all functions here have the junk value `0`, and so have their derivatives, because the ray
`(-∞, -1]` has no isolated points.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Ch. 5, §15.1, (15.03), p. 185.
* N. N. Lebedev, *Special Functions and Their Applications*, §7.12, (7.12.4), (7.12.5),
  pp. 192–193.
* NIST *Digital Library of Mathematical Functions*, 14.3.4, 14.3.8, 14.6.1 and 14.6.3,
  <https://dlmf.nist.gov/14.6>.
-/

public section

namespace Complex

local notation "𝐅" => regularizedGaussHypergeometric

/-! ### Derivatives of the functions of order zero -/

/-- The `m`-th derivative of the Legendre functions of the first kind of order `0`, for every `ν`
and `z`: `(d/dz)^m ferrersP ν 0 z =
(ν - m + 1)_{2m} 2^{-m} 𝐅(ν + m + 1, m - ν; m + 1; (1 - z)/2)`. The two functions of order `0`
are equal (`Complex.associatedLegendreP_zero_eq_ferrersP`). If `1 + z ∉ slitPlane`, both sides
have the junk value `0`. -/
theorem iteratedDeriv_ferrersP_zero_order (ν : ℂ) (m : ℕ) (z : ℂ) :
    iteratedDeriv m (ferrersP ν 0) z = (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) *
      ((2 ^ m)⁻¹ * 𝐅 (ν + m + 1) (m - ν) (m + 1) ((1 - z) / 2)) := by
  have hf : ferrersP ν 0 = fun x ↦ 𝐅 (ν + 1) (-ν) 1 (2⁻¹ * (1 - x)) := by
    ext x
    simp [ferrersP_def, div_eq_inv_mul]
  rw [hf, iteratedDeriv_comp_const_sub m (fun u ↦ 𝐅 (ν + 1) (-ν) 1 (2⁻¹ * u)) 1,
    TauCeti.iteratedDeriv_comp_mul_left]
  simp only [smul_eq_mul]
  rw [inv_mul_eq_div (2 : ℂ) (1 - z),
    iteratedDeriv_regularizedGaussHypergeometric _ _ _ _ _,
    TauCeti.ascPochhammer_two_mul_eval_sub_natCast_add_one,
    inv_pow, add_right_comm ν 1, show -ν + (m : ℂ) = m - ν by ring, add_comm (1 : ℂ) m]
  ring

/-- The order-zero associated Legendre function has the same Gauss derivative formula
as the order-zero Ferrers function, including on the cut. -/
theorem iteratedDeriv_associatedLegendreP_zero_order (ν : ℂ) (m : ℕ) (z : ℂ) :
    iteratedDeriv m (associatedLegendreP ν 0) z = (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) *
      ((2 ^ m)⁻¹ * 𝐅 (ν + m + 1) (m - ν) (m + 1) ((1 - z) / 2)) := by
  rw [funext (associatedLegendreP_zero_eq_ferrersP ν), iteratedDeriv_ferrersP_zero_order]

/-- The Ferrers function of the first kind of **integer order as a derivative** (DLMF 14.6.1), for
every `ν`: `ferrersP ν m z = (-1)^m (1 - z²)^{m/2} (d/dz)^m ferrersP ν 0 z`. If
`1 - z ∈ slitPlane` and `1 + z ∉ slitPlane`, both sides have the junk value `0`. -/
theorem ferrersP_nat_order_eq_iteratedDeriv (ν : ℂ) (m : ℕ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    ferrersP ν m z =
      (-1) ^ m * (1 - z ^ 2) ^ ((m : ℂ) / 2) * iteratedDeriv m (ferrersP ν 0) z := by
  rw [ferrersP_nat_order_eq_mul_regularizedGaussHypergeometric ν m hz,
    iteratedDeriv_ferrersP_zero_order]
  ring

/-- The associated Legendre function of the first kind of **integer order as a derivative**
(DLMF 14.6.3), for every `ν`:
`P^m_ν(z) = (z - 1)^{m/2} (z + 1)^{m/2} (d/dz)^m P_ν(z)`. -/
theorem associatedLegendreP_nat_order_eq_iteratedDeriv (ν : ℂ) (m : ℕ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    associatedLegendreP ν m z = (z - 1) ^ ((m : ℂ) / 2) * (z + 1) ^ ((m : ℂ) / 2) *
      iteratedDeriv m (associatedLegendreP ν 0) z := by
  rw [associatedLegendreP_nat_order_eq_mul_regularizedGaussHypergeometric ν m hz,
    iteratedDeriv_associatedLegendreP_zero_order]
  ring

end Complex
