/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Derivative.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.Analysis.SpecialFunctions.Legendre.Branch
import TauCeti.Analysis.SpecialFunctions.Legendre.IntegerOrder.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Legendre functions of the first kind of integer order as derivatives

For `m : ℕ` and every complex degree `ν`, the Ferrers function and the associated Legendre function
of the first kind of order `±m` are elementary factors times the regularized Gauss function
`𝐅(ν + m + 1, m - ν; m + 1; (1 - z)/2)` (DLMF 14.3.4, 14.3.8), and those of order `m` are
elementary factors times the `m`-th derivative of the function of order `0` (DLMF 14.6.1, 14.6.3):

`ferrersP ν m z = (-1)^m (1 - z²)^{m/2} (d/dz)^m ferrersP ν 0 z`,
`P^m_ν(z) = (z - 1)^{m/2} (z + 1)^{m/2} (d/dz)^m P_ν(z)`.

The ratio `Γ(ν + m + 1) / Γ(ν - m + 1)` in DLMF 14.3.4 and 14.3.8 is written as the Pochhammer
polynomial `(ν - m + 1)_{2m}`, which equals it wherever both Gamma values are defined, so the
formulas hold for every `ν`. In the second formula `(z - 1)^{m/2} (z + 1)^{m/2}` is the branch of
`(z² - 1)^{m/2}` that is holomorphic on `ℂ \ (-∞, 1]` and positive on `(1, ∞)`.

## Main results

* `Complex.ferrersP_neg_order_eq_hypergeometric`,
  `Complex.associatedLegendreP_neg_order_eq_hypergeometric`: the order `-μ` for any complex `μ`.
* `Complex.ferrersP_nat_order_eq_hypergeometric`,
  `Complex.associatedLegendreP_nat_order_eq_hypergeometric`: the order `m`
  (DLMF 14.3.4, 14.3.8).
* `Complex.iteratedDeriv_ferrersP_zero_order`,
  `Complex.iteratedDeriv_associatedLegendreP_zero_order`: derivatives at order `0`.
* `Complex.ferrersP_nat_order_eq_iteratedDeriv`,
  `Complex.associatedLegendreP_nat_order_eq_iteratedDeriv`: DLMF 14.6.1 and 14.6.3.

## Implementation notes

The form at the order `-μ` is Euler's transformation (DLMF 15.8.1) of the definition; the order `m`
follows from it by the relation between the orders `m` and `-m` (`Complex.ferrersP_neg_nat_order`).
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

/-! ### Hypergeometric forms -/

/-- Euler's transformation (DLMF 15.8.1) of the hypergeometric factor of the order `-μ`. -/
private theorem regularizedGaussHypergeometric_legendre_neg_order (ν z μ : ℂ) :
    𝐅 (ν + 1) (-ν) (1 - -μ) ((1 - z) / 2) =
      (2 ^ μ)⁻¹ * (1 + z) ^ μ * 𝐅 (ν + μ + 1) (μ - ν) (μ + 1) ((1 - z) / 2) := by
  rw [sub_neg_eq_add, add_comm 1 μ, regularizedGaussHypergeometric_euler,
    regularizedGaussHypergeometric_comm, show μ + 1 - (ν + 1) - -ν = μ by ring,
    show μ + 1 - (ν + 1) = μ - ν by ring, show μ + 1 - -ν = ν + μ + 1 by ring,
    show 1 - (1 - z) / 2 = (1 + z) / 2 by ring, ← ofReal_ofNat (n := 2),
    TauCeti.div_ofReal_cpow (by norm_num), ofReal_ofNat]
  ring

/-- The Ferrers function of the first kind of **order** `-μ`, for every `ν`:
`ferrersP ν (-μ) z = 2^{-μ} (1 - z²)^{μ/2} 𝐅(ν + μ + 1, μ - ν; μ + 1; (1 - z)/2)`. If
`1 - z ∈ slitPlane` and `1 + z ∉ slitPlane`, both sides have the junk value `0`. -/
theorem ferrersP_neg_order_eq_hypergeometric (ν μ : ℂ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    ferrersP ν (-μ) z = (2 ^ μ)⁻¹ * (1 - z ^ 2) ^ (μ / 2) *
      𝐅 (ν + μ + 1) (μ - ν) (μ + 1) ((1 - z) / 2) := by
  by_cases hz₂ : 1 + z ∈ slitPlane
  swap
  · simp [ferrersP_def, regularizedGaussHypergeometric_of_one_add_notMem_slitPlane hz₂]
  rw [ferrersP_def, regularizedGaussHypergeometric_legendre_neg_order,
    one_add_div_one_sub_cpow hz hz₂, one_sub_sq_cpow hz hz₂,
    ← cpow_neg_div_two_mul_cpow (1 + z) μ, neg_div, neg_neg]
  ring

/-- The associated Legendre function of the first kind of **order** `-μ`, for
every `ν`:
`P^{-μ}_ν(z) = 2^{-μ} (z - 1)^{μ/2} (z + 1)^{μ/2} 𝐅(ν + μ + 1, μ - ν; μ + 1; (1 - z)/2)`. -/
theorem associatedLegendreP_neg_order_eq_hypergeometric (ν μ : ℂ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    associatedLegendreP ν (-μ) z =
      (2 ^ μ)⁻¹ * ((z - 1) ^ (μ / 2) * (z + 1) ^ (μ / 2)) *
        𝐅 (ν + μ + 1) (μ - ν) (μ + 1) ((1 - z) / 2) := by
  rw [associatedLegendreP_def, regularizedGaussHypergeometric_legendre_neg_order,
    add_one_div_sub_one_cpow hz, add_comm z 1,
    ← cpow_neg_div_two_mul_cpow (1 + z) μ, neg_div, neg_neg]
  ring

/-- The Ferrers function of the first kind of **integer order** `m` (DLMF 14.3.4), for every `ν`:
`ferrersP ν m z =
(-1)^m (ν - m + 1)_{2m} 2^{-m} (1 - z²)^{m/2} 𝐅(ν + m + 1, m - ν; m + 1; (1 - z)/2)`. DLMF writes
the Pochhammer polynomial as `Γ(ν + m + 1) / Γ(ν - m + 1)`. If `1 - z ∈ slitPlane` and
`1 + z ∉ slitPlane`, both sides have the junk value `0`. -/
theorem ferrersP_nat_order_eq_hypergeometric (ν : ℂ) (m : ℕ) {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    ferrersP ν m z = (-1) ^ m * (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) *
      ((2 ^ m)⁻¹ * (1 - z ^ 2) ^ ((m : ℂ) / 2) *
        𝐅 (ν + m + 1) (m - ν) (m + 1) ((1 - z) / 2)) := by
  rw [← cpow_natCast 2 m, ← ferrersP_neg_order_eq_hypergeometric ν m hz, mul_assoc,
    ferrersP_neg_nat_order,
    ← mul_assoc, ← mul_pow]
  simp

/-- The associated Legendre function of the first kind of **integer order** `m` (DLMF 14.3.8), for
every `ν`:
`P^m_ν(z) = (ν - m + 1)_{2m} 2^{-m} (z - 1)^{m/2} (z + 1)^{m/2}
𝐅(ν + m + 1, m - ν; m + 1; (1 - z)/2)`. DLMF writes the Pochhammer polynomial as
`Γ(ν + m + 1) / Γ(ν - m + 1)`. -/
theorem associatedLegendreP_nat_order_eq_hypergeometric (ν : ℂ) (m : ℕ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    associatedLegendreP ν m z = (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) *
      ((2 ^ m)⁻¹ * ((z - 1) ^ ((m : ℂ) / 2) * (z + 1) ^ ((m : ℂ) / 2)) *
        𝐅 (ν + m + 1) (m - ν) (m + 1) ((1 - z) / 2)) := by
  rw [← cpow_natCast 2 m, ← associatedLegendreP_neg_order_eq_hypergeometric ν m hz,
    associatedLegendreP_neg_nat_order]

/-! ### Derivatives of the functions of order zero -/

/-- The `m`-th derivative of the Legendre functions of the first kind of order `0`, for every `ν`
and `z`: `(d/dz)^m ferrersP ν 0 z =
(ν - m + 1)_{2m} 2^{-m} 𝐅(ν + m + 1, m - ν; m + 1; (1 - z)/2)`. The two functions of order `0`
are equal (`Complex.associatedLegendreP_zero_eq_ferrersP`). If `1 + z ∉ slitPlane`, both sides
have the junk value `0`. -/
theorem iteratedDeriv_ferrersP_zero_order (ν : ℂ) (m : ℕ) (z : ℂ) :
    iteratedDeriv m (ferrersP ν 0) z = (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) *
      ((2 ^ m)⁻¹ * 𝐅 (ν + m + 1) (m - ν) (m + 1) ((1 - z) / 2)) := by
  by_cases hz : 1 + z ∈ slitPlane
  · have hf : ferrersP ν 0 = fun x ↦ 𝐅 (ν + 1) (-ν) 1 (2⁻¹ * (1 - x)) := by
      ext x
      simp [ferrersP_def, div_eq_inv_mul]
    rw [hf, iteratedDeriv_comp_const_sub m (fun u ↦ 𝐅 (ν + 1) (-ν) 1 (2⁻¹ * u)) 1,
      TauCeti.iteratedDeriv_comp_mul_left]
    simp only [smul_eq_mul]
    rw [inv_mul_eq_div (2 : ℂ) (1 - z),
      iteratedDeriv_regularizedGaussHypergeometric _ _ _ _
        (one_sub_one_sub_div_two_mem_slitPlane_iff.2 hz),
      TauCeti.ascPochhammer_two_mul_eval_sub_natCast_add_one,
      inv_pow, add_right_comm ν 1, show -ν + (m : ℂ) = m - ν by ring, add_comm (1 : ℂ) m]
    ring
  rw [regularizedGaussHypergeometric_of_one_add_notMem_slitPlane hz, mul_zero, mul_zero]
  induction m generalizing z with
  | zero => simp [ferrersP_def, regularizedGaussHypergeometric_of_one_add_notMem_slitPlane hz]
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact deriv_zero_of_frequently_const <| (frequently_one_add_notMem_slitPlane hz).mono
      fun y hy ↦ ih y hy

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
  rw [ferrersP_nat_order_eq_hypergeometric ν m hz, iteratedDeriv_ferrersP_zero_order]
  ring

/-- The associated Legendre function of the first kind of **integer order as a derivative**
(DLMF 14.6.3), for every `ν`:
`P^m_ν(z) = (z - 1)^{m/2} (z + 1)^{m/2} (d/dz)^m P_ν(z)`. -/
theorem associatedLegendreP_nat_order_eq_iteratedDeriv (ν : ℂ) (m : ℕ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    associatedLegendreP ν m z = (z - 1) ^ ((m : ℂ) / 2) * (z + 1) ^ ((m : ℂ) / 2) *
      iteratedDeriv m (associatedLegendreP ν 0) z := by
  rw [associatedLegendreP_nat_order_eq_hypergeometric ν m hz,
    iteratedDeriv_associatedLegendreP_zero_order]
  ring

end Complex
