/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Legendre.FirstKind
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Poles
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.PrincipalBranch.Transformations
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Legendre functions of the first kind at integer order

For `m : ℕ` and every complex degree `ν`, the Ferrers function and the associated Legendre
function of the first kind of order `-m` are multiples of those of order `m` (DLMF 14.9.3,
14.9.13):

`(ν - m + 1)_{2m} ferrersP ν (-m) z = (-1)^m ferrersP ν m z`,
`(ν - m + 1)_{2m} P^{-m}_ν(z) = P^m_ν(z)`,

where `(x)_k` is the Pochhammer polynomial `x (x + 1) ⋯ (x + k - 1)` (`ascPochhammer`). DLMF
prints the factor as `Γ(ν + m + 1) / Γ(ν - m + 1)`; the polynomial `(ν - m + 1)_{2m}` equals it
wherever both Gamma values are defined, so the identities hold for every `ν`, including the zeros
`ν ∈ {m - 1, m - 2, …, -m}` of the polynomial, where the functions of order `m` vanish. Both
identities hold at every `z ∈ ℂ`: off the domains of holomorphy both sides take the same junk
value.

Applying these relations to the order `-m` formulas in `Legendre.FirstKind` gives the
hypergeometric forms at order `m` for `1 - z ∈ slitPlane` in the Ferrers case and
`z - 1 ∈ slitPlane` in the associated Legendre case.

## Main results

* `Complex.ferrersP_neg_nat_order`:
  `(ν - m + 1)_{2m} ferrersP ν (-m) z = (-1)^m ferrersP ν m z`.
* `Complex.associatedLegendreP_neg_nat_order`: `(ν - m + 1)_{2m} P^{-m}_ν(z) = P^m_ν(z)`.
* `Complex.ferrersP_nat_order_eq_mul_regularizedGaussHypergeometric` gives the Ferrers
  formula (DLMF 14.3.4).
* `Complex.associatedLegendreP_nat_order_eq_mul_regularizedGaussHypergeometric` gives the
  associated Legendre formula (DLMF 14.3.8).

## Implementation notes

At the lower parameter `1 - m` of the order `m`, the regularized Gauss function `𝐅` is
`(a)_m (b)_m x^m 𝐅(a + m, b + m; m + 1; x)` (DLMF 15.2.3_5,
`Complex.regularizedGaussHypergeometric_neg_natCast_lower`, which states it with the ordinary
`F = m! 𝐅`), and Euler's transformation (DLMF 15.8.1) turns `𝐅(ν + m + 1, m - ν; m + 1; x)`
into `(1 - x)^{-m} 𝐅(-ν, ν + 1; m + 1; x)`, the hypergeometric factor of the order `-m`. The
powers `x^m (1 - x)^{-m}` then cancel against the square of the prefactor of order `m/2`.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 5, §15.1,
  p. 185.
* NIST *Digital Library of Mathematical Functions*, 14.3.4, 14.3.8, 14.9.3, 14.9.13,
  15.2.3_5 and 15.8.1,
  <https://dlmf.nist.gov/14.9>.
-/

public section

namespace Complex

/-- At the lower parameter `1 - m`, the hypergeometric factor of the Legendre functions is
`(ν + 1)_m (-ν)_m (x / (1 - x))^m` times the one at the lower parameter `1 + m` (DLMF 15.2.3_5
followed by Euler's transformation 15.8.1). Off the cut plane both sides vanish. -/
private theorem regularizedGaussHypergeometric_legendre_one_sub_natCast (ν x : ℂ) (m : ℕ) :
    regularizedGaussHypergeometric (ν + 1) (-ν) (1 - m) x =
      (ascPochhammer ℂ m).eval (ν + 1) * (ascPochhammer ℂ m).eval (-ν) * (x / (1 - x)) ^ m *
        regularizedGaussHypergeometric (ν + 1) (-ν) (1 + m) x := by
  rcases m with _ | n
  · simp
  have hc : (1 : ℂ) - ↑(n + 1) = -n := by push_cast; ring
  have hΓ : Gamma ((n : ℂ) + 2) = ((n + 1).factorial : ℂ) := by
    rw [← Gamma_nat_eq_factorial]
    push_cast
    ring_nf
  have hfac : ((n + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast (n + 1).factorial_ne_zero
  -- Euler's transformation of `𝐅(ν + n + 2, n + 1 - ν; n + 2; x)`.
  have heuler := regularizedGaussHypergeometric_euler (ν + 1 + n + 1) (-ν + n + 1) (n + 2) x
  have he₁ : (n : ℂ) + 2 - (ν + 1 + n + 1) - (-ν + n + 1) = -((n + 1 : ℕ) : ℂ) := by
    push_cast; ring
  have he₂ : (n : ℂ) + 2 - (ν + 1 + n + 1) = -ν := by ring
  have he₃ : (n : ℂ) + 2 - (-ν + n + 1) = ν + 1 := by ring
  have he₄ : (1 : ℂ) + ↑(n + 1) = n + 2 := by push_cast; ring
  rw [he₁, he₂, he₃, regularizedGaussHypergeometric_comm (-ν), cpow_neg, cpow_natCast] at heuler
  rw [hc, regularizedGaussHypergeometric_neg_natCast_lower, gaussHypergeometric_def, hΓ, heuler,
    he₄, div_pow]
  field_simp

/-- The ratio `x / (1 - x)` of the hypergeometric factors at `x = (1 - z) / 2` is
`(1 - z) / (1 + z)`, at every `z`. -/
private theorem one_sub_div_two_div_one_sub (z : ℂ) :
    (1 - z) / 2 / (1 - (1 - z) / 2) = (1 - z) / (1 + z) := by
  rw [show (1 : ℂ) - (1 - z) / 2 = (1 + z) / 2 by ring,
    div_div_div_cancel_right₀ (two_ne_zero' ℂ)]

/-- The prefactors of order `m` and `-m`: if `w y = s` whenever `w ≠ 0`, and `y = 0` whenever
`w = 0`, then `w^{m/2} y^m = s^m w^{-m/2}`. -/
private theorem cpow_natCast_div_two_mul_pow {w y s : ℂ} (m : ℕ) (hy : w = 0 → y = 0)
    (hs : w ≠ 0 → w * y = s) :
    w ^ ((m : ℂ) / 2) * y ^ m = s ^ m * w ^ (-(m : ℂ) / 2) := by
  rcases m with _ | n
  · simp
  by_cases hw : w = 0
  · rw [hy hw, hw, zero_pow n.succ_ne_zero, mul_zero, zero_cpow, mul_zero]
    exact div_ne_zero (neg_ne_zero.2 (Nat.cast_ne_zero.2 n.succ_ne_zero)) two_ne_zero
  · have h : ((n + 1 : ℕ) : ℂ) / 2 = -((n + 1 : ℕ) : ℂ) / 2 + ((n + 1 : ℕ) : ℂ) := by ring
    rw [h, cpow_add _ _ hw, cpow_natCast, ← hs hw, mul_pow]
    ring

/-- **Negative integer order** of the Ferrers function (DLMF 14.9.3): for `m : ℕ` and every
complex `ν` and `z`, `(ν - m + 1)_{2m} ferrersP ν (-m) z = (-1)^m ferrersP ν m z`. The Pochhammer
polynomial `(ν - m + 1)_{2m}` is DLMF's `Γ(ν + m + 1) / Γ(ν - m + 1)` wherever both are defined. -/
theorem ferrersP_neg_nat_order (ν : ℂ) (m : ℕ) (z : ℂ) :
    (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) * ferrersP ν (-m) z = (-1) ^ m * ferrersP ν m z := by
  have hpref := cpow_natCast_div_two_mul_pow (w := (1 + z) / (1 - z)) (y := (1 - z) / (1 + z))
    (s := 1) m
    (fun hw => by
      rcases div_eq_zero_iff.1 hw with h | h
      · rw [h, div_zero]
      · rw [h, zero_div])
    (fun hw => by
      have h₁ : 1 + z ≠ 0 := fun h => hw (by rw [h, zero_div])
      have h₂ : 1 - z ≠ 0 := fun h => hw (by rw [h, div_zero])
      field_simp)
  rw [ferrersP_def, ferrersP_def, regularizedGaussHypergeometric_legendre_one_sub_natCast,
    sub_neg_eq_add, one_sub_div_two_div_one_sub,
    TauCeti.ascPochhammer_two_mul_eval_sub_natCast_add_one]
  linear_combination -((-1) ^ m * (ascPochhammer ℂ m).eval (ν + 1) *
    (ascPochhammer ℂ m).eval (-ν) *
    regularizedGaussHypergeometric (ν + 1) (-ν) (1 + m) ((1 - z) / 2)) * hpref

/-- **Negative integer order** of the associated Legendre function (DLMF 14.9.13): for `m : ℕ`
and every complex `ν` and `z`, `(ν - m + 1)_{2m} P^{-m}_ν(z) = P^m_ν(z)`. The Pochhammer
polynomial `(ν - m + 1)_{2m}` is DLMF's `Γ(ν + m + 1) / Γ(ν - m + 1)` wherever both are
defined. -/
theorem associatedLegendreP_neg_nat_order (ν : ℂ) (m : ℕ) (z : ℂ) :
    (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) * associatedLegendreP ν (-m) z =
      associatedLegendreP ν m z := by
  have hpref := cpow_natCast_div_two_mul_pow (w := (z + 1) / (z - 1)) (y := (1 - z) / (1 + z))
    (s := -1) m
    (fun hw => by
      rcases div_eq_zero_iff.1 hw with h | h
      · rw [add_comm, h, div_zero]
      · rw [show (1 : ℂ) - z = -(z - 1) by ring, h, neg_zero, zero_div])
    (fun hw => by
      have h₁ : 1 + z ≠ 0 := fun h => hw (by rw [add_comm, h, zero_div])
      have h₂ : z - 1 ≠ 0 := fun h => hw (by rw [h, div_zero])
      rw [add_comm z 1, div_mul_div_comm, div_eq_iff (mul_ne_zero h₂ h₁)]
      ring)
  rw [associatedLegendreP_def, associatedLegendreP_def,
    regularizedGaussHypergeometric_legendre_one_sub_natCast, sub_neg_eq_add,
    one_sub_div_two_div_one_sub, TauCeti.ascPochhammer_two_mul_eval_sub_natCast_add_one]
  linear_combination -((ascPochhammer ℂ m).eval (ν + 1) * (ascPochhammer ℂ m).eval (-ν) *
    regularizedGaussHypergeometric (ν + 1) (-ν) (1 + m) ((1 - z) / 2)) * hpref

local notation "𝐅" => regularizedGaussHypergeometric

/-- The Ferrers function of the first kind of **integer order** `m` (DLMF 14.3.4), for every `ν`:
`ferrersP ν m z =
(-1)^m (ν - m + 1)_{2m} 2^{-m} (1 - z²)^{m/2} 𝐅(ν + m + 1, m - ν; m + 1; (1 - z)/2)`. DLMF writes
the Pochhammer polynomial as `Γ(ν + m + 1) / Γ(ν - m + 1)`. If `1 - z ∈ slitPlane` and
`1 + z ∉ slitPlane`, both sides have the junk value `0`. -/
theorem ferrersP_nat_order_eq_mul_regularizedGaussHypergeometric (ν : ℂ) (m : ℕ) {z : ℂ}
    (hz : 1 - z ∈ slitPlane) :
    ferrersP ν m z = (-1) ^ m * (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) *
      ((2 ^ m)⁻¹ * (1 - z ^ 2) ^ ((m : ℂ) / 2) *
        𝐅 (ν + m + 1) (m - ν) (m + 1) ((1 - z) / 2)) := by
  rw [← cpow_natCast 2 m, ← ferrersP_neg_order_eq_mul_regularizedGaussHypergeometric ν m hz,
    mul_assoc, ferrersP_neg_nat_order, ← mul_assoc, ← mul_pow]
  simp

/-- The associated Legendre function of the first kind of **integer order** `m` (DLMF 14.3.8), for
every `ν`:
`P^m_ν(z) = (ν - m + 1)_{2m} 2^{-m} (z - 1)^{m/2} (z + 1)^{m/2}
𝐅(ν + m + 1, m - ν; m + 1; (1 - z)/2)`. DLMF writes the Pochhammer polynomial as
`Γ(ν + m + 1) / Γ(ν - m + 1)`. -/
theorem associatedLegendreP_nat_order_eq_mul_regularizedGaussHypergeometric (ν : ℂ) (m : ℕ) {z : ℂ}
    (hz : z - 1 ∈ slitPlane) :
    associatedLegendreP ν m z = (ascPochhammer ℂ (2 * m)).eval (ν - m + 1) *
      ((2 ^ m)⁻¹ * ((z - 1) ^ ((m : ℂ) / 2) * (z + 1) ^ ((m : ℂ) / 2)) *
        𝐅 (ν + m + 1) (m - ν) (m + 1) ((1 - z) / 2)) := by
  rw [← cpow_natCast 2 m,
    ← associatedLegendreP_neg_order_eq_mul_regularizedGaussHypergeometric ν m hz,
    associatedLegendreP_neg_nat_order]

end Complex
