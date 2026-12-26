/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Ferrari's formulas for the quartic

This file gives Ferrari's solution of the quartic `X⁴ + bX² + cX + d` through a cubic, as
identities between polynomials.

Suppose that `X⁴ + bX² + cX + d = (X - α₀)(X - α₁)(X - α₂)(X - α₃)` over a commutative ring.
Then for each `i` the cubic factors as

`X³ + 2bX² + (b² - 4d)X - c² = ∏_{j ≠ i} (X - (αᵢ + αⱼ)²)`,

and the three sums `αᵢ + αⱼ`, `j ≠ i`, have product `-c` and sum `2αᵢ`.

Conversely, over a field of characteristic different from `2`, let `t` be a nonzero root of the
cubic `X³ + 2pX² + (p² - 4r)X - q²` that has a square root `w` in the field, and put `u = t/2`.
Then `X⁴ + pX² + qX + r` is the product of the quadratics `X² - wX + (p/2 + u + q/(2w))` and
`X² + wX + (p/2 + u - q/(2w))`.

## Main results

* `Polynomial.vieta_of_X_pow_four_add`: Vieta's formulas for `X⁴ + bX² + cX + d`.
* `Polynomial.ferrari_prod_X_sub_C_sq`, `Polynomial.ferrari_prod`, `Polynomial.ferrari_sum`:
  Ferrari's cubic, and the product and the sum of the `αᵢ + αⱼ`.
* `Polynomial.ferrari_factorization`: the factorization of a quartic into two quadratics.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015, §1.4, (1.9)–(1.12), pp. 27–29.
* J.-P. Escofier, *Galois Theory*, Graduate Texts in Mathematics 204, Springer, 2001, §10.8,
  pp. 186–188.

The quartic formulas are adapted from B. Braams, `lean-POLY` (`POLY/Galois/Quartic.lean`,
<https://github.com/bjbraams/lean-POLY>).
-/

public section

open Finset

namespace Polynomial

variable {R : Type*} [CommRing R] {b c d : R} {α : Fin 4 → R}

/-- **Vieta's formulas for a quartic without cubic term**: if `X⁴ + bX² + cX + d` is the product of
the `X - αⱼ`, then the `αⱼ` have sum `0`, and `b`, `-c`, `d` are their elementary symmetric
polynomials of degrees `2`, `3`, `4`. -/
theorem vieta_of_X_pow_four_add (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j))) :
    α 0 + α 1 + α 2 + α 3 = 0 ∧
      b = α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3 ∧
      c = -(α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) ∧
      d = α 0 * α 1 * α 2 * α 3 := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := TauCeti.esymm_fin_four (R := ℤ)
  have h (k : ℕ) (hk : k ≤ 4) := MvPolynomial.aeval_esymm_eq_coeff_prod_X_sub_C (R := ℤ) α
    (by simpa using hk)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  have h4 := h 4 le_rfl
  simp only [← hf, e₁, e₂, e₃, e₄, Fintype.card_fin, map_add, map_mul, MvPolynomial.aeval_X,
    coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h1 h2 h3 h4
  norm_num at h1 h2 h3 h4
  exact ⟨h1, by linear_combination -h2, by linear_combination h3, by linear_combination -h4⟩

/-- A product over `Fin 4` of `X - αⱼ`, with the index `i` moved to the front. -/
private theorem prod_X_sub_C_fin_four_eq (α : Fin 4 → R) (i : Fin 4) :
    ∏ j, (X - C (α j)) = ∏ j, (X - C (![α i, α (i.succAbove 0), α (i.succAbove 1),
      α (i.succAbove 2)] j)) := by
  rw [Fin.prod_univ_succAbove _ i, Fin.prod_univ_three, Fin.prod_univ_four]
  simp [mul_assoc]

/-- **Ferrari's cubic**: if `X⁴ + bX² + cX + d = ∏ⱼ (X - αⱼ)`, then for each `i` the cubic
`X³ + 2bX² + (b² - 4d)X - c²` is the product of the `X - (αᵢ + αⱼ)²`, `j ≠ i`. -/
theorem ferrari_prod_X_sub_C_sq
    (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j))) (i : Fin 4) :
    ∏ j ∈ univ.erase i, (X - C ((α i + α j) ^ 2)) =
      X ^ 3 + C (2 * b) * X ^ 2 + C (b ^ 2 - 4 * d) * X - C (c ^ 2) := by
  rw [prod_X_sub_C_fin_four_eq α i] at hf
  obtain ⟨h1, rfl, rfl, rfl⟩ := vieta_of_X_pow_four_add hf
  rw [← Fin.prod_univ_succAbove_eq_erase (fun j ↦ X - C ((α i + α j) ^ 2)) i, Fin.prod_univ_three]
  simp only [Matrix.cons_val, Fin.isValue] at h1 ⊢
  generalize α i = x, α (i.succAbove 0) = y₀, α (i.succAbove 1) = y₁, α (i.succAbove 2) = y₂
    at h1 ⊢
  obtain rfl : x = -(y₀ + y₁ + y₂) := by linear_combination h1
  simp only [map_add, map_mul, map_neg, map_sub, map_pow, map_ofNat]
  ring

/-- If `X⁴ + bX² + cX + d = ∏ⱼ (X - αⱼ)`, then for each `i` the product of the sums `αᵢ + αⱼ`,
`j ≠ i`, is `-c`. -/
theorem ferrari_prod (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j)))
    (i : Fin 4) : ∏ j ∈ univ.erase i, (α i + α j) = -c := by
  rw [prod_X_sub_C_fin_four_eq α i] at hf
  obtain ⟨h1, -, rfl, -⟩ := vieta_of_X_pow_four_add hf
  rw [← Fin.prod_univ_succAbove_eq_erase (fun j ↦ α i + α j) i, Fin.prod_univ_three]
  simp only [Matrix.cons_val, Fin.isValue] at h1 ⊢
  linear_combination α i ^ 2 * h1

/-- If `X⁴ + bX² + cX + d = ∏ⱼ (X - αⱼ)`, then for each `i` the sum of the `αᵢ + αⱼ`, `j ≠ i`, is
`2αᵢ`. Together with `Polynomial.ferrari_prod_X_sub_C_sq`, if `2` is invertible, this writes `αᵢ`
as half the sum of square roots of the `(αᵢ + αⱼ)²`, the factors of Ferrari's cubic. -/
theorem ferrari_sum (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j)))
    (i : Fin 4) : ∑ j ∈ univ.erase i, (α i + α j) = 2 * α i := by
  obtain ⟨h1, -⟩ := vieta_of_X_pow_four_add hf
  rw [sum_erase_eq_sub (mem_univ i), Fin.sum_univ_four]
  linear_combination h1

/-- **Ferrari's factorization**: if `8u³ + 8pu² + (2p² - 8r)u - q² = 0`, `w² = 2u` and `w ≠ 0`, then
`X⁴ + pX² + qX + r` is the product of `X² - wX + (p/2 + u + q/(2w))` and
`X² + wX + (p/2 + u - q/(2w))`. Equivalently, `t = 2u` is a nonzero root of the cubic
`X³ + 2pX² + (p² - 4r)X - q²` with square root `w`. The hypotheses on `w` exclude
characteristic `2`. -/
theorem ferrari_factorization {K : Type*} [Field K] {p q r u w : K} (hw : w ^ 2 = 2 * u)
    (hw0 : w ≠ 0) (hu : 8 * u ^ 3 + 8 * p * u ^ 2 + (2 * p ^ 2 - 8 * r) * u - q ^ 2 = 0) :
    X ^ 4 + C p * X ^ 2 + C q * X + C r =
      (X ^ 2 - C w * X + C (p / 2 + u + q / (2 * w))) *
        (X ^ 2 + C w * X + C (p / 2 + u - q / (2 * w))) := by
  have h2u : 2 * u ≠ 0 := hw ▸ pow_ne_zero 2 hw0
  have h2 : (2 : K) ≠ 0 := left_ne_zero_of_mul h2u
  -- The product is `(X² + (P + u))² - (wX - t)²`, with `P = p/2` and `t = q/(2w)`.
  obtain ⟨P, rfl⟩ : ∃ P, p = 2 * P := ⟨p / 2, (mul_div_cancel₀ _ h2).symm⟩
  obtain ⟨t, rfl⟩ : ∃ t, q = 2 * w * t :=
    ⟨q / (2 * w), (mul_div_cancel₀ _ (mul_ne_zero h2 hw0)).symm⟩
  obtain rfl : r = (P + u) ^ 2 - t ^ 2 := by
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2 h2) h2u) ?_
    linear_combination -hu - 4 * t ^ 2 * hw
  have hw' : C w ^ 2 = 2 * C u := by rw [← map_pow, hw, map_mul, map_ofNat]
  rw [mul_div_cancel_left₀ _ h2, mul_div_cancel_left₀ _ (mul_ne_zero h2 hw0)]
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  linear_combination X ^ 2 * hw'

end Polynomial
