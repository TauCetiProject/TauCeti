/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Algebra.CubicDiscriminant
import TauCeti.RingTheory.RootsOfUnity.Basic

/-!
# The formulas of Cardano and Ferrari

This file gives the classical formulas for the roots of a cubic `X³ + pX + q` and of a quartic
`X⁴ + bX² + cX + d`, as factorizations of polynomials.

* *Cardano.* If `ω² + ω + 1 = 0`, the numbers `u + v`, `ωu + ω²v` and `ω²u + ωv` are the roots of
  `X³ + pX + q` with `p = -3uv` and `q = -(u³ + v³)`. Over a field with a primitive cube root of
  unity `ω`, this is the solution of the cubic by `u`, `v` with `u³ + v³ = -q` and `uv = -p/3`.
  Conversely `3u` and `3v` are the Lagrange resolvents of the three roots.
* *Ferrari.* For the roots `αⱼ` of `X⁴ + bX² + cX + d`, the three squares `(αᵢ + αⱼ)²`, `j ≠ i`, are
  the roots of the cubic `X³ + 2bX² + (b² - 4d)X - c²`; the sums `αᵢ + αⱼ` have product `-c` and sum
  `2αᵢ`. A root of the cubic also gives a factorization of the quartic into two quadratics.

The identities hold over commutative rings wherever no division occurs.

## Main results

* `Polynomial.X_pow_three_add_eq_prod_of_sq_add_add_one`: Cardano's formula over a commutative
  ring.
* `Polynomial.cardano`: Cardano's formula over a field.
* `Polynomial.exists_cardano`: the numbers `u` and `v` exist over an algebraically closed field.
* `Polynomial.exists_cardano_of_roots`: `u` and `v` from the roots.
* `Polynomial.vieta_of_X_pow_four_add`: Vieta's formulas for `X⁴ + bX² + cX + d`.
* `Polynomial.ferrari_prod_X_sub_C_sq`, `Polynomial.ferrari_prod`, `Polynomial.ferrari_sum`:
  Ferrari's cubic, and the product and the sum of the `αᵢ + αⱼ`.
* `Polynomial.ferrari_factorization`: the factorization of a quartic into two quadratics.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015, §1.4, (1.3)–(1.12), pp. 25–29.
* J.-P. Escofier, *Galois Theory*, Graduate Texts in Mathematics 204, Springer, 2001, §10.7,
  pp. 184–186, and §10.8, pp. 186–188.

The quartic part and Cardano's formula are adapted from B. Braams, `lean-POLY`
(`POLY/Galois/Cubic.lean` and `POLY/Galois/Quartic.lean`,
<https://github.com/bjbraams/lean-POLY>).
-/

public section

open Finset

namespace Polynomial

section Cubic

/-- **Cardano's formula** over a commutative ring: if `ω² + ω + 1 = 0`, `u³ + v³ = -q` and
`3uv = -p`, then `X³ + pX + q` is the product of the linear factors with roots `u + v`,
`ωu + ω²v` and `ω²u + ωv`. -/
theorem X_pow_three_add_eq_prod_of_sq_add_add_one {R : Type*} [CommRing R] {ω p q u v : R}
    (hω : ω ^ 2 + ω + 1 = 0) (huv₃ : u ^ 3 + v ^ 3 = -q) (huv : 3 * (u * v) = -p) :
    X ^ 3 + C p * X + C q =
      (X - C (u + v)) * (X - C (ω * u + ω ^ 2 * v)) * (X - C (ω ^ 2 * u + ω * v)) := by
  obtain rfl : p = -(3 * (u * v)) := by rw [huv, neg_neg]
  obtain rfl : q = -(u ^ 3 + v ^ 3) := by rw [huv₃, neg_neg]
  have hC : C ω ^ 2 + C ω + 1 = 0 := by simpa using congrArg C hω
  simp only [map_neg, map_mul, map_add, map_pow, map_ofNat]
  linear_combination (-X + C u + C v) * (-X * C u - X * C v + C u ^ 2 * C ω - C u ^ 2 +
    C u * C v * C ω ^ 2 - C u * C v * C ω + C u * C v + C v ^ 2 * C ω - C v ^ 2) * hC

variable {K : Type*} [Field K] {ω p q u v : K}

/-- **Cardano's formula**: if `ω` is a primitive cube root of unity, `u³ + v³ = -q` and
`uv = -p/3`, then `X³ + pX + q` is the product of the linear factors with roots `u + v`,
`ωu + ω²v` and `ω²u + ωv`. -/
theorem cardano (hω : IsPrimitiveRoot ω 3) (huv₃ : u ^ 3 + v ^ 3 = -q) (huv : u * v = -p / 3) :
    X ^ 3 + C p * X + C q =
      (X - C (u + v)) * (X - C (ω * u + ω ^ 2 * v)) * (X - C (ω ^ 2 * u + ω * v)) := by
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast hω.neZero'.out
  exact X_pow_three_add_eq_prod_of_sq_add_add_one
    (by linear_combination hω.one_add_add_sq) huv₃ (by rw [huv, mul_div_cancel₀ _ h3])

/-- Over an algebraically closed field, every `p` and `q` admit numbers `u` and `v` as in Cardano's
formula `Polynomial.cardano`: `u³ + v³ = -q` and `uv = -p/3`. In characteristic `3`, where
`-p/3 = 0` by convention, `u` and `v` exist but need not give the roots of `X³ + pX + q`. -/
theorem exists_cardano [IsAlgClosed K] (p q : K) :
    ∃ u v : K, u ^ 3 + v ^ 3 = -q ∧ u * v = -p / 3 := by
  obtain ⟨v₀, hv₀⟩ := IsAlgClosed.exists_pow_nat_eq (-q) three_pos
  generalize -p / 3 = m
  obtain rfl | hm := eq_or_ne m 0
  · exact ⟨0, v₀, by simp [hv₀], zero_mul v₀⟩
  -- `u³` is a root `t` of `T² + qT + m³`, and `v = m/u`.
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (C 1 * X ^ 2 + C q * X + C (m ^ 3))
    (by rw [degree_quadratic one_ne_zero]; norm_num)
  replace ht : t ^ 2 + q * t + m ^ 3 = 0 := by simpa using ht
  obtain ⟨u, rfl⟩ := IsAlgClosed.exists_pow_nat_eq t three_pos
  have hu : u ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 3 hm (by simpa using ht)
  refine ⟨u, m / u, ?_, mul_div_cancel₀ _ hu⟩
  rw [div_pow]
  field_simp
  linear_combination ht

/-- **Cardano's formula from the Lagrange resolvents**: if `α₀`, `α₁`, `α₂` are the roots of
`X³ + pX + q`, `ω` is a primitive cube root of unity, `3u = α₀ + ωα₁ + ω²α₂` and
`3v = α₀ + ω²α₁ + ωα₂`, then `u³ + v³ = -q`, `uv = -p/3`, and `α₀ = u + v`, `α₁ = ω²u + ωv`,
`α₂ = ωu + ω²v`. -/
theorem exists_cardano_of_roots (hω : IsPrimitiveRoot ω 3) {α : Fin 3 → K}
    (hf : X ^ 3 + C p * X + C q = ∏ i, (X - C (α i)))
    (hu : 3 * u = α 0 + ω * α 1 + ω ^ 2 * α 2) (hv : 3 * v = α 0 + ω ^ 2 * α 1 + ω * α 2) :
    u ^ 3 + v ^ 3 = -q ∧ u * v = -p / 3 ∧
      α 0 = u + v ∧ α 1 = ω ^ 2 * u + ω * v ∧ α 2 = ω * u + ω ^ 2 * v := by
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast hω.neZero'.out
  have hω' := hω.one_add_add_sq
  -- Vieta's formulas for the cubic.
  have hcubic : X ^ 3 + C p * X + C q = (⟨1, 0, p, q⟩ : Cubic K).toPoly := by simp [Cubic.toPoly]
  rw [hcubic, Fin.prod_univ_three, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective,
    Cubic.mk.injEq] at hf
  obtain ⟨-, h2, h1, h0⟩ := hf
  have e0 : α 0 = u + v := mul_left_cancel₀ h3 <| by
    linear_combination -hu - hv - (α 1 + α 2) * hω' + h2
  have e1 : α 1 = ω ^ 2 * u + ω * v := mul_left_cancel₀ h3 <| by
    linear_combination (-ω ^ 2) * hu + (-ω) * hv +
      (-(α 0) - 2 * (α 1) * ω + 2 * (α 1) - (α 2) * ω ^ 2 + (α 2) * ω - (α 2)) * hω' + h2
  have e2 : α 2 = ω * u + ω ^ 2 * v := mul_left_cancel₀ h3 <| by
    linear_combination (-ω) * hu + (-ω ^ 2) * hv +
      (-(α 0) - (α 1) * ω ^ 2 + (α 1) * ω - (α 1) - 2 * (α 2) * ω + 2 * (α 2)) * hω' + h2
  rw [e0, e1, e2] at h1 h0
  refine ⟨?_, ?_, e0, e1, e2⟩
  · linear_combination h0 +
      (-u ^ 3 * ω + u ^ 3 - u ^ 2 * v * ω ^ 2 - u * v ^ 2 * ω ^ 2 - v ^ 3 * ω + v ^ 3) * hω'
  · rw [eq_div_iff h3]
    linear_combination h1 +
      (u ^ 2 * ω + u * v * ω ^ 2 - u * v * ω + 3 * u * v + v ^ 2 * ω) * hω'

end Cubic

section Quartic

variable {R : Type*} [CommRing R] {b c d : R} {α : Fin 4 → R}

/-- **Vieta's formulas for a quartic without cubic term**: if `X⁴ + bX² + cX + d` is the product of
the `X - αⱼ`, then the `αⱼ` have sum `0`, and `b`, `-c`, `d` are their elementary symmetric
polynomials of degrees `2`, `3`, `4`. -/
theorem vieta_of_X_pow_four_add (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j))) :
    α 0 + α 1 + α 2 + α 3 = 0 ∧
      b = α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3 ∧
      c = -(α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) ∧
      d = α 0 * α 1 * α 2 * α 3 := by
  have h : ∏ j, (X - C (α j)) = X ^ 4 - C (α 0 + α 1 + α 2 + α 3) * X ^ 3 +
      C (α 0 * α 1 + α 0 * α 2 + α 0 * α 3 + α 1 * α 2 + α 1 * α 3 + α 2 * α 3) * X ^ 2 -
      C (α 0 * α 1 * α 2 + α 0 * α 1 * α 3 + α 0 * α 2 * α 3 + α 1 * α 2 * α 3) * X +
      C (α 0 * α 1 * α 2 * α 3) := by
    simp only [Fin.prod_univ_four, map_add, map_mul]
    ring
  have hcoeff (n : ℕ) := congrArg (fun g : R[X] ↦ g.coeff n) (hf.trans h)
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hcoeff
  have h3 := hcoeff 3
  have h2 := hcoeff 2
  have h1 := hcoeff 1
  have h0 := hcoeff 0
  norm_num at h3 h2 h1 h0
  exact ⟨by linear_combination h3, by linear_combination h2, by linear_combination h1,
    by linear_combination h0⟩

/-- The complements of the points of `Fin 4`. -/
private theorem univ_erase_fin_four :
    univ.erase (0 : Fin 4) = {1, 2, 3} ∧ univ.erase (1 : Fin 4) = {0, 2, 3} ∧
      univ.erase (2 : Fin 4) = {0, 1, 3} ∧ univ.erase (3 : Fin 4) = {0, 1, 2} := by
  decide

/-- **Ferrari's cubic**: for the roots `αⱼ` of `X⁴ + bX² + cX + d` and each `i`, the squares
`(αᵢ + αⱼ)²`, `j ≠ i`, are the roots of `X³ + 2bX² + (b² - 4d)X - c²`. -/
theorem ferrari_prod_X_sub_C_sq
    (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j))) (i : Fin 4) :
    ∏ j ∈ univ.erase i, (X - C ((α i + α j) ^ 2)) =
      X ^ 3 + C (2 * b) * X ^ 2 + C (b ^ 2 - 4 * d) * X - C (c ^ 2) := by
  obtain ⟨h1, rfl, rfl, rfl⟩ := vieta_of_X_pow_four_add hf
  obtain ⟨e0, e1, e2, e3⟩ := univ_erase_fin_four
  have h0 : α 0 = -(α 1 + α 2 + α 3) := by linear_combination h1
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, e0, e1, e2, e3,
      mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
      prod_insert, prod_singleton, h0] <;>
    simp only [map_add, map_mul, map_neg, map_sub, map_pow, map_ofNat] <;>
    ring

/-- For the roots `αⱼ` of `X⁴ + bX² + cX + d` and each `i`, the product of the sums `αᵢ + αⱼ`,
`j ≠ i`, is `-c`. -/
theorem ferrari_prod (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j)))
    (i : Fin 4) : ∏ j ∈ univ.erase i, (α i + α j) = -c := by
  obtain ⟨h1, -, rfl, -⟩ := vieta_of_X_pow_four_add hf
  obtain ⟨e0, e1, e2, e3⟩ := univ_erase_fin_four
  fin_cases i <;> simp [e0, e1, e2, e3]
  · linear_combination α 0 ^ 2 * h1
  · linear_combination α 1 ^ 2 * h1
  · linear_combination α 2 ^ 2 * h1
  · linear_combination α 3 ^ 2 * h1

/-- For the roots `αⱼ` of `X⁴ + bX² + cX + d` and each `i`, the sum of the `αᵢ + αⱼ`, `j ≠ i`, is
`2αᵢ`. Together with `Polynomial.ferrari_prod_X_sub_C_sq` this expresses the roots of the quartic
through square roots of the roots of a cubic, if `2` is invertible. -/
theorem ferrari_sum (hf : X ^ 4 + C b * X ^ 2 + C c * X + C d = ∏ j, (X - C (α j)))
    (i : Fin 4) : ∑ j ∈ univ.erase i, (α i + α j) = 2 * α i := by
  obtain ⟨h1, -⟩ := vieta_of_X_pow_four_add hf
  rw [sum_erase_eq_sub (mem_univ i), Fin.sum_univ_four]
  linear_combination h1

/-- **Ferrari's factorization**: if `8u³ + 8pu² + (2p² - 8r)u - q² = 0`, `w² = 2u` and `w ≠ 0`, then
`X⁴ + pX² + qX + r` is the product of `X² - wX + (p/2 + u + q/(2w))` and
`X² + wX + (p/2 + u - q/(2w))`. The hypotheses on `w` exclude characteristic `2`. -/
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

end Quartic

end Polynomial
