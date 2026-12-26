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
# Cardano's formula

This file gives Cardano's formula for the cubic `X³ + pX + q` as a factorization of polynomials.
If `ω² + ω + 1 = 0`, `u³ + v³ = -q` and `3uv = -p`, then

`X³ + pX + q = (X - (u + v))(X - (ωu + ω²v))(X - (ω²u + ωv))`

over any commutative ring. Over a field with a primitive cube root of unity `ω`, this solves the
cubic by numbers `u`, `v` with `u³ + v³ = -q` and `uv = -p/3`, which exist over an algebraically
closed field. Conversely, if `X³ + pX + q = (X - α₀)(X - α₁)(X - α₂)`, then `3u` and `3v` are
the Lagrange resolvents `α₀ + ωα₁ + ω²α₂` and `α₀ + ω²α₁ + ωα₂`.

## Main results

* `Polynomial.X_pow_three_add_eq_prod_of_sq_add_add_one`: Cardano's formula over a commutative
  ring.
* `IsPrimitiveRoot.cardano`: Cardano's formula over a field.
* `Polynomial.exists_cardano`: the numbers `u` and `v` exist over an algebraically closed field.
* `IsPrimitiveRoot.exists_cardano_of_roots`: `u` and `v` from a factorization into linear factors.

## References

* I. Stewart, *Galois Theory*, 4th ed., CRC Press, 2015, §1.4, (1.3)–(1.8), pp. 25–27.
* J.-P. Escofier, *Galois Theory*, Graduate Texts in Mathematics 204, Springer, 2001, §10.7,
  pp. 184–186.

Cardano's formula is adapted from B. Braams, `lean-POLY` (`POLY/Galois/Cubic.lean`,
<https://github.com/bjbraams/lean-POLY>).
-/

public section

open Polynomial

namespace Polynomial

/-- **Cardano's formula** over a commutative ring: if `ω² + ω + 1 = 0`, `u³ + v³ = -q` and
`3uv = -p`, then `X³ + pX + q` is the product of the linear factors `X - (u + v)`,
`X - (ωu + ω²v)` and `X - (ω²u + ωv)`. -/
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

variable {K : Type*} [Field K]

/-- Over an algebraically closed field, every `p` and `q` admit numbers `u` and `v` as in Cardano's
formula `IsPrimitiveRoot.cardano`: `u³ + v³ = -q` and `uv = -p/3`. In characteristic `3`, where
`-p/3 = 0` by convention, `u` and `v` exist but need not give a factorization of `X³ + pX + q`. -/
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

end Polynomial

namespace IsPrimitiveRoot

variable {K : Type*} [Field K] {ω p q u v : K}

/-- **Cardano's formula**: if `ω` is a primitive cube root of unity, `u³ + v³ = -q` and
`uv = -p/3`, then `X³ + pX + q` is the product of the linear factors `X - (u + v)`,
`X - (ωu + ω²v)` and `X - (ω²u + ωv)`. -/
theorem cardano (hω : IsPrimitiveRoot ω 3) (huv₃ : u ^ 3 + v ^ 3 = -q) (huv : u * v = -p / 3) :
    X ^ 3 + C p * X + C q =
      (X - C (u + v)) * (X - C (ω * u + ω ^ 2 * v)) * (X - C (ω ^ 2 * u + ω * v)) := by
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast hω.neZero'.out
  exact X_pow_three_add_eq_prod_of_sq_add_add_one
    (by linear_combination hω.one_add_add_sq) huv₃ (by rw [huv, mul_div_cancel₀ _ h3])

/-- **Cardano's formula from the Lagrange resolvents**: if
`X³ + pX + q = (X - α₀)(X - α₁)(X - α₂)`, `ω` is a primitive cube root of unity,
`3u = α₀ + ωα₁ + ω²α₂` and `3v = α₀ + ω²α₁ + ωα₂`, then `u³ + v³ = -q`, `uv = -p/3`, and
`α₀ = u + v`, `α₁ = ω²u + ωv`, `α₂ = ωu + ω²v`. -/
theorem exists_cardano_of_roots (hω : IsPrimitiveRoot ω 3) {α : Fin 3 → K}
    (hf : X ^ 3 + C p * X + C q = ∏ i, (X - C (α i)))
    (hu : 3 * u = α 0 + ω * α 1 + ω ^ 2 * α 2) (hv : 3 * v = α 0 + ω ^ 2 * α 1 + ω * α 2) :
    u ^ 3 + v ^ 3 = -q ∧ u * v = -p / 3 ∧
      α 0 = u + v ∧ α 1 = ω ^ 2 * u + ω * v ∧ α 2 = ω * u + ω ^ 2 * v := by
  have h3 : (3 : K) ≠ 0 := by exact_mod_cast hω.neZero'.out
  have hω' := hω.one_add_add_sq
  -- The roots in terms of `u` and `v`, from the coefficient of `X²` (Vieta's formulas).
  have hf₂ := hf
  have hcubic : X ^ 3 + C p * X + C q = (⟨1, 0, p, q⟩ : Cubic K).toPoly := by simp [Cubic.toPoly]
  rw [hcubic, Fin.prod_univ_three, Cubic.prod_X_sub_C_eq, Cubic.toPoly_injective,
    Cubic.mk.injEq] at hf₂
  obtain ⟨-, h2, -, -⟩ := hf₂
  have e0 : α 0 = u + v := mul_left_cancel₀ h3 <| by
    linear_combination -hu - hv - (α 1 + α 2) * hω' + h2
  have e1 : α 1 = ω ^ 2 * u + ω * v := mul_left_cancel₀ h3 <| by
    linear_combination (-ω ^ 2) * hu + (-ω) * hv +
      (-(α 0) - 2 * (α 1) * ω + 2 * (α 1) - (α 2) * ω ^ 2 + (α 2) * ω - (α 2)) * hω' + h2
  have e2 : α 2 = ω * u + ω ^ 2 * v := mul_left_cancel₀ h3 <| by
    linear_combination (-ω) * hu + (-ω ^ 2) * hv +
      (-(α 0) - (α 1) * ω ^ 2 + (α 1) * ω - (α 1) - 2 * (α 2) * ω + 2 * (α 2)) * hω' + h2
  -- With these roots, Cardano's formula identifies `p` and `q`.
  have hcard := X_pow_three_add_eq_prod_of_sq_add_add_one (p := -(3 * (u * v)))
    (q := -(u ^ 3 + v ^ 3)) (by linear_combination hω') (neg_neg _).symm (neg_neg _).symm
  rw [Fin.prod_univ_three, e0, e1, e2, mul_right_comm (X - C (u + v)), ← hcard] at hf
  have hq := congrArg (fun g : K[X] ↦ g.coeff 0) hf
  have hp := congrArg (fun g : K[X] ↦ g.coeff 1) hf
  simp only [coeff_add, coeff_X_pow, coeff_C_mul_X, coeff_C] at hq hp
  norm_num at hq hp
  refine ⟨by linear_combination hq, ?_, e0, e1, e2⟩
  rw [eq_div_iff h3]
  linear_combination hp

end IsPrimitiveRoot
