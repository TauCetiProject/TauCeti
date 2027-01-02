/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Associative
import TauCeti.Algebra.Lie.AdjointAction.Basic
import TauCeti.Algebra.Ring.Parity

/-!
# Iterated commutators and divided powers of inner derivations

Let `A` be an associative algebra, bracketed by its commutator. The powers of the adjoint action of
`x` are given by signed sums of products of divided powers of `x`, in two forms.

* Over every commutative ring: let `aₙ` be elements with `n! aₙ = xⁿ`. Then
  `(ad x)ⁿ y = n! ∑_{i + j = n} (-1)ʲ aᵢ y aⱼ`. So a relation of Serre type between divided powers
  implies the relation for iterated commutators, in every characteristic.
* Over `ℚ`, where the divided powers `x⁽ⁿ⁾ = xⁿ / n!` exist:
  `(ad x)⁽ⁿ⁾ y = ∑_{i + j = n} (-1)ʲ x⁽ⁱ⁾ y x⁽ʲ⁾`. This is the first form divided by `n!`.

## Main results

* `TauCeti.LieAlgebra.ad_pow_apply_eq_smul_sum`: the formula for `(ad x)ⁿ y`.
* `TauCeti.LieAlgebra.ad_pow_apply_eq_zero_of_sum_eq_zero`: `(ad x)ⁿ y = 0` if the sum vanishes.
* `TauCeti.LieAlgebra.ad_pow_lie_eq_zero_of_sum_eq_zero`: `(ad x)ⁿ [x, y] = 0` if the sum for
  `n + 1` vanishes, in the form of the higher Serre relations.
* `TauCeti.Associative.dividedPower_ad_apply`: the formula for `(ad x)⁽ⁿ⁾ y` over `ℚ`.
-/

public section

open Finset

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.LieAlgebra

variable {S B : Type*} [CommRing S] [Ring B] [Algebra S B] {x : B} {a : ℕ → B} {n : ℕ}

/-- If `r! aᵣ = xʳ` for every `r ≤ n`, then `(ad x)ⁿ y = n! ∑_{i + j = n} (-1)ʲ aᵢ y aⱼ`. -/
theorem ad_pow_apply_eq_smul_sum (ha : ∀ r ≤ n, r.factorial • a r = x ^ r) (y : B) :
    (LieAlgebra.ad S B x ^ n) y =
      n.factorial • ∑ p ∈ antidiagonal n, (-1 : ℤ) ^ p.2 • (a p.1 * y * a p.2) := by
  rw [ad_pow_apply, Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
  have hneg : (-x) ^ (n - r) = (-1 : ℤ) ^ (n - r) • x ^ (n - r) := by
    rw [neg_pow, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [hneg, ← ha r hrn, ← ha (n - r) (n.sub_le r), ← Nat.choose_mul_factorial_mul_factorial hrn]
  simp only [← natCast_zsmul, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  push_cast
  ring

/-- If `r! aᵣ = xʳ` for every `r ≤ n` and `∑_{r ≤ n} (-1)ʳ aᵣ y a_{n-r} = 0`, then
`(ad x)ⁿ y = 0`. -/
theorem ad_pow_apply_eq_zero_of_sum_eq_zero {y : B} (ha : ∀ r ≤ n, r.factorial • a r = x ^ r)
    (h : ∑ r ∈ range (n + 1), (-1 : ℤ) ^ r • (a r * y * a (n - r)) = 0) :
    (LieAlgebra.ad S B x ^ n) y = 0 := by
  have hsum : ∑ p ∈ antidiagonal n, (-1 : ℤ) ^ p.2 • (a p.1 * y * a p.2) =
      (-1 : ℤ) ^ n • ∑ r ∈ range (n + 1), (-1 : ℤ) ^ r • (a r * y * a (n - r)) := by
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, smul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [smul_smul, ← pow_add, Nat.add_comm n r,
      neg_one_pow_add_eq_sub (Nat.lt_succ_iff.mp (mem_range.mp hr))]
  rw [ad_pow_apply_eq_smul_sum ha, hsum, h, smul_zero, smul_zero]

/-- **The higher Serre relation from its divided-power form.** If `r! aᵣ = xʳ` for every `r ≤ n + 1`
and `∑_{r ≤ n + 1} (-1)ʳ a_{n+1-r} y aᵣ = 0`, then `(ad x)ⁿ [x, y] = 0`. -/
theorem ad_pow_lie_eq_zero_of_sum_eq_zero {y : B}
    (ha : ∀ r ≤ n + 1, r.factorial • a r = x ^ r)
    (h : ∑ r ∈ range (n + 1 + 1), (-1 : S) ^ r • (a (n + 1 - r) * y * a r) = 0) :
    (LieAlgebra.ad S B x ^ n) ⁅x, y⁆ = 0 := by
  have hsum : ∑ p ∈ antidiagonal (n + 1), (-1 : ℤ) ^ p.2 • (a p.1 * y * a p.2) = 0 := by
    rw [← Nat.sum_antidiagonal_swap, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← h]
    refine sum_congr rfl fun r _ => ?_
    rw [← Int.cast_smul_eq_zsmul S, Int.cast_pow, Int.cast_neg, Int.cast_one]
    simp only [Prod.swap_prod_mk]
  rw [← LieAlgebra.ad_apply S, ← mul_apply_eq_comp, ← pow_succ, ad_pow_apply_eq_smul_sum ha,
    hsum, smul_zero]

end TauCeti.LieAlgebra

namespace TauCeti.Associative

variable {A : Type*} [Ring A] [Algebra ℚ A]

/-- **The divided powers of an inner derivation**:
`(ad a)⁽ⁿ⁾ u = ∑_{i + j = n} (-1)ʲ a⁽ⁱ⁾ u a⁽ʲ⁾`. -/
theorem dividedPower_ad_apply (a u : A) (n : ℕ) :
    dividedPower n (LieAlgebra.ad ℚ A a) u =
      ∑ p ∈ antidiagonal n, (-1 : ℤ) ^ p.2 • (dividedPower p.1 a * u * dividedPower p.2 a) := by
  rw [dividedPower_def, LinearMap.smul_apply, LieAlgebra.ad_pow_apply_eq_smul_sum
    (a := (dividedPower · a)) fun r _ ↦ by
      rw [← Nat.cast_smul_eq_nsmul ℚ, factorial_smul_dividedPower_eq_pow],
    ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)]

end TauCeti.Associative
