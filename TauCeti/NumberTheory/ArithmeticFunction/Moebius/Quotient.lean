/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Möbius quotients of a sequence

For a sequence `c` with values in a commutative group with zero, such as a field, the Möbius
quotient is `mobiusQuotient c n = ∏ d ∣ n, c d ^ μ (n / d)`. It is the multiplicative analogue of
Möbius inversion: if every term of positive index is nonzero, multiplying the Möbius quotients over
the divisors of `n` recovers `c n`. At a prime `p` it is `c p / c 1`.

## Main definitions

* `TauCeti.mobiusQuotient`: the Möbius quotient of a sequence.

## Main results

* `TauCeti.prod_divisors_mobiusQuotient`: Möbius inversion.
* `TauCeti.eq_mobiusQuotient_of_prod_divisors_eq`: uniqueness of the Möbius quotient.
* `TauCeti.map_mobiusQuotient`: compatibility with homomorphisms.

## References

* M. Stoll, *Galois groups over ℚ of some iterated polynomials*, Arch. Math. (Basel) 59 (1992),
  239–244, Introduction.
-/

public section

open scoped ArithmeticFunction.Moebius

namespace TauCeti

variable {F : Type*} [CommGroupWithZero F]

/-- The **Möbius quotient** `∏ d ∣ n, c d ^ μ (n / d)` of a sequence `c`. At `n = 0` it is the
empty product `1`, and inversion of zero is `0` by convention. -/
def mobiusQuotient (c : ℕ → F) (n : ℕ) : F :=
  ∏ d ∈ n.divisors, c d ^ μ (n / d)

/-- The defining product of the Möbius quotient. -/
theorem mobiusQuotient_def (c : ℕ → F) (n : ℕ) :
    mobiusQuotient c n = ∏ d ∈ n.divisors, c d ^ μ (n / d) := (rfl)

/-- The Möbius quotient written over the divisor antidiagonal. -/
theorem mobiusQuotient_eq_prod_divisorsAntidiagonal (c : ℕ → F) (n : ℕ) :
    mobiusQuotient c n = ∏ d ∈ n.divisorsAntidiagonal, c d.2 ^ μ d.1 := by
  rw [mobiusQuotient_def, Nat.prod_divisorsAntidiagonal' (fun i j ↦ c j ^ μ i)]

/-- The Möbius quotient at `1` is the first term. -/
@[simp]
theorem mobiusQuotient_one (c : ℕ → F) : mobiusQuotient c 1 = c 1 := by
  simp [mobiusQuotient_def]

/-- The Möbius quotient at a prime `p` is `c p / c 1`. -/
theorem mobiusQuotient_prime (c : ℕ → F) {p : ℕ} (hp : p.Prime) :
    mobiusQuotient c p = c p / c 1 := by
  rw [mobiusQuotient_def, hp.divisors, Finset.prod_pair hp.ne_one.symm]
  simp [Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp, div_eq_mul_inv, mul_comm]

/-- Möbius quotients of a sequence that does not vanish at positive indices do not vanish. -/
theorem mobiusQuotient_ne_zero {c : ℕ → F} {n : ℕ} (hc : ∀ k, 0 < k → c k ≠ 0) :
    mobiusQuotient c n ≠ 0 := by
  rw [mobiusQuotient_def]
  exact Finset.prod_ne_zero_iff.2 fun d hd ↦
    zpow_ne_zero _ (hc d (Nat.pos_of_mem_divisors hd))

/-- **Möbius inversion for divisor products.** If `c` does not vanish at positive indices, then
`c n` is the product of its Möbius quotients over the divisors of `n`. -/
theorem prod_divisors_mobiusQuotient {c : ℕ → F} (hc : ∀ k, 0 < k → c k ≠ 0) {n : ℕ}
    (hn : 0 < n) : ∏ d ∈ n.divisors, mobiusQuotient c d = c n := by
  refine ((ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero
    (f := mobiusQuotient c) (g := c)
    (fun _ _ ↦ mobiusQuotient_ne_zero hc) hc).2 ?_) n hn
  intro k _
  exact (mobiusQuotient_eq_prod_divisorsAntidiagonal c k).symm

/-- **Uniqueness of Möbius quotients.** If the products of `b` over the divisors of each positive
index recover a sequence `c` that does not vanish at positive indices, then `b n` is the Möbius
quotient of `c` at every positive index `n`. -/
theorem eq_mobiusQuotient_of_prod_divisors_eq {b c : ℕ → F}
    (hc : ∀ k, 0 < k → c k ≠ 0) (hb : ∀ k, 0 < k → ∏ d ∈ k.divisors, b d = c k)
    {n : ℕ} (hn : 0 < n) : b n = mobiusQuotient c n := by
  have hb0 : ∀ k, 0 < k → b k ≠ 0 := fun k hk h ↦ hc k hk (by
    rw [← hb k hk]
    exact Finset.prod_eq_zero (Nat.mem_divisors_self k hk.ne') h)
  rw [mobiusQuotient_eq_prod_divisorsAntidiagonal]
  exact ((ArithmeticFunction.prod_eq_iff_prod_pow_moebius_eq_of_ne_zero hb0 hc).1 hb n hn).symm

/-- Homomorphisms of commutative groups with zero commute with taking Möbius quotients, in
particular field homomorphisms. -/
theorem map_mobiusQuotient {K : Type*} [CommGroupWithZero K] {H : Type*} [FunLike H F K]
    [MonoidWithZeroHomClass H F K] (φ : H) (c : ℕ → F) (n : ℕ) :
    φ (mobiusQuotient c n) = mobiusQuotient (fun k ↦ φ (c k)) n := by
  simp only [mobiusQuotient_def, map_prod, map_zpow₀]

end TauCeti
