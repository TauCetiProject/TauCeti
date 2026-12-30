/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.NeZero

/-!
# Finite products in monoids with zero

In a nontrivial commutative monoid with zero without zero divisors, a finite product of nonzero
factors is nonzero (`Finset.prod_ne_zero_iff`). This file records that fact as a `NeZero`
instance, the product counterpart of Mathlib's `NeZero.mul` and `NeZero.pow`, so that for example
`ZMod (∏ i, q i)` is known to be finite as soon as every modulus `q i` is.

Conversely, a product of powers of `0` vanishes as soon as one exponent is nonzero.

In any commutative monoid with zero, a nonzero product of powers `∏ i ∈ s, f i ^ d i` involves no
vanishing base: its exponent at `i` is zero whenever `f i = 0`.

## Main results

* `NeZero.finsetProd`: `NeZero (∏ i ∈ s, f i)` whenever `NeZero (f i)` for every `i`.
* `Finset.prod_range_div₀`: the telescoping product `∏ i < n, f (i + 1) / f i = f n / f 0` for
  nonzero factors.
* `Finset.prod_zero_pow_eq_zero_of_ne_zero`: `∏ i, 0 ^ ν i = 0` for a nonzero multi-index `ν`.
* `Finset.eq_zero_of_prod_pow_ne_zero`: if `∏ i ∈ s, f i ^ d i ≠ 0` and `f i = 0`, then `d i = 0`.
-/

public section

namespace NeZero

/-- A finite product of nonzero factors in a nontrivial commutative monoid with zero without zero
divisors is nonzero. -/
instance finsetProd {ι M₀ : Type*} [CommMonoidWithZero M₀] [Nontrivial M₀] [NoZeroDivisors M₀]
    {f : ι → M₀} [∀ i, NeZero (f i)] {s : Finset ι} : NeZero (∏ i ∈ s, f i) :=
  ⟨Finset.prod_ne_zero_iff.2 fun i _ ↦ NeZero.ne (f i)⟩

end NeZero

namespace Finset

/-- **Telescoping product** in a commutative group with zero: if `f` does not vanish on `0, …, n`,
then `∏ i < n, f (i + 1) / f i = f n / f 0`. This is `Finset.prod_range_div` for values in a group
with zero. -/
theorem prod_range_div₀ {G₀ : Type*} [CommGroupWithZero G₀] {f : ℕ → G₀} {n : ℕ}
    (hf : ∀ i ≤ n, f i ≠ 0) : ∏ i ∈ range n, f (i + 1) / f i = f n / f 0 := by
  induction n with
  | zero => simp [hf 0 le_rfl]
  | succ n ih =>
    rw [prod_range_succ, ih fun i hi ↦ hf i (by lia), mul_comm, div_mul_div_cancel₀ (hf n (by lia))]

/-- A product of powers of `0` over a finite type vanishes when the family of exponents `ν` is not
identically zero. -/
@[simp]
theorem prod_zero_pow_eq_zero_of_ne_zero {ι M₀ : Type*} [Fintype ι] [CommMonoidWithZero M₀]
    {ν : ι → ℕ} (hν : ν ≠ 0) : ∏ i, (0 : M₀) ^ ν i = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hν
  exact prod_eq_zero (mem_univ i) (zero_pow hi)

/-- A nonzero finite product of powers has exponent zero at every vanishing base. -/
theorem eq_zero_of_prod_pow_ne_zero {ι M₀ : Type*} [CommMonoidWithZero M₀] {s : Finset ι}
    {f : ι → M₀} {d : ι → ℕ} (h : ∏ i ∈ s, f i ^ d i ≠ 0) {i : ι} (hi : i ∈ s) (hf : f i = 0) :
    d i = 0 := by
  by_contra hd
  exact h (prod_eq_zero hi (by rw [hf, zero_pow hd]))

end Finset
