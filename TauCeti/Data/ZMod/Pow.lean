/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic

/-!
# Powers indexed by residues

If `x ^ n = 1` in a monoid, then the power `x ^ a.val` of `x` at the canonical representative of
a residue `a : ZMod n` is multiplicative in `a`. At `n = 2` and `x = -1` this is the sign
`(-1) ^ a.val` of a residue modulo two. A product of residues gives the iterated power. The residue
of a natural number `c` gives the power `x ^ c`, and when `x` has order exactly `n ≠ 0`,
distinct residues give distinct powers. Negating a residue inverts the power.

## Main results

* `TauCeti.pow_val_add`: `x ^ (a + b).val = x ^ a.val * x ^ b.val` when `x ^ n = 1`.
* `TauCeti.pow_val_mul`: `x ^ (a * b).val = (x ^ a.val) ^ b.val` when `x ^ n = 1`.
* `TauCeti.pow_val_injective`: `a ↦ x ^ a.val` is injective on `ZMod n` when `x` has order
  `n ≠ 0`.
* `TauCeti.pow_val_ne_one`: `x ^ a.val ≠ 1` when `x` has order `n ≠ 0` and `a ≠ 0`.
* `TauCeti.pow_val_natCast`: `x ^ (c : ZMod n).val = x ^ c` when `x ^ n = 1`, with the additive
  form `TauCeti.val_natCast_nsmul`.
* `TauCeti.pow_val_neg`: `x ^ (-a).val = (x ^ a.val)⁻¹` when `x ^ n = 1` and `n ≠ 0`.
* `TauCeti.pow_val_neg_eq_pow_val_pow`: `x ^ (-a).val = (x ^ a.val) ^ k` when `x ^ n = 1` and
  `k ≡ -1 (mod n)`, in any monoid.
* `TauCeti.pow_mul_val_inv`: `x ^ (k * (k⁻¹ : ZMod n).val) = x` when `x ^ n = 1` and `k` is prime
  to `n`.
-/

public section

namespace TauCeti

/-- **A power indexed by a residue is multiplicative in the residue:** if `x ^ n = 1`, then
`x ^ (a + b).val = x ^ a.val * x ^ b.val` for `a b : ZMod n`. -/
theorem pow_val_add {M : Type*} [Monoid M] {n : ℕ} [NeZero n] {x : M} (hx : x ^ n = 1)
    (a b : ZMod n) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  rw [ZMod.val_add, ← pow_eq_pow_mod _ hx, pow_add]

/-- **A power at a product of residues is an iterated power:** if `x ^ n = 1`, then
`x ^ (a * b).val = (x ^ a.val) ^ b.val` for `a b : ZMod n`. -/
theorem pow_val_mul {M : Type*} [Monoid M] {n : ℕ} {x : M} (hx : x ^ n = 1)
    (a b : ZMod n) : x ^ (a * b).val = (x ^ a.val) ^ b.val := by
  rw [ZMod.val_mul, ← pow_eq_pow_mod _ hx, pow_mul]

/-- If `x` has order `n ≠ 0`, then distinct residues `a : ZMod n` give distinct powers
`x ^ a.val`. -/
theorem pow_val_injective {M : Type*} [Monoid M] {n : ℕ} [NeZero n] {x : M}
    (hx : orderOf x = n) : Function.Injective fun a : ZMod n => x ^ a.val :=
  fun a b h => ZMod.val_injective _ <|
    pow_injOn_Iio_orderOf (hx ▸ ZMod.val_lt a) (hx ▸ ZMod.val_lt b) h

/-- If `x` has order `n ≠ 0`, then `x ^ a.val ≠ 1` for every nonzero residue `a : ZMod n`. -/
theorem pow_val_ne_one {M : Type*} [Monoid M] {n : ℕ} [NeZero n] {x : M} (hx : orderOf x = n)
    {a : ZMod n} (ha : a ≠ 0) : x ^ a.val ≠ 1 := by
  simpa using (pow_val_injective hx).ne ha

/-- If `x ^ n = 1`, then the power of `x` at the residue of a natural number `c` is `x ^ c`. -/
@[to_additive val_natCast_nsmul /-- If `n • x = 0`, then the multiple of `x` at the residue of a
natural number `c` is `c • x`. -/]
theorem pow_val_natCast {M : Type*} [Monoid M] {n : ℕ} {x : M} (hx : x ^ n = 1) (c : ℕ) :
    x ^ (c : ZMod n).val = x ^ c := by
  rw [ZMod.val_natCast, ← pow_eq_pow_mod _ hx]

/-- If `x ^ n = 1`, then the power of `x` at the residue `1` is `x`. -/
theorem pow_val_one {M : Type*} [Monoid M] {n : ℕ} {x : M} (hx : x ^ n = 1) :
    x ^ (1 : ZMod n).val = x := by
  simpa using pow_val_natCast hx 1

/-- If `x ^ n = 1` with `n ≠ 0`, then the power of `x` at the negative of a residue `a` is the
inverse of the power at `a`. -/
theorem pow_val_neg {G : Type*} [DivisionMonoid G] {n : ℕ} [NeZero n] {x : G}
    (hx : x ^ n = 1) (a : ZMod n) : x ^ (-a).val = (x ^ a.val)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_val_add hx, neg_add_cancel, ZMod.val_zero, pow_zero]

/-- If `x ^ n = 1` and `k ≡ -1 (mod n)`, then the power of `x` at the negative of a residue `a` is
the `k`-th power of the power at `a`. Unlike `TauCeti.pow_val_neg`, this needs no inverses. -/
theorem pow_val_neg_eq_pow_val_pow {M : Type*} [Monoid M] {n k : ℕ} {x : M} (hx : x ^ n = 1)
    (hk : (k : ZMod n) = -1) (a : ZMod n) : x ^ (-a).val = (x ^ a.val) ^ k := by
  have hxa : (x ^ a.val) ^ n = 1 := by rw [pow_right_comm, hx, one_pow]
  rw [← mul_neg_one, ← hk, pow_val_mul hx, pow_val_natCast hxa]

/-- If `x ^ n = 1` and `k` is prime to `n`, then raising `x` to the power `k` and then to the
representative of the inverse of `k` modulo `n` gives back `x`. -/
theorem pow_mul_val_inv {M : Type*} [Monoid M] {n k : ℕ} {x : M} (hx : x ^ n = 1)
    (hk : k.Coprime n) : x ^ (k * (k⁻¹ : ZMod n).val) = x := by
  rw [← pow_val_natCast hx, Nat.cast_mul, ZMod.mul_val_inv hk, pow_val_one hx]

end TauCeti
