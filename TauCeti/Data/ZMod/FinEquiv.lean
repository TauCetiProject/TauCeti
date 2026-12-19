/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic

/-!
# Applying `ZMod.finEquiv`

Mathlib defines `ZMod.finEquiv : Fin n ≃+* ZMod n` for `[NeZero n]` and states nothing about
applying it. This file states the two evaluation rules as `@[simp]` lemmas, so that an argument
indexed by `Fin n` rewrites into `ZMod n` arithmetic instead of being unfolded at each use.
Through `ZMod.finEquiv`, for `n > 0`, a sum or product over the residues modulo `n` of a
function of the least nonnegative representative is a sum or product over `range n`.

## Main results

* `ZMod.finEquiv_apply`: `ZMod.finEquiv n j` is the natural cast of `j.val`.
* `ZMod.finEquiv_symm_apply_val`: the canonical `Fin n` representative
  `(ZMod.finEquiv n).symm z` of `z : ZMod n` has natural value `z.val`.
* `ZMod.prod_val_eq_prod_range`, `ZMod.sum_val_eq_sum_range`: multiplying or summing a function
  of the representatives over `range n`.
* `ZMod.prod_val_sub_eq_prod_range`, `ZMod.sum_val_sub_eq_sum_range`: the same for the
  representatives of a shift `x - c`.
* `ZMod.prod_eq_mul_last`, `ZMod.sum_eq_add_last`: splitting off the last term `n - 1` of a
  product or sum over `ZMod n`.
* `TauCeti.mulModEquiv`: multiplication by `d` modulo `p` as a permutation of `Fin p`, for `d`
  coprime to `p`, with its evaluation rule `TauCeti.mulModEquiv_apply_val`. These take a modulus
  rather than a `ZMod` value, so they are not dot notation on `ZMod` and live in `TauCeti`.
-/

public section

namespace ZMod

open Fin.CommRing in
/-- **Applying `ZMod.finEquiv` is the natural cast.** `ZMod.finEquiv n j` is the image of `j.val`
under `Nat.cast`.

Mathlib defines `finEquiv` and states no evaluation rule for it in either direction, so this is
the lemma a `Fin n`-indexed statement rewrites through to reach `ZMod n`. -/
@[simp]
lemma finEquiv_apply {n : ℕ} [NeZero n] (j : Fin n) :
    (ZMod.finEquiv n) j = ((j : ℕ) : ZMod n) := by
  -- Through stated lemmas rather than defeq: `map_natCast` moves the cast of `j.val` back across
  -- the ring hom, and `Fin.cast_val_eq_self` recognises it as `j`. So the proof does not depend
  -- on `finEquiv` being defined by cases on `n`. `Fin.instCommRing` is scoped
  -- (`Mathlib/Data/ZMod/Defs.lean`), hence the `open Fin.CommRing in` above.
  rw [← map_natCast (ZMod.finEquiv n), Fin.cast_val_eq_self]

/-- **The canonical `Fin n` representative of `z : ZMod n` has natural value `z.val`.** The
representative is `(ZMod.finEquiv n).symm z`. This is the companion of `finEquiv_apply`, and the
form needed to index by `Fin n` an element obtained by solving in `ZMod n`. -/
@[simp]
lemma finEquiv_symm_apply_val {n : ℕ} [NeZero n] (z : ZMod n) :
    (((ZMod.finEquiv n).symm z : Fin n) : ℕ) = z.val := by
  -- Through the stated rules rather than the `ZMod (k+1) = Fin (k+1)` reduction: the
  -- representative is below `n`, so it is the `val` of its own cast, which `finEquiv_apply`
  -- identifies with `finEquiv` applied to it, that is with `z`.
  rw [← ZMod.val_natCast_of_lt ((ZMod.finEquiv n).symm z).isLt, ← finEquiv_apply,
    RingEquiv.apply_symm_apply]

/-- **Multiplying over the representatives.** For `n > 0`, a function of the least nonnegative
representative multiplied over the residues modulo `n` is its product over `range n`. -/
@[to_additive /-- **Summing over the representatives.** For `n > 0`, a function of the least
nonnegative representative summed over the residues modulo `n` is its sum over `range n`. -/]
theorem prod_val_eq_prod_range {n : ℕ} {M : Type*} [CommMonoid M] [NeZero n] (f : ℕ → M) :
    ∏ x : ZMod n, f x.val = ∏ i ∈ Finset.range n, f i := by
  rw [Finset.prod_range, ← (finEquiv n).symm.toEquiv.prod_comp]
  simp

/-- **Multiplying over shifted representatives.** For `n > 0`, a function of the representative
of `x - c` multiplied over the residues modulo `n` is its product over `range n`. -/
@[to_additive /-- **Summing over shifted representatives.** For `n > 0`, a function of the
representative of `x - c` summed over the residues modulo `n` is its sum over `range n`. -/]
theorem prod_val_sub_eq_prod_range {n : ℕ} {M : Type*} [CommMonoid M] [NeZero n] (f : ℕ → M)
    (c : ZMod n) : ∏ x : ZMod n, f (x - c).val = ∏ i ∈ Finset.range n, f i := by
  simpa only [Equiv.subRight_apply] using
    ((Equiv.subRight c).prod_comp fun x ↦ f x.val).trans (prod_val_eq_prod_range f)

/-- **Splitting off the last term of a `ZMod n` product.** For `n > 0`, a product over `ZMod n`
splits as the product over the first `n - 1` residues `0, …, n - 2` times the last residue
`n - 1`. -/
@[to_additive /-- **Splitting off the last term of a `ZMod n` sum.** For `n > 0`, a sum over
`ZMod n` splits as the sum over the first `n - 1` residues `0, …, n - 2` plus the last residue
`n - 1`. -/]
theorem prod_eq_mul_last {n : ℕ} {M : Type*} [CommMonoid M] [NeZero n] (f : ZMod n → M) :
    ∏ i : ZMod n, f i =
      (∏ k : Fin (n - 1), f (k.val : ZMod n)) * f ((n - 1 : ℕ) : ZMod n) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    rw [← Equiv.prod_comp (ZMod.finEquiv (m + 1)).toEquiv f, Fin.prod_univ_castSucc]
    simp [finEquiv_apply]

/-- A cyclic sequence over a linearly ordered commutative ring with zero
sum of squared successive differences is constant. -/
theorem eq_at_zero_of_sum_cycle_sq_eq_zero {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {n : ℕ} [NeZero n] {c : ZMod n → R}
    (hq : ∑ i : ZMod n, (c i - c (i + 1)) ^ 2 = 0) (i : ZMod n) : c i = c 0 := by
  have hstep : ∀ i : ZMod n, c i = c (i + 1) := fun i ↦ sub_eq_zero.mp <| sq_eq_zero_iff.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).mp hq i (Finset.mem_univ i)
  have hconst : ∀ k : ℕ, c k = c 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => simpa [Nat.cast_add, Nat.cast_one] using (hstep k).symm.trans ih
  simpa only [ZMod.natCast_zmod_val] using hconst i.val

end ZMod

namespace TauCeti

/-- **Multiplication by a unit permutes the residues**: for `d` coprime to `p`, the map
`b ↦ d b mod p` is a permutation of `Fin p`. It is multiplication by the unit
`ZMod.unitOfCoprime d hdp` of `ZMod p`, read through `ZMod.finEquiv`. -/
noncomputable def mulModEquiv (p : ℕ) {d : ℕ} [NeZero p] (hdp : Nat.Coprime d p) :
    Fin p ≃ Fin p :=
  (ZMod.finEquiv p).toEquiv.trans <|
    (Units.mulLeft (ZMod.unitOfCoprime d hdp)).trans (ZMod.finEquiv p).toEquiv.symm

/-- **The value of `TauCeti.mulModEquiv`**: it sends `b` to the residue `d b mod p`. -/
@[simp]
lemma mulModEquiv_apply_val (p : ℕ) {d : ℕ} [NeZero p] (hdp : Nat.Coprime d p) (b : Fin p) :
    (mulModEquiv p hdp b : ℕ) = d * (b : ℕ) % p := by
  simp [mulModEquiv, ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ZMod.val_natCast]

end TauCeti
