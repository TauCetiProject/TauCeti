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
* `ZMod.prod_erase_zero_val_eq_prod_range`, `ZMod.sum_erase_zero_val_eq_sum_range`: the same over
  the nonzero residues modulo `n + 1`, indexed by `k ∈ range n` as `f (k + 1)`.
* `ZMod.prod_val_sub_eq_prod_range`, `ZMod.sum_val_sub_eq_sum_range`: the same for the
  representatives of a shift `x - c`.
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

/-- **Multiplying over the nonzero representatives.** A function of the least nonnegative
representative multiplied over the nonzero residues modulo `n + 1` is its product over
`1, ..., n`. -/
@[to_additive /-- **Summing over the nonzero representatives.** A function of the least
nonnegative representative summed over the nonzero residues modulo `n + 1` is its sum over
`1, ..., n`. -/]
theorem prod_erase_zero_val_eq_prod_range {n : ℕ} {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ x ∈ (Finset.univ : Finset (ZMod (n + 1))).erase 0, f x.val =
      ∏ k ∈ Finset.range n, f (k + 1) := by
  refine Finset.prod_bij (fun x _ ↦ x.val - 1) ?_ ?_ ?_ ?_
  · intro x hx
    have hx0 : x.val ≠ 0 := mt (ZMod.val_eq_zero _).mp (Finset.mem_erase.mp hx).1
    have hlt : x.val < n + 1 := x.val_lt
    exact Finset.mem_range.mpr (by omega)
  · intro x hx y hy hxy
    have hx0 : x.val ≠ 0 := mt (ZMod.val_eq_zero _).mp (Finset.mem_erase.mp hx).1
    have hy0 : y.val ≠ 0 := mt (ZMod.val_eq_zero _).mp (Finset.mem_erase.mp hy).1
    exact ZMod.val_injective (n + 1) (by omega)
  · intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    refine ⟨((k + 1 : ℕ) : ZMod (n + 1)), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
    · intro h0
      have := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at this
      omega
    · rw [ZMod.val_natCast_of_lt (by omega)]; omega
  · intro x hx
    have hx0 : x.val ≠ 0 := mt (ZMod.val_eq_zero _).mp (Finset.mem_erase.mp hx).1
    exact congrArg f (by omega)

/-- **Multiplying over shifted representatives.** For `n > 0`, a function of the representative
of `x - c` multiplied over the residues modulo `n` is its product over `range n`. -/
@[to_additive /-- **Summing over shifted representatives.** For `n > 0`, a function of the
representative of `x - c` summed over the residues modulo `n` is its sum over `range n`. -/]
theorem prod_val_sub_eq_prod_range {n : ℕ} {M : Type*} [CommMonoid M] [NeZero n] (f : ℕ → M)
    (c : ZMod n) : ∏ x : ZMod n, f (x - c).val = ∏ i ∈ Finset.range n, f i := by
  simpa only [Equiv.subRight_apply] using
    ((Equiv.subRight c).prod_comp fun x ↦ f x.val).trans (prod_val_eq_prod_range f)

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
