/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Rat.Lemmas
public import TauCeti.GroupTheory.Divisible.Rat

import Mathlib.Data.Int.Cast.Lemmas
import TauCeti.Data.Rat.NumDenDvd

/-!
# Homomorphisms from `ℚ` attached to compatible systems of roots

A family `z : ℕ+ → G` in a group is a *compatible system of roots* when `z (m * n) ^ m = z n`
for all positive `m` and `n`: each `z (m * n)` is an `m`-th root of `z n`, so that `z n` plays the
role of `1 / n`. Such a family defines a homomorphism `Multiplicative ℚ →* G` sending `k / n` to
`z n ^ k`. It is defined by `q ↦ z q.den ^ q.num`, and compatibility shows that every other
representation `q = k / n` gives the same value, which makes it multiplicative.

This is the construction behind the character of rational exponents
`TauCeti.PrimeToPTateModule.ratChar` of a compatible family of roots of unity.

## Main definitions

* `TauCeti.ratHomOfCompatibleRoots z hz`: the homomorphism `Multiplicative ℚ →* G` sending
  `k / n` to `z n ^ k`, for a compatible system of roots `z`.
* `TauCeti.compatibleRoots G`: the group of compatible systems of roots in a commutative group `G`.
  It is the limit of the copies of `G` indexed by the positive integers, ordered by divisibility,
  along the power maps.
* `TauCeti.ratHomEquivCompatibleRoots G`: the group isomorphism between `Multiplicative ℚ →* G`
  and the compatible systems of roots in `G`.

## Main results

* `TauCeti.ratHomOfCompatibleRoots_ofAdd_eq_zpow`: `ratHomOfCompatibleRoots z hz` sends `q` to
  `z n ^ k` whenever `q = k / n`.
* `TauCeti.ratHomOfCompatibleRoots_ofAdd_intCast_div`: it sends `k / n` to `z n ^ k`.
* `TauCeti.ratHomOfCompatibleRoots_ofAdd_inv_natCast`: it sends `1 / n` to `z n`.
* `TauCeti.eq_ratHomOfCompatibleRoots`: it is the only homomorphism sending `1 / n` to `z n` for
  every `n`.
-/

public section

open Multiplicative

namespace TauCeti

variable {G : Type*} [Group G] (z : ℕ+ → G) (hz : ∀ m n : ℕ+, z (m * n) ^ (m : ℕ) = z n)

include hz in
/-- `z q.den ^ q.num = z n ^ k` whenever `q = k / n`, by compatibility of the roots. -/
private theorem zpow_den_num_eq_zpow (n : ℕ+) {q : ℚ} {k : ℤ} (h : (k : ℚ) = q * (n : ℕ)) :
    z q.pnatDen ^ q.num = z n ^ k := by
  obtain ⟨c, hc⟩ : q.den ∣ (n : ℕ) := Int.natCast_dvd_natCast.mp
    (Rat.den_dvd_of_intCast_eq_mul_intCast q (by rw [h, Int.cast_natCast]))
  have hc0 : 0 < c := Nat.pos_of_mul_pos_left (hc ▸ n.pos)
  have hn : n = c.toPNat hc0 * q.pnatDen :=
    PNat.eq (by rw [PNat.mul_coe, Rat.coe_pnatDen]; exact hc.trans (mul_comm _ _))
  have hk : k = c * q.num := by
    have : (k : ℚ) = c * q.num := by
      rw [h, hc, Nat.cast_mul, ← mul_assoc, Rat.mul_den_eq_num, mul_comm]
    exact_mod_cast this
  rw [hk, hn, zpow_mul, zpow_natCast]
  exact congrArg (· ^ q.num) (hz (c.toPNat hc0) q.pnatDen).symm

/-- The homomorphism `Multiplicative ℚ →* G` attached to a compatible system of roots `z`, that
is `z (m * n) ^ m = z n`: it sends `k / n` to `z n ^ k`
(`TauCeti.ratHomOfCompatibleRoots_ofAdd_eq_zpow`), and is defined by `q ↦ z q.pnatDen ^ q.num`,
with the denominator `q.pnatDen` as an element of `ℕ+` (`TauCeti.ratHomOfCompatibleRoots_ofAdd`). -/
def ratHomOfCompatibleRoots : Multiplicative ℚ →* G where
  toFun q := z q.toAdd.pnatDen ^ q.toAdd.num
  map_one' := by simp
  map_mul' q r := by
    -- Compute all three values at the common level `q.den * r.den`.
    set a := q.toAdd
    set b := r.toAdd
    let N : ℕ+ := a.pnatDen * b.pnatDen
    have ha : ((a.num * b.den : ℤ) : ℚ) = a * (N : ℕ) := by
      push_cast [N, PNat.mul_coe, Rat.coe_pnatDen]
      rw [← mul_assoc, Rat.mul_den_eq_num]
    have hb : ((b.num * a.den : ℤ) : ℚ) = b * (N : ℕ) := by
      push_cast [N, PNat.mul_coe, Rat.coe_pnatDen]
      rw [mul_left_comm, Rat.mul_den_eq_num, mul_comm]
    rw [toAdd_mul, zpow_den_num_eq_zpow z hz N ha, zpow_den_num_eq_zpow z hz N hb,
      zpow_den_num_eq_zpow z hz N (k := a.num * b.den + b.num * a.den)
        (by rw [Int.cast_add, ha, hb, add_mul]), zpow_add]

/-- `ratHomOfCompatibleRoots z hz` sends `q` to `z q.den ^ q.num`, with the denominator as a
positive natural `q.pnatDen`. -/
theorem ratHomOfCompatibleRoots_ofAdd (q : ℚ) :
    ratHomOfCompatibleRoots z hz (ofAdd q) = z q.pnatDen ^ q.num :=
  (rfl)

/-- `ratHomOfCompatibleRoots z hz` sends `q` to `z n ^ k` whenever `q = k / n`. -/
theorem ratHomOfCompatibleRoots_ofAdd_eq_zpow (n : ℕ+) {q : ℚ} {k : ℤ}
    (h : (k : ℚ) = q * (n : ℕ)) : ratHomOfCompatibleRoots z hz (ofAdd q) = z n ^ k :=
  zpow_den_num_eq_zpow z hz n h

/-- `ratHomOfCompatibleRoots z hz` sends `k / n` to `z n ^ k`. -/
@[simp]
theorem ratHomOfCompatibleRoots_ofAdd_intCast_div (n : ℕ+) (k : ℤ) :
    ratHomOfCompatibleRoots z hz (ofAdd ((k : ℚ) / (n : ℕ))) = z n ^ k :=
  ratHomOfCompatibleRoots_ofAdd_eq_zpow z hz n
    (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr n.ne_zero)).symm

/-- `ratHomOfCompatibleRoots z hz` sends `1 / n`, written `n⁻¹` in simp normal form, to `z n`. -/
@[simp]
theorem ratHomOfCompatibleRoots_ofAdd_inv_natCast (n : ℕ+) :
    ratHomOfCompatibleRoots z hz (ofAdd ((n : ℕ) : ℚ)⁻¹) = z n := by
  simpa using ratHomOfCompatibleRoots_ofAdd_intCast_div z hz n 1

/-- `ratHomOfCompatibleRoots z hz` is the only homomorphism `Multiplicative ℚ →* G` sending
`1 / n` to `z n` for every positive `n`. -/
theorem eq_ratHomOfCompatibleRoots {f : Multiplicative ℚ →* G}
    (hf : ∀ n : ℕ+, f (ofAdd ((n : ℕ) : ℚ)⁻¹) = z n) : f = ratHomOfCompatibleRoots z hz := by
  refine MonoidHom.ext fun q ↦ ?_
  -- Write `q = q.num • q.den⁻¹` and use that `f` commutes with integer powers.
  have hq : q = ofAdd (q.toAdd.num • ((q.toAdd.pnatDen : ℕ) : ℚ)⁻¹) := by
    rw [Rat.coe_pnatDen, zsmul_eq_mul, ← div_eq_mul_inv, Rat.num_div_den, ofAdd_toAdd]
  conv_lhs => rw [hq, ofAdd_zsmul, map_zpow]
  exact congrArg (· ^ q.toAdd.num) (hf q.toAdd.pnatDen)

section CommGroup

variable (G : Type*) [CommGroup G]

/-- The group of compatible systems of roots in a commutative group `G`: the families
`z : ℕ+ → G` with `z (m * n) ^ m = z n`, under pointwise multiplication. -/
def compatibleRoots : Subgroup (ℕ+ → G) where
  carrier := {z | ∀ m n : ℕ+, z (m * n) ^ (m : ℕ) = z n}
  one_mem' _ _ := one_pow _
  mul_mem' hz hw m n := by rw [Pi.mul_apply, mul_pow, hz m n, hw m n, Pi.mul_apply]
  inv_mem' hz m n := by rw [Pi.inv_apply, inv_pow, hz m n, Pi.inv_apply]

variable {G}

/-- Membership in `compatibleRoots G` is the compatibility of the roots. -/
@[simp]
theorem mem_compatibleRoots {z : ℕ+ → G} :
    z ∈ compatibleRoots G ↔ ∀ m n : ℕ+, z (m * n) ^ (m : ℕ) = z n :=
  Iff.rfl

variable (G) in
/-- Homomorphisms from `ℚ` to a commutative group `G` are the compatible systems of roots in `G`:
`f` corresponds to the family of the `f (1 / n)`. -/
def ratHomEquivCompatibleRoots : (Multiplicative ℚ →* G) ≃* compatibleRoots G where
  toFun f := ⟨fun n ↦ f (ofAdd ((n : ℕ) : ℚ)⁻¹), fun m n ↦ by
    rw [← map_pow, ← ofAdd_nsmul, PNat.mul_coe, Nat.cast_mul, nsmul_eq_mul, mul_inv,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr m.ne_zero)]⟩
  invFun z := ratHomOfCompatibleRoots z.val (mem_compatibleRoots.mp z.property)
  left_inv f := (eq_ratHomOfCompatibleRoots _ _ fun _ ↦ rfl).symm
  right_inv z := Subtype.ext <| funext fun n ↦
    ratHomOfCompatibleRoots_ofAdd_inv_natCast z.val _ n
  map_mul' _ _ := rfl

/-- The system of roots of `f : Multiplicative ℚ →* G` consists of the values `f (1 / n)`. -/
@[simp]
theorem coe_ratHomEquivCompatibleRoots_apply (f : Multiplicative ℚ →* G) (n : ℕ+) :
    (ratHomEquivCompatibleRoots G f : ℕ+ → G) n = f (ofAdd ((n : ℕ) : ℚ)⁻¹) :=
  (rfl)

/-- The homomorphism of a compatible system of roots is `ratHomOfCompatibleRoots`. -/
@[simp]
theorem ratHomEquivCompatibleRoots_symm_apply (z : compatibleRoots G) :
    (ratHomEquivCompatibleRoots G).symm z =
      ratHomOfCompatibleRoots z.val (mem_compatibleRoots.mp z.property) :=
  (rfl)

end CommGroup

namespace compatibleRoots

/-- In a divisible commutative group any value can be prescribed at any single level
of a compatible system of roots. -/
theorem surjective_eval {H : Type*} [CommGroup H] [IsRootableBy H ℕ] (n : ℕ+) :
    Function.Surjective fun s : compatibleRoots H ↦ s.val n := by
  intro x
  obtain ⟨f, hf⟩ := exists_monoidHom_rat_apply_ofAdd_one x
  refine ⟨ratHomEquivCompatibleRoots H (f ^ (n : ℕ)), ?_⟩
  simp only [coe_ratHomEquivCompatibleRoots_apply, pow_apply,
    MonoidHom.apply_inv_natCast_pow f n.ne_zero, hf]

/-- Each coordinate is a root of the first coordinate. -/
@[simp]
theorem val_pow_eq_val_one {G : Type*} [CommGroup G] (s : compatibleRoots G) (n : ℕ+) :
    s.val n ^ (n : ℕ) = s.val 1 := by
  simpa using mem_compatibleRoots.mp s.property n 1

variable {M : Type*} [CommMonoid M]

/-- Refining a denominator by a factor of `m` gives an `m`-th root of the original value. -/
@[simp]
theorem coe_val_mul_pow_eq_val (s : compatibleRoots Mˣ) (m n : ℕ+) :
    (s.val (m * n) : M) ^ (m : ℕ) = (s.val n : M) := by
  rw [← Units.val_pow_eq_pow_val, (mem_compatibleRoots.mp s.property) m n]

/-- Each coordinate is a root of the first coordinate. -/
@[simp]
theorem coe_val_pow_eq_val_one (s : compatibleRoots Mˣ) (n : ℕ+) :
    (s.val n : M) ^ (n : ℕ) = (s.val 1 : M) := by
  rw [← Units.val_pow_eq_pow_val, val_pow_eq_val_one]

end compatibleRoots

end TauCeti
