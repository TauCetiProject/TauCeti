/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.Nilpotent

/-!
# Residues modulo two and modulo powers of two

A residue modulo two is `0` or `1`, so its canonical representative `ZMod.val` is the indicator
of being nonzero. This is the identity behind the counting arguments that read a `ℕ`-valued
weight off a `ZMod 2`-valued vector: summing the representatives of the coordinates counts the
nonzero ones.

Since `2` is nilpotent in `ℤ/2^n` (`ZMod.isNilpotent_natCast_self_pow`), the units of
`ℤ/2^{k+1}` are exactly the odd elements: an even element plus a unit is a unit, and an even
element is never a unit. These are the cases `p = 2` of `ZMod.isUnit_natCast_mul_add` and
`ZMod.not_isUnit_natCast_mul`, stated with the numeral `2`.

The cyclic group of order two, written multiplicatively as `C₂ = Multiplicative (ZMod 2)`, has
exactly the two elements `1` and `σ = Multiplicative.ofAdd 1`, so a sum over `C₂` has two terms,
and an isomorphism onto `C₂` is unique, since it must send every non-identity element to `σ`.

## Main results

* `ZMod.natCast_gcd_two`: `gcd(2, n)` and `n` agree modulo two.
* `ZMod.eq_zero_or_eq_one`: every element of `ZMod 2` is `0` or `1`.
* `ZMod.ne_zero_iff_eq_one`: a residue in `ZMod 2` is nonzero if and only if it equals `1`.
* `ZMod.add_one_eq_iff_ne`: two residues in `ZMod 2` differ if and only if `a + 1 = b`.
* `ZMod.eq_iff_eq_zero_iff`: two residues in `ZMod 2` are equal if both or neither are `0`.
* `ZMod.val_eq_ite_mod_two`: `a.val = if a ≠ 0 then 1 else 0` for `a : ZMod 2`.
* `ZMod.sum_univ_two`: a sum over `ZMod 2` is the sum of the values at `0` and at `1`.
* `ZMod.isUnit_two_iff`: `2` is a unit modulo `n` exactly when `n` is odd.
* `ZMod.isUnit_two_mul_add`: `2c + u` is a unit in `ℤ/2^n` when `u` is.
* `ZMod.not_isUnit_two_mul`: `2c` is not a unit in `ℤ/2^{k+1}`.
* `ZMod.cast_units_eq_one_of_two_dvd`: a unit modulo an even `n` reduces to `1` modulo two.
* `ZMod.cast_mul_eq_cast_right_of_two_dvd_of_isUnit`: multiplying by a unit does not change the
  parity of a residue modulo an even number.
* `ZMod.even_intCast_iff`, `ZMod.even_natCast_iff`, `ZMod.not_even_one`: modulo an even number,
  the cast of an integer or natural number is even exactly when the number is, and `1` is not
  even.
* `ZMod.eq_two_mul_or_eq_two_mul_add_one`: every element of `ℤ/n` is even or odd.
* `ZMod.even_val_add_one_of_odd_val`: for even `n`, the successor of a residue with odd value
  has even value.
* `ZMod.even_val_add_one_iff`: for even `n`, taking a successor reverses the parity of `val`.
* `ZMod.two_mul_eq_zero_iff`: in `ℤ/2n` the solutions of `2c = 0` are `0` and `n`.
* `Multiplicative.eq_one_or_eq_ofAdd_one`: every element of `C₂` is `1` or `σ`.
* `AddMonoidHom.exists_eq_one_of_ne_zero`: a nonzero sign character `G →+ ZMod 2` takes the
  value `1` somewhere.
* `AddMonoidHom.add_self_mem_ker_zmod_two`: twice any element lies in the kernel of a sign
  character.
* `MulEquiv.apply_eq_ofAdd_one_of_ne_one`: an isomorphism onto `C₂` sends every non-identity
  element to `σ`, so there is at most one such isomorphism.
* `TauCeti.one_ne_ofAdd_one`, `TauCeti.ofAdd_one_mul_ofAdd_one`: the generator `σ` is not the
  identity and squares to the identity.
* `TauCeti.sum_cyclicTwo`: a sum over `C₂` is the sum of the values at `1` and at `σ`.
* `TauCeti.boolEquivZModTwo`: the bijection `Bool ≃ ZMod 2` that sends `b` to `b.toNat`, with
  `TauCeti.boolEquivZModTwo_apply` and `TauCeti.boolEquivZModTwo_symm_apply`.
-/

public section

namespace ZMod

/-- `gcd(2, n)` and `n` have the same parity. -/
theorem natCast_gcd_two (n : ℕ) : ((Nat.gcd 2 n : ℕ) : ZMod 2) = n := by
  rw [Nat.gcd_rec, ← ZMod.natCast_mod n 2]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> rw [h] <;> decide

/-- Every residue modulo two is `0` or `1`. -/
theorem eq_zero_or_eq_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- A residue modulo two is nonzero if and only if it equals `1`. -/
theorem ne_zero_iff_eq_one {a : ZMod 2} : a ≠ 0 ↔ a = 1 := by
  rcases a.eq_zero_or_eq_one with rfl | rfl <;> decide

/-- Two residues modulo two differ if and only if the second is the first plus `1`. -/
theorem add_one_eq_iff_ne {a b : ZMod 2} : a + 1 = b ↔ a ≠ b := by
  revert a b
  decide

/-- Two residues modulo two are equal if and only if both or neither are `0`. This is
`Fin.eq_iff_eq_zero_iff` for `ZMod 2`, which is `Fin 2` only after unfolding. -/
theorem eq_iff_eq_zero_iff {a b : ZMod 2} : a = b ↔ (a = 0 ↔ b = 0) := by
  revert a b
  decide

/-- **The representative of a residue modulo two is the indicator of being nonzero.** -/
theorem val_eq_ite_mod_two (a : ZMod 2) : a.val = if a ≠ 0 then 1 else 0 := by
  revert a
  decide

/-- A sum over `ZMod 2` is the sum of the values at `0` and at `1`. -/
theorem sum_univ_two {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ a : ZMod 2, f a = f 0 + f 1 :=
  Fintype.sum_eq_add 0 1 (by decide) fun a ha ↦ by
    rcases a.eq_zero_or_eq_one with rfl | rfl <;> simp at ha

variable {n : ℕ}

/-- `2` is a unit modulo `n` exactly when `n` is odd; for `n = 0` neither holds. -/
theorem isUnit_two_iff : IsUnit (2 : ZMod n) ↔ Odd n := by
  simpa using isUnit_iff_coprime 2 n

/-- An even element plus a unit is a unit in `ℤ/2^n`. -/
theorem isUnit_two_mul_add {c u : ZMod (2 ^ n)} (hu : IsUnit u) : IsUnit (2 * c + u) :=
  mod_cast isUnit_natCast_mul_add (p := 2) hu

/-- An even element of `ℤ/2^{k+1}` is not a unit. -/
theorem not_isUnit_two_mul {k : ℕ} (c : ZMod (2 ^ (k + 1))) : ¬ IsUnit (2 * c) :=
  have : Nontrivial (ZMod (2 ^ (k + 1))) :=
    ZMod.nontrivial_iff.2 (Nat.one_lt_two_pow k.succ_ne_zero).ne'
  mod_cast not_isUnit_natCast_mul (p := 2) c

/-- A unit modulo an even number `n` is odd: its reduction modulo two is `1`. -/
@[simp]
theorem cast_units_eq_one_of_two_dvd (h : 2 ∣ n) (u : (ZMod n)ˣ) :
    ((u : ZMod n).cast : ZMod 2) = 1 :=
  ne_zero_iff_eq_one.1 ((castHom h (ZMod 2)).isUnit_map u.isUnit).ne_zero

/-- Multiplying a residue modulo an even number `n` by a unit does not change its parity. -/
theorem cast_mul_eq_cast_right_of_two_dvd_of_isUnit (h : 2 ∣ n) {y : ZMod n} (hy : IsUnit y)
    (x : ZMod n) : ((y * x).cast : ZMod 2) = x.cast := by
  rw [cast_mul h, ← hy.unit_spec, cast_units_eq_one_of_two_dvd h, one_mul]

/-- Modulo an even number `n`, the cast of an integer `k` is even exactly when `k` is. -/
@[simp]
theorem even_intCast_iff (h : 2 ∣ n) {k : ℤ} : Even (k : ZMod n) ↔ Even k := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ hk.intCast⟩
  obtain ⟨r, hr⟩ := hk.map (castHom h (ZMod 2))
  rw [map_intCast, CharTwo.add_self_eq_zero] at hr
  exact intCast_eq_zero_iff_even.mp hr

/-- Modulo an even number `n`, the cast of a natural number `k` is even exactly when `k` is. -/
@[simp]
theorem even_natCast_iff (h : 2 ∣ n) {k : ℕ} : Even (k : ZMod n) ↔ Even k := by
  rw [← Int.even_natCast, ← even_intCast_iff h, Int.cast_natCast]

/-- Modulo an even number `n`, the residue `1` is not even. -/
@[simp]
theorem not_even_one (h : 2 ∣ n) : ¬Even (1 : ZMod n) := by
  simpa using (even_natCast_iff h (k := 1)).not

/-- Every element of `ℤ/n` is even or odd, according to the parity of an integer lift. -/
theorem eq_two_mul_or_eq_two_mul_add_one (x : ZMod n) :
    (∃ c, x = 2 * c) ∨ ∃ c, x = 2 * c + 1 := by
  obtain ⟨X, rfl⟩ := ZMod.intCast_surjective x
  rcases Int.even_or_odd' X with ⟨c, rfl | rfl⟩
  · exact Or.inl ⟨c, by push_cast; ring⟩
  · exact Or.inr ⟨c, by push_cast; ring⟩

/-- For an even modulus `n`, the successor of a residue with odd value has even value: the
parities of the values alternate around `ℤ/n`, including across `n - 1 ↦ 0`. -/
theorem even_val_add_one_of_odd_val (hn : Even n) {k : ZMod n} (hk : Odd k.val) :
    Even (k + 1).val := by
  rcases n.eq_zero_or_pos with rfl | hpos
  · -- By definition `ZMod 0` is `ℤ` and `ZMod.val` is `Int.natAbs` there.
    exact Int.natAbs_even.2 (Int.natAbs_odd.1 hk).add_one
  · have : NeZero n := ⟨hpos.ne'⟩
    have : Fact (1 < n) := ⟨by obtain ⟨m, rfl⟩ := hn; omega⟩
    rw [val_add, val_one]
    rcases (show k.val + 1 < n ∨ k.val + 1 = n by have := k.val_lt; omega) with h | h
    · rw [Nat.mod_eq_of_lt h]
      exact hk.add_one
    · rw [h, Nat.mod_self]
      exact .zero

/-- For an even modulus, taking a successor reverses the parity of the canonical value. -/
theorem even_val_add_one_iff (k : ZMod n) (hn : Even n) :
    Even (k + 1).val ↔ ¬Even k.val := by
  refine ⟨fun h₁ h₀ ↦ ?_, fun h₀ ↦ even_val_add_one_of_odd_val hn (Nat.not_even_iff_odd.mp h₀)⟩
  rcases n.eq_zero_or_pos with rfl | hpos
  · -- On `ZMod 0 = ℤ`, `val` is the absolute value and preserves parity.
    exact Nat.not_even_iff_odd.mpr (Int.natAbs_odd.2 (Int.natAbs_even.1 h₀).add_one) h₁
  · have : NeZero n := ⟨hpos.ne'⟩
    have : Fact (1 < n) := ⟨by obtain ⟨m, rfl⟩ := hn; omega⟩
    rw [val_add, val_one, Nat.even_iff, Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp hn)] at h₁
    exact Nat.not_even_iff_odd.mpr h₀.add_one (Nat.even_iff.mpr h₁)

/-- For `m = 2n` the residues `c` modulo `m` with `2c = 0` are `0` and `n`. -/
theorem two_mul_eq_zero_iff {m n : ℕ} (hn : m = 2 * n) {c : ZMod m} :
    2 * c = 0 ↔ c = 0 ∨ c = n := by
  constructor
  · intro h
    rcases (ZMod.neg_eq_self_iff c).1 (neg_eq_iff_add_eq_zero.2 (by rwa [← two_mul])) with h | h
    · exact .inl h
    · rcases eq_or_ne m 0 with hm | hm
      · exact .inl ((ZMod.val_eq_zero c).1 (by omega))
      · have : NeZero m := ⟨hm⟩
        exact .inr (by rw [← ZMod.natCast_zmod_val c, show c.val = n by omega])
  · rintro (rfl | rfl)
    · exact mul_zero 2
    · have h : ((2 * n : ℕ) : ZMod m) = 0 := by rw [← hn, ZMod.natCast_self]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h

end ZMod

namespace Multiplicative

/-- Every element of `C₂` is `1` or the generator `σ = Multiplicative.ofAdd 1`. -/
theorem eq_one_or_eq_ofAdd_one (g : Multiplicative (ZMod 2)) :
    g = 1 ∨ g = Multiplicative.ofAdd 1 := by
  revert g
  decide

end Multiplicative

namespace AddMonoidHom

/-- A nonzero sign character takes the value `1` somewhere. -/
theorem exists_eq_one_of_ne_zero {G : Type*} [AddZeroClass G] {f : G →+ ZMod 2} (hf : f ≠ 0) :
    ∃ g, f g = 1 := by
  obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp hf
  exact ⟨g, ZMod.ne_zero_iff_eq_one.mp hg⟩

/-- Twice any element lies in the kernel of a homomorphism to `ℤ/2`. -/
theorem add_self_mem_ker_zmod_two {G : Type*} [AddGroup G] (ι : G →+ ZMod 2) (g : G) :
    g + g ∈ ι.ker := by
  rw [mem_ker, map_add, CharTwo.add_self_eq_zero]

end AddMonoidHom

namespace MulEquiv

variable {H : Type*} [MulOneClass H]

/-- An isomorphism onto `C₂` sends every non-identity element to the generator
`σ = Multiplicative.ofAdd 1`. -/
theorem apply_eq_ofAdd_one_of_ne_one (e : H ≃* Multiplicative (ZMod 2)) {y : H} (hy : y ≠ 1) :
    e y = Multiplicative.ofAdd 1 :=
  (Multiplicative.eq_one_or_eq_ofAdd_one (e y)).resolve_left (e.map_ne_one_iff.2 hy)

/-- There is at most one isomorphism onto `C₂`. -/
instance : Subsingleton (H ≃* Multiplicative (ZMod 2)) where
  allEq e e' := MulEquiv.ext fun y ↦ by
    by_cases hy : y = 1
    · simp [hy]
    · rw [e.apply_eq_ofAdd_one_of_ne_one hy, e'.apply_eq_ofAdd_one_of_ne_one hy]

end MulEquiv

namespace TauCeti

/-- The generator `σ = Multiplicative.ofAdd 1` of `C₂` is not the identity. -/
theorem one_ne_ofAdd_one : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd 1 := by decide

/-- The generator `σ = Multiplicative.ofAdd 1` of `C₂` squares to `1`. -/
theorem ofAdd_one_mul_ofAdd_one :
    (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide

/-- A sum over `C₂` is the sum of the values at `1` and at the generator. -/
theorem sum_cyclicTwo {M : Type*} [AddCommMonoid M] (f : Multiplicative (ZMod 2) → M) :
    ∑ g, f g = f 1 + f (Multiplicative.ofAdd 1) :=
  Fintype.sum_eq_add _ _ (by decide) fun g hg ↦ by
    rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;> simp at hg

/-- The bijection `Bool ≃ ZMod 2` that sends `b` to `b.toNat`. -/
def boolEquivZModTwo : Bool ≃ ZMod 2 where
  toFun b := (b.toNat : ZMod 2)
  invFun a := decide (a = 1)
  left_inv := by decide
  right_inv := by decide

/-- The bijection `boolEquivZModTwo` sends `b : Bool` to `b.toNat`. -/
@[simp]
theorem boolEquivZModTwo_apply (b : Bool) : boolEquivZModTwo b = (b.toNat : ZMod 2) := (rfl)

/-- The inverse of `boolEquivZModTwo` sends `a : ZMod 2` to `true` exactly when `a = 1`. -/
@[simp]
theorem boolEquivZModTwo_symm_apply (a : ZMod 2) : boolEquivZModTwo.symm a = decide (a = 1) :=
  (rfl)

end TauCeti
