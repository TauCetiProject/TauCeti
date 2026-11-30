/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.Algebra.BigOperators.GroupWithZero.Units
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Data.ZMod.Pow
import TauCeti.LinearAlgebra.LinearIndependent.MonoidHom

/-!
# Primitive additive characters

Mathlib's `AddChar.IsPrimitive` asks that every multiplicative shift of an additive character by a
nonzero element be nontrivial. Consumers that just need *some* nontrivial additive character —
character sums over a finite field, the cuspidal characters of `GL₂(F)` — want the weaker
statement that a primitive character differs from the trivial one, which is primitivity read at
the shift by `1`. Over a field the converse is Mathlib's `AddChar.IsPrimitive.of_ne_one`. Through
it, a nontrivial additive character of a finite field has vanishing character sum, and this file
records the punctured form of that sum, over the units of the field. Without a domain hypothesis,
the full character sum still vanishes when some value minus one is a non-zero-divisor.

The shift of a primitive character by `a` is trivial only for `a = 0`, by definition of
primitivity. A primitive character stays primitive under a shift by a unit, and on a finite ring
these are the only primitive shifts: Mathlib's `AddChar.not_isPrimitive_mulShift` rules out the
nonunits. This is what identifies the primitive characters among the shifts of one primitive
character. With values in a domain, Dedekind's bound on the number of characters shows that every
character of a finite ring is a shift of a primitive one, so the primitive characters are exactly
the shifts by units.

For Mathlib's character `AddChar.zmodChar n hζ : i ↦ ζ ^ i` of `ZMod n`, this file also records
that its order, as a monoid hom out of `Multiplicative (ZMod n)`, is the order of `ζ`.

## Main results

* `AddChar.orderOf_toMonoidHom_zmodChar`: the character `i ↦ ζ ^ i` of `ZMod n` has the order of
  `ζ`.
* `AddChar.IsPrimitive.ne_one`: a primitive additive character on a nontrivial ring is
  nontrivial.
* `AddChar.IsPrimitive.mulShift_eq_one_iff`: the shift of a primitive character by `a` is
  trivial if and only if `a = 0`.
* `AddChar.IsPrimitive.mulShift`: the shift of a primitive character by a unit is primitive.
* `AddChar.IsPrimitive.isPrimitive_mulShift_iff`: on a finite ring, the shift of a primitive
  character by `a` is primitive if and only if `a` is a unit.
* `AddChar.IsPrimitive.existsUnique_units_mulShift_eq_of_isDomain`: on a finite ring, a primitive
  character with values in a domain is the shift of any other primitive character by a unique
  unit.
* `AddChar.IsPrimitive.natCast_ne_zero`: the level of a primitive additive character of `ZMod n`
  with values in a domain is nonzero in that domain.
* `AddChar.IsPrimitive.natCast_card_ne_zero`: the cardinality of a finite field with a primitive
  additive character with values in a reduced ring is nonzero in that ring.
* `AddChar.sum_units_mul_eq_neg_one`: a nontrivial additive character of a finite field sums to
  `-1` over the nonzero elements, even after multiplication by a unit. This is the punctured form
  of Mathlib's `AddChar.sum_eq_zero_of_ne_one`, reindexed by `Fˣ`, which is the shape character
  computations over a finite field consume directly.
* `AddChar.sum_eq_zero_of_sub_one_mem_nonZeroDivisors`: the values of an additive character of a
  finite group sum to zero as soon as `φ b - 1` is a non-zero-divisor for one `b`. This drops the
  domain hypothesis of Mathlib's `AddChar.sum_eq_zero_of_ne_one`, which is the case where every
  nonzero `φ b - 1` qualifies.
-/

public section

namespace AddChar

section Shift

variable {R R' : Type*} [CommRing R] [CommMonoid R'] {ψ : AddChar R R'}

/-- The shift of a primitive additive character by `a` is trivial exactly when `a = 0`. -/
@[simp]
theorem IsPrimitive.mulShift_eq_one_iff (hψ : ψ.IsPrimitive) {a : R} :
    ψ.mulShift a = 1 ↔ a = 0 :=
  ⟨fun h ↦ by_contra fun ha ↦ hψ ha h, fun h ↦ h ▸ mulShift_zero ψ⟩

/-- The shift of a primitive additive character by a unit is primitive. -/
theorem IsPrimitive.mulShift (hψ : ψ.IsPrimitive) {a : R} (ha : IsUnit a) :
    (ψ.mulShift a).IsPrimitive := fun b hb ↦ by
  rw [mulShift_mulShift]
  exact hψ (ha.mul_right_eq_zero.not.mpr hb)

/-- On a finite ring, the shift of a primitive additive character by `a` is primitive if and only
if `a` is a unit. -/
theorem IsPrimitive.isPrimitive_mulShift_iff [Finite R] (hψ : ψ.IsPrimitive) {a : R} :
    (ψ.mulShift a).IsPrimitive ↔ IsUnit a :=
  ⟨fun h ↦ by_contra fun ha ↦ not_isPrimitive_mulShift ψ ha h, hψ.mulShift⟩

end Shift

/-- **Every primitive additive character of a finite ring with values in a domain is the shift
of a given primitive character by a unique unit.** The shifts `a ↦ ψ.mulShift a` are pairwise
distinct, and by Dedekind's bound `TauCeti.natCard_monoidHom_le` there are at most `#R` additive
characters, so every character is a shift, and a primitive one is a shift by a unit. For
`RCLike` values this is `AddChar.IsPrimitive.existsUnique_units_mulShift_eq`. -/
theorem IsPrimitive.existsUnique_units_mulShift_eq_of_isDomain {R R' : Type*} [CommRing R]
    [Finite R] [CommRing R'] [IsDomain R'] {ψ φ : AddChar R R'} (hψ : ψ.IsPrimitive)
    (hφ : φ.IsPrimitive) : ∃! u : Rˣ, ψ.mulShift u = φ := by
  have hinj := to_mulShift_inj_of_isPrimitive hψ
  have hinj' := toMonoidHomEquiv.injective.comp (hinj.comp Multiplicative.toAdd.injective)
  obtain ⟨a, ha⟩ := (TauCeti.bijective_of_injective_to_monoidHom
    (ι := MonoidHom.id R') Function.injective_id hinj').2 (toMonoidHomEquiv φ)
  replace ha : ψ.mulShift a.toAdd = φ := toMonoidHomEquiv.injective ha
  have hu : IsUnit a.toAdd := hψ.isPrimitive_mulShift_iff.1 (ha ▸ hφ)
  exact ⟨hu.unit, ha, fun u hu' ↦ Units.ext (hinj (hu'.trans ha.symm))⟩

/-- The character `i ↦ ζ ^ i` of `ZMod n` (`AddChar.zmodChar`), as a monoid hom out of
`Multiplicative (ZMod n)`, has the same order as `ζ`. -/
theorem orderOf_toMonoidHom_zmodChar {C : Type*} [CommMonoid C] {n : ℕ} [NeZero n] {ζ : C}
    (hζ : ζ ^ n = 1) : orderOf (zmodChar n hζ).toMonoidHom = orderOf ζ := by
  refine orderOf_eq_orderOf_iff.mpr fun m ↦ ⟨fun h ↦ ?_, fun h ↦ MonoidHom.ext fun x ↦ ?_⟩
  · have := congr($h (Multiplicative.ofAdd 1))
    simpa [zmodChar_apply, TauCeti.pow_val_one hζ, ← pow_mul] using this
  · simp only [MonoidHom.pow_apply, toMonoidHom_apply, zmodChar_apply, MonoidHom.one_apply]
    rw [← pow_mul, pow_mul', h, one_pow]

variable {R R' : Type*} [CommRing R] [Nontrivial R] [CommMonoid R']

/-- A primitive additive character on a nontrivial ring is nontrivial. -/
theorem IsPrimitive.ne_one {ψ : AddChar R R'} (hψ : ψ.IsPrimitive) : ψ ≠ 1 := by
  simpa only [mulShift_one] using hψ one_ne_zero

/-- The level of a primitive additive character of `ZMod n` with values in a domain is nonzero in
that domain. This is the level hypothesis needed to show that Gauss sums against primitive
additive characters are nonzero. -/
theorem IsPrimitive.natCast_ne_zero {S : Type*} [CommRing S] [IsDomain S] {n : ℕ} [NeZero n]
    {e : AddChar (ZMod n) S} (he : e.IsPrimitive) : (n : S) ≠ 0 := by
  have hroot : IsPrimitiveRoot (e 1) n :=
    { pow_eq_one := by
        rw [← map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, map_zero_eq_one]
      dvd_of_pow_eq_one := fun l hl ↦ by
        rw [← map_nsmul_eq_pow, he.zmod_char_eq_one_iff n, nsmul_eq_mul, mul_one] at hl
        exact (ZMod.natCast_eq_zero_iff l n).1 hl }
  exact hroot.neZero'.out

/-- The cardinality of a finite field `F` with a primitive additive character with values in a
reduced ring `S` is nonzero in `S`: if `p = 0` in `S`, `p` the characteristic of `F`, then every
value `ψ x` satisfies `(ψ x - 1) ^ p = ψ x ^ p - 1 = 0`, so `ψ` is trivial. -/
theorem IsPrimitive.natCast_card_ne_zero {F S : Type*} [Field F] [Fintype F] [CommRing S]
    [IsReduced S] {ψ : AddChar F S} (hψ : ψ.IsPrimitive) : (Fintype.card F : S) ≠ 0 := by
  intro h
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  have hp0 : (ringChar F : S) = 0 := by
    rw [hn, Nat.cast_pow] at h
    exact IsReduced.eq_zero _ ⟨n, h⟩
  have : Nontrivial S := by
    by_contra hS
    rw [not_nontrivial_iff_subsingleton] at hS
    exact hψ.ne_one (DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _)
  have : CharP S (ringChar F) := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  have : Fact (ringChar F).Prime := ⟨hp⟩
  refine hψ.ne_one ?_
  ext x
  have h1 : (ψ x - 1) ^ ringChar F = 0 := by
    rw [sub_pow_char, one_pow, ψ.pow_char_eq_one (ringChar F), sub_self]
  rw [_root_.one_apply]
  exact sub_eq_zero.1 (IsReduced.eq_zero _ ⟨_, h1⟩)

/-- A nontrivial additive character of a finite field sums to `-1` over the units, even after
multiplication by a fixed unit. This is the punctured form of `AddChar.sum_eq_zero_of_ne_one`. -/
theorem sum_units_mul_eq_neg_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {S : Type*} [CommRing S] [IsDomain S] (ψ : AddChar F S) (hψ : ψ ≠ 1) (c : Fˣ) :
    ∑ d : Fˣ, ψ ((c : F) * (d : F)) = -1 := by
  -- the full sum over `F` vanishes, `ψ (c * ·)` being a nontrivial additive character
  have hsum : ∑ x : F, ψ ((c : F) * x) = 0 := by
    simpa [AddChar.mulShift_apply] using
      AddChar.sum_eq_zero_of_ne_one ((AddChar.IsPrimitive.of_ne_one hψ) c.ne_zero)
  -- split off the term at `0`, which is `ψ 0 = 1`; the other terms are indexed by `Fˣ`
  rw [Fintype.sum_eq_add_sum_units, mul_zero, AddChar.map_zero_eq_one] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

/-- The values of an additive character of a finite group sum to zero as soon as `φ b - 1` is a
non-zero-divisor for some `b`. Over a domain this is `AddChar.sum_eq_zero_of_ne_one`; in general
it applies, for instance, when `φ b - 1` is a unit. -/
theorem sum_eq_zero_of_sub_one_mem_nonZeroDivisors {A S : Type*} [AddGroup A] [Fintype A]
    [CommRing S] {φ : AddChar A S} {b : A} (hb : φ b - 1 ∈ nonZeroDivisors S) :
    ∑ a, φ a = 0 := by
  have h : ∑ a, φ (b + a) = ∑ a, φ a := Fintype.sum_equiv (Equiv.addLeft b) _ _ fun _ ↦ rfl
  simp_rw [map_add_eq_mul, ← Finset.mul_sum] at h
  rw [← mul_left_mem_nonZeroDivisors_eq_zero_iff hb, sub_mul, one_mul, h, sub_self]

end AddChar
