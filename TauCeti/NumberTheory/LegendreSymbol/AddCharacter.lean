/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Perm.Cycle.Type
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
character. If `ψ` is a primitive character of a finite ring with values in a domain, Dedekind's
bound on the number of characters shows that every character is a shift of `ψ`, and the primitive
characters are exactly its shifts by units. A power `ψ ^ b` with `b` prime to the order of `ψ` is
such a shift by a unit, for any additive character `ψ` of a finite ring.

For Mathlib's character `AddChar.zmodChar n hζ : i ↦ ζ ^ i` of `ZMod n`, this file also records
that its order, as a monoid hom out of `Multiplicative (ZMod n)`, is the order of `ζ`, and that
every additive character of `ZMod p` with values in `B` is such a character with values in `A`
composed with an injective ring homomorphism `A →+* B` whose image contains a primitive `p`-th
root of unity.

## Main results

* `AddChar.orderOf_toMonoidHom_zmodChar`: the character `i ↦ ζ ^ i` of `ZMod n` has the order of
  `ζ`.
* `AddChar.exists_compAddChar_zmodChar_eq`: along an injective ring homomorphism `σ : A →+* B`
  whose image contains a primitive `p`-th root of unity, every `ψ : AddChar (ZMod p) B` is `σ`
  composed with a character `AddChar.zmodChar p` with values in `A`.
* `AddChar.exists_ne_one_compAddChar_eq`: in the same situation, a nontrivial `ψ` is `σ` composed
  with a nontrivial character with values in `A`.
* `AddChar.IsPrimitive.ne_one`: a primitive additive character on a nontrivial ring is
  nontrivial.
* `AddChar.IsPrimitive.mulShift_eq_one_iff`: the shift of a primitive character by `a` is
  trivial if and only if `a = 0`.
* `AddChar.IsPrimitive.mulShift`: the shift of a primitive character by a unit is primitive.
* `AddChar.IsPrimitive.isPrimitive_mulShift_iff`: on a finite ring, the shift of a primitive
  character by `a` is primitive if and only if `a` is a unit.
* `AddChar.IsPrimitive.bijective_mulShift`: the shifts of a primitive character of a finite ring
  with values in a domain are all the characters, each exactly once.
* `AddChar.IsPrimitive.existsUnique_units_mulShift_eq`: on a finite ring, a primitive character
  with values in a domain is the shift of any other primitive character by a unique unit.
* `AddChar.exists_units_mulShift_eq_pow`: on a finite ring, `ψ ^ b` is the shift of `ψ` by a unit
  when `b` is prime to the order of `ψ`.
* `AddChar.IsPrimitive.natCast_ne_zero`: the level of a primitive additive character of `ZMod n`
  with values in a domain is nonzero in that domain.
* `AddChar.natCast_card_ne_zero_of_ne_one`: the cardinality of a finite field with a nontrivial
  additive character with values in a reduced ring is nonzero in that ring.
* `AddChar.IsPrimitive.natCast_card_ne_zero`: the cardinality of a finite commutative ring with a
  primitive additive character with values in a domain is nonzero in that domain.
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

section Domain

variable {R R' : Type*} [CommRing R] [Finite R] [CommRing R'] [IsDomain R'] {ψ : AddChar R R'}

/-- **The shifts of a primitive additive character are all the characters.** For a primitive
character `ψ` of a finite ring `R` with values in a domain, `a ↦ ψ.mulShift a` is a bijection onto
the characters of `R`: it is injective by Mathlib's `AddChar.to_mulShift_inj_of_isPrimitive`, and
by Dedekind's bound `TauCeti.bijective_of_injective_to_monoidHom` there are at most `#R`
characters. -/
theorem IsPrimitive.bijective_mulShift (hψ : ψ.IsPrimitive) : Function.Bijective ψ.mulShift := by
  have hinj := to_mulShift_inj_of_isPrimitive hψ
  have hinj' := toMonoidHomEquiv.injective.comp (hinj.comp Multiplicative.toAdd.injective)
  have hbij := TauCeti.bijective_of_injective_to_monoidHom (ι := MonoidHom.id R')
    Function.injective_id hinj'
  refine ⟨hinj, fun φ ↦ ?_⟩
  obtain ⟨a, ha⟩ := hbij.2 (toMonoidHomEquiv φ)
  exact ⟨a.toAdd, toMonoidHomEquiv.injective ha⟩

/-- **Every primitive additive character of a finite ring with values in a domain is the shift
of a given primitive character by a unique unit.** It is a shift by
`AddChar.IsPrimitive.bijective_mulShift`, and a primitive shift is a shift by a unit by
`AddChar.IsPrimitive.isPrimitive_mulShift_iff`. -/
theorem IsPrimitive.existsUnique_units_mulShift_eq (hψ : ψ.IsPrimitive) {φ : AddChar R R'}
    (hφ : φ.IsPrimitive) : ∃! u : Rˣ, ψ.mulShift u = φ := by
  obtain ⟨a, rfl⟩ := hψ.bijective_mulShift.2 φ
  have ha : IsUnit a := hψ.isPrimitive_mulShift_iff.1 hφ
  refine ⟨ha.unit, ?_, fun u hu ↦ Units.ext ?_⟩
  · simp only [ha.unit_spec]
  · rw [ha.unit_spec]
    exact hψ.bijective_mulShift.1 hu

end Domain

/-- **A power of an additive character prime to its order is a shift by a unit.** For an additive
character `ψ` of a finite ring `R` and `b` prime to the order `d` of `ψ`, there is a unit `u` of `R`
with `ψ.mulShift u = ψ ^ b`. The order `d` divides the characteristic `N` of `R`
(`AddChar.pow_ringChar_eq_one`); a unit of `ZMod N` lifting `b` modulo `d`
(`ZMod.unitsMap_surjective`) maps to such a `u`. -/
theorem exists_units_mulShift_eq_pow {R M : Type*} [CommRing R] [Finite R] [CommMonoid M]
    (ψ : AddChar R M) {b : ℕ} (hb : b.Coprime (orderOf ψ)) :
    ∃ u : Rˣ, ψ.mulShift u = ψ ^ b := by
  set N := ringChar R
  have : NeZero N := ⟨CharP.char_ne_zero_of_finite R N⟩
  have hdN : orderOf ψ ∣ N := orderOf_dvd_of_pow_eq_one ψ.pow_ringChar_eq_one
  obtain ⟨w, hw⟩ := ZMod.unitsMap_surjective hdN (ZMod.unitOfCoprime b hb)
  -- the lift `w` reduces to `b` modulo `d`
  have hwb : (w : ZMod N).val ≡ b [MOD orderOf ψ] := by
    rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.cast_eq_val, ← ZMod.unitsMap_val hdN, hw,
      ZMod.coe_unitOfCoprime]
  -- the image of `w` in `R` is a unit
  have hu : IsUnit ((w : ZMod N).val : R) := by
    have h := w.isUnit.map (ZMod.castHom dvd_rfl R)
    rwa [ZMod.castHom_apply, ZMod.cast_eq_val] at h
  refine ⟨hu.unit, ?_⟩
  rw [hu.unit_spec, ← pow_mulShift]
  exact pow_eq_pow_iff_modEq.2 hwb

/-- The character `i ↦ ζ ^ i` of `ZMod n` (`AddChar.zmodChar`), as a monoid hom out of
`Multiplicative (ZMod n)`, has the same order as `ζ`. -/
theorem orderOf_toMonoidHom_zmodChar {C : Type*} [CommMonoid C] {n : ℕ} [NeZero n] {ζ : C}
    (hζ : ζ ^ n = 1) : orderOf (zmodChar n hζ).toMonoidHom = orderOf ζ := by
  refine orderOf_eq_orderOf_iff.mpr fun m ↦ ⟨fun h ↦ ?_, fun h ↦ MonoidHom.ext fun x ↦ ?_⟩
  · have := congr($h (Multiplicative.ofAdd 1))
    simpa [zmodChar_apply, TauCeti.pow_val_one hζ, ← pow_mul] using this
  · simp only [pow_apply, toMonoidHom_apply, zmodChar_apply, one_apply]
    rw [← pow_mul, pow_mul', h, one_pow]

/-- Along an injective ring homomorphism `σ : A → B` whose image contains a primitive `p`-th root
of unity, every additive character `ψ` of `ZMod p` with values in `B` comes from a character
`x ↦ ζ₀ ^ x` with values in `A`, where `σ ζ₀ = ψ 1`. -/
theorem exists_compAddChar_zmodChar_eq {p : ℕ} [NeZero p] {A B : Type*} [CommRing A]
    [CommRing B] [IsDomain B] {σ : A →+* B} (hσ : Function.Injective σ) {ζ : A}
    (hζ : IsPrimitiveRoot (σ ζ) p) (ψ : AddChar (ZMod p) B) :
    ∃ (ζ₀ : A) (h : ζ₀ ^ p = 1), σ ζ₀ = ψ 1 ∧
      σ.toMonoidHom.compAddChar (AddChar.zmodChar p h) = ψ := by
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (ψ.pow_char_eq_one p 1)
  have hζ₀ : (ζ ^ j) ^ p = 1 := hσ <| by
    rw [map_pow, map_pow, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow, map_one]
  have hσζ₀ : σ (ζ ^ j) = ψ 1 := by rw [map_pow, hj]
  refine ⟨ζ ^ j, hζ₀, hσζ₀, ?_⟩
  ext x
  have hx : ψ x = ψ 1 ^ x.val := by
    simpa only [nsmul_one, ZMod.natCast_zmod_val] using ψ.map_nsmul_eq_pow x.val 1
  simp only [MonoidHom.coe_compAddChar, Function.comp_apply, AddChar.zmodChar_apply,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, map_pow, hσζ₀, hx]

/-- Along an injective ring homomorphism `σ : A → B` whose image contains a primitive `p`-th root
of unity, every nontrivial additive character of `ZMod p` with values in `B` comes from a nontrivial
one with values in `A`. -/
theorem exists_ne_one_compAddChar_eq {p : ℕ} [NeZero p] {A B : Type*} [CommRing A]
    [CommRing B] [IsDomain B] {σ : A →+* B} (hσ : Function.Injective σ) {ζ : A}
    (hζ : IsPrimitiveRoot (σ ζ) p) {ψ : AddChar (ZMod p) B} (hψ : ψ ≠ 1) :
    ∃ ψ₀ : AddChar (ZMod p) A, ψ₀ ≠ 1 ∧ σ.toMonoidHom.compAddChar ψ₀ = ψ := by
  obtain ⟨ζ₀, hζ₀, -, rfl⟩ := exists_compAddChar_zmodChar_eq hσ hζ ψ
  exact ⟨_, fun h ↦ hψ (by rw [h]; ext; simp), rfl⟩

variable {R R' : Type*} [CommRing R] [Nontrivial R] [CommMonoid R']

/-- A primitive additive character on a nontrivial ring is nontrivial. -/
theorem IsPrimitive.ne_one {ψ : AddChar R R'} (hψ : ψ.IsPrimitive) : ψ ≠ 1 := by
  simpa only [mulShift_one] using hψ one_ne_zero

/-- The cardinality of a finite commutative ring with a primitive additive character with values
in a domain is nonzero in that domain. If the characteristic `q` of the domain divided `#R`,
Cauchy's theorem would give `r ≠ 0` of additive order `q`; every value `ψ (r y)` is then a `q`-th
root of `1`, hence `1` by the injectivity of the Frobenius map, so `ψ.mulShift r = 1`. -/
theorem IsPrimitive.natCast_card_ne_zero {R S : Type*} [CommRing R] [Finite R] [CommRing S]
    [IsDomain S] {ψ : AddChar R S} (hψ : ψ.IsPrimitive) : (Nat.card R : S) ≠ 0 := by
  intro h0
  have hq : ringChar S ∣ Nat.card R := (ringChar.spec S _).1 h0
  have hq0 : ringChar S ≠ 0 := by
    intro hq0
    rw [hq0, zero_dvd_iff] at hq
    exact Nat.card_pos.ne' hq
  have : Fact (ringChar S).Prime :=
    ⟨(CharP.char_is_prime_or_zero S (ringChar S)).resolve_right hq0⟩
  obtain ⟨r, hr⟩ := exists_prime_addOrderOf_dvd_card' (G := R) (ringChar S) hq
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact (Fact.out : (ringChar S).Prime).one_lt.ne (by rw [← hr, addOrderOf_zero])
  have hqr : ringChar S • r = 0 := hr ▸ addOrderOf_nsmul_eq_zero r
  refine hψ hr0 (DFunLike.ext _ _ fun y ↦ frobenius_inj S (ringChar S) ?_)
  -- `ψ (r y) ^ q = ψ (q • r * y) = ψ 0 = 1`, where `q = ringChar S` is the additive order of `r`.
  have hpow : ψ (r * y) ^ ringChar S = 1 := by
    simp only [← map_nsmul_eq_pow, ← smul_mul_assoc, hqr, zero_mul, map_zero_eq_one]
  simpa only [mulShift_apply, _root_.one_apply, map_one, frobenius_def] using hpow

/-- The level of a primitive additive character of `ZMod n` with values in a domain is nonzero in
that domain. This is the level hypothesis needed to show that Gauss sums against primitive
additive characters are nonzero. It is the case `R = ZMod n` of
`AddChar.IsPrimitive.natCast_card_ne_zero`. -/
theorem IsPrimitive.natCast_ne_zero {S : Type*} [CommRing S] [IsDomain S] {n : ℕ} [NeZero n]
    {e : AddChar (ZMod n) S} (he : e.IsPrimitive) : (n : S) ≠ 0 := by
  simpa only [Nat.card_zmod] using he.natCast_card_ne_zero

/-- The cardinality of a finite field `F` with a nontrivial additive character `ψ` with values in
a reduced ring `S` is nonzero in `S`: if `p = 0` in `S`, `p` the characteristic of `F`, then the
Frobenius of `S` is injective (`frobenius_inj`) and sends every value `ψ x` to `ψ x ^ p = 1`, so
`ψ` is trivial. -/
theorem natCast_card_ne_zero_of_ne_one {F S : Type*} [Field F] [Fintype F] [CommRing S]
    [IsReduced S] {ψ : AddChar F S} (hψ : ψ ≠ 1) : (Fintype.card F : S) ≠ 0 := by
  intro h
  obtain ⟨n, hp, hn⟩ := FiniteField.card F (ringChar F)
  have hp0 : (ringChar F : S) = 0 := by
    rw [hn, Nat.cast_pow] at h
    exact IsReduced.eq_zero _ ⟨n, h⟩
  have : Nontrivial S := by
    by_contra hS
    rw [not_nontrivial_iff_subsingleton] at hS
    exact hψ (DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _)
  have : CharP S (ringChar F) := (CharP.charP_iff_prime_eq_zero hp).2 hp0
  have : Fact (ringChar F).Prime := ⟨hp⟩
  refine hψ (DFunLike.ext _ _ fun x ↦ frobenius_inj S (ringChar F) ?_)
  rw [_root_.one_apply, map_one, frobenius_def, ψ.pow_char_eq_one (ringChar F)]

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
