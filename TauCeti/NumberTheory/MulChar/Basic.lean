/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import TauCeti.GroupTheory.Exponent
import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.RootsOfUnity.Endomorphism

/-!
# Basic facts about multiplicative characters

To show that a multiplicative character takes values in a subset containing zero, it suffices
to check the values on units. This applies, for example, to subfields and subrings containing
the character values on units, since a multiplicative character vanishes on nonunits.

The trivial character takes only the values `0` and `1`, on nonunits and units respectively, so
it is unchanged by transport along a homomorphism of the domain that reflects units (such as an
isomorphism) and a map of the coefficients preserving `0` and `1` (`MulChar.map_one_apply`).
Moreover, if a multiplicative map `f` of the coefficients satisfies `f (χ a) = χ' b`, then it also
satisfies `f (χ⁻¹ a) = χ'⁻¹ b` (`MulChar.map_inv_apply_of_map_apply`) and
`f ((χ ^ n) a) = (χ' ^ n) b` (`MulChar.map_pow_apply_of_map_apply`). This is how Galois
automorphisms of a number field act on characters such as power residue symbols.

Since `(-1) * (-1) = 1`, every multiplicative character satisfies `χ (-1) * χ (-1) = 1`
(`MulChar.apply_neg_one_mul_self`), and with values in a commutative group with zero,
`χ (-1) ^ n * χ (-1) ^ n = 1` for every integer power `n` (`MulChar.apply_neg_one_zpow_mul_self`).
Thus `χ (-1) = ±1` when the coefficients form a ring without zero divisors; in the form used for
parity conditions, `χ (-1)` is `(-1) ^ k` or `-(-1) ^ k` for every `k`
(`MulChar.apply_neg_one_eq_neg_one_pow_or`). On a commutative ring,
`χ (a - b) = χ (-1) χ (b - a)` (`MulChar.apply_sub_eq_apply_neg_one_mul_apply_sub`).

A character of order dividing `n` is `1` at the `n`-th power of every unit
(`MulChar.apply_pow_eq_one_of_pow_eq_one`). An integer-valued character pushed into a ring along
`Int.castRingHom` takes the casts of its integer values
(`MulChar.ringHomComp_intCast_apply_of_apply_eq`). Extending a unit homomorphism by zero commutes
with pushing its values along a ring homomorphism (`MulChar.ofUnitHom_comp_unitsMap`).

The trivial character is quadratic (`MulChar.isQuadratic_one`), and `MulChar.equivToUnitHom` and
its inverse carry the trivial character `1` and the trivial unit homomorphism `1` to each other
(`MulChar.equivToUnitHom_one`, `MulChar.equivToUnitHom_symm_one`, `MulChar.toUnitHom_one`).

Pushing a character along an injective ring homomorphism of the coefficients preserves its order
(`MulChar.orderOf_ringHomComp`). If `χ ^ n = 1` and a ring endomorphism `σ` of a domain sends a
primitive `n`-th root of unity `μ` to `μ ^ t`, then `σ ∘ χ = χ ^ t` (`MulChar.ringHomComp_eq_pow`).
The order of a character divides the exponent of `Mˣ` (`MulChar.orderOf_dvd_exponent`), with
equality for a character that is injective on units
(`MulChar.orderOf_eq_exponent_of_injective_toUnitHom`). In general, the order of a character is
the exponent of its image on units (`MulChar.orderOf_eq_exponent_range_toUnitHom`). On a
commutative group with zero, a character into a nontrivial commutative monoid with zero is
injective if and only if its restriction `toUnitHom` to units is injective
(`MulChar.injective_iff_injective_toUnitHom`).

A quadratic character takes the value `1` or `-1` at every unit
(`MulChar.IsQuadratic.apply_eq_one_or_eq_neg_one`), so it is trivial when `2 = 0` in the
coefficient ring (`MulChar.IsQuadratic.eq_one_of_two_eq_zero`). Quadratic characters are closed
under multiplication (`MulChar.IsQuadratic.mul`), and hence a
finite product of quadratic characters is quadratic (`MulChar.isQuadratic_prod`).

A character satisfies `χ ^ d = 1` if and only if it is trivial on the `d`-th powers of units
(`MulChar.pow_eq_one_iff_forall_mem_range_apply_eq_one`). At a unit `v`, the inverse character
takes the value `χ⁻¹ v = χ v⁻¹` (`MulChar.inv_apply_coe`), so `χ v * χ⁻¹ v = 1`
(`MulChar.apply_mul_inv_apply_of_isUnit`), and a finite product of characters
takes the product of their values (`MulChar.prod_apply_coe`). A character vanishes off the units,
so a sum `∑ a, χ a * f a` over a finite monoid is the same sum over its units
(`MulChar.sum_mul_eq_sum_units`). With values in a commutative semiring in which nonzero factors
right-cancel, a nontrivial character sums to zero over a finite unit group
(`MulChar.sum_apply_units_eq_zero_of_ne_one`) and over a finite commutative monoid
(`MulChar.sum_eq_zero_of_ne_one_of_isRightCancelMulZero`), weakening Mathlib's
`MulChar.sum_eq_zero_of_ne_one`. In the same setting (values in a commutative semiring in which
nonzero factors right-cancel), the sum of any character over a finite commutative monoid `M` is
the cast of `#Mˣ` for the trivial character and zero otherwise (`MulChar.sum_eq_ite`), and a
nontrivial character still sums to zero after a dilation (`MulChar.sum_apply_mul_eq_zero_of_ne_one`)
or, on a finite commutative ring, a translation (`MulChar.sum_apply_add_eq_zero_of_ne_one`,
`MulChar.sum_apply_sub_eq_zero_of_ne_one`) of its argument. On a finite commutative ring, the
convolution `S(t) = ∑ x, χ x * ψ (t - x)` of two characters satisfies
`S(u t) = (χ * ψ)(u) * S(t)` for every unit `u` (`MulChar.sum_mul_apply_mul_sub_eq`), with values
in any commutative semiring. A character of a finite commutative group with zero (in particular, a
finite field) with `q` elements satisfies `χ ^ (q - 1) = 1` (`MulChar.pow_card_sub_one_eq_one`).

With values in a commutative group with zero, an integer power of a character at a unit is the
integer power of its value (`MulChar.zpow_apply_coe_eq_zpow`), the `ℤ`-exponent form of Mathlib's
`MulChar.pow_apply_coe`.

On a monoid with finitely many units, every value of a character is an algebraic integer
(`MulChar.isIntegral_apply`): `0` at nonunits and a root of unity at units.

On a nontrivial commutative monoid with zero, a product of character values `∏ j, χ j (y j)`
vanishes when `∏ j, y j = 0` (`MulChar.prod_apply_eq_zero_of_prod_eq_zero`).

On the units, the restriction `(χ : M →* R).comp (Units.coeHom M)` of `χ` is evaluated by
`MulChar.coe_comp_coeHom_apply`.

By Dedekind's linear independence of characters (`linearIndependent_monoidHom`), distinct
multiplicative characters of any commutative monoid `M` with values in a commutative ring without
zero divisors are linearly independent as functions on `Mˣ`
(`TauCeti.linearIndependent_mulChar_apply_units`).
-/

public section

namespace MulChar

/-- A multiplicative character takes values in a subset containing `0` whenever all its values
on units lie there. -/
theorem apply_mem_of_forall_unit {R R' S : Type*} [CommMonoid R]
    [CommMonoidWithZero R'] [SetLike S R'] [ZeroMemClass S R'] (χ : MulChar R R') (s : S)
    (hχ : ∀ u : Rˣ, χ (u : R) ∈ s) (a : R) : χ a ∈ s := by
  by_cases ha : IsUnit a
  · rw [← ha.unit_spec]
    exact hχ _
  · rw [MulChar.map_nonunit _ ha]
    exact zero_mem s

/-- The trivial character commutes with transport along a unit-reflecting homomorphism `e` of the
domain (such as an isomorphism) and a map `f` of the coefficients preserving `0` and `1`: both
sides are `1` on units and `0` on nonunits. -/
theorem map_one_apply {R S R' R'' F G : Type*} [CommMonoid R] [CommMonoid S]
    [CommMonoidWithZero R'] [CommMonoidWithZero R''] [FunLike F R' R'']
    [ZeroHomClass F R' R''] [OneHomClass F R' R''] [FunLike G R S] [MonoidHomClass G R S]
    (f : F) (e : G) [IsLocalHom e] (a : R) :
    f ((1 : MulChar R R') a) = (1 : MulChar S R'') (e a) := by
  by_cases ha : IsUnit a
  · rw [one_apply ha, one_apply (ha.map e), map_one]
  · rw [map_nonunit _ ha, map_nonunit _ (by rwa [isUnit_map_iff]), map_zero]

/-- The trivial character corresponds to the trivial homomorphism of unit groups under
`MulChar.equivToUnitHom`. -/
@[simp]
theorem equivToUnitHom_one {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R'] :
    equivToUnitHom (1 : MulChar R R') = 1 :=
  map_one mulEquivToUnitHom

/-- `MulChar.equivToUnitHom.symm` sends the trivial unit homomorphism `1` to `1`. -/
@[simp]
theorem equivToUnitHom_symm_one {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R'] :
    equivToUnitHom.symm (1 : Rˣ →* R'ˣ) = 1 :=
  map_one mulEquivToUnitHom.symm

/-- The trivial character restricts to the trivial homomorphism of unit groups. -/
theorem toUnitHom_one {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R'] :
    (1 : MulChar R R').toUnitHom = 1 :=
  equivToUnitHom_one

/-- A multiplicative character takes a value at `-1` whose square is `1`. -/
@[simp]
theorem apply_neg_one_mul_self {R R' : Type*} [CommMonoid R] [HasDistribNeg R]
    [CommMonoidWithZero R'] (χ : MulChar R R') : χ (-1) * χ (-1) = 1 := by
  rw [← map_mul, neg_one_mul, neg_neg, map_one]

/-- On a commutative ring, a multiplicative character takes at `a - b` the value at `-1` times
its value at `b - a`. -/
theorem apply_sub_eq_apply_neg_one_mul_apply_sub {R R' : Type*} [CommRing R]
    [CommMonoidWithZero R'] (χ : MulChar R R') (a b : R) : χ (a - b) = χ (-1) * χ (b - a) := by
  rw [← map_mul, neg_one_mul, neg_sub]

/-- With values in a ring without zero divisors, a multiplicative character takes the value
`(-1) ^ k` or `-(-1) ^ k` at `-1`, for every `k`: both are `±1`. -/
theorem apply_neg_one_eq_neg_one_pow_or {R R' : Type*} [CommMonoid R] [HasDistribNeg R]
    [CommRing R'] [NoZeroDivisors R'] (χ : MulChar R R') (k : ℕ) :
    χ (-1) = (-1) ^ k ∨ χ (-1) = -(-1) ^ k := by
  have h := mul_self_eq_one_iff.mp χ.apply_neg_one_mul_self
  rcases neg_one_pow_eq_or R' k with hk | hk <;> simp only [hk, neg_neg] <;> tauto

/-- An integer power of the value of a multiplicative character at `-1` squares to `1`. -/
@[simp]
theorem apply_neg_one_zpow_mul_self {R R' : Type*} [CommMonoid R] [HasDistribNeg R]
    [CommGroupWithZero R'] (χ : MulChar R R') (n : ℤ) : χ (-1) ^ n * χ (-1) ^ n = 1 := by
  rw [← mul_zpow, apply_neg_one_mul_self, one_zpow]

/-- A character of order dividing `n` is `1` at the `n`-th power of a unit. -/
theorem apply_pow_eq_one_of_pow_eq_one {R R' : Type*} [CommMonoid R] [CommMonoidWithZero R']
    {χ : MulChar R R'} {n : ℕ} (hχ : χ ^ n = 1) {a : R} (ha : IsUnit a) : χ (a ^ n) = 1 := by
  obtain ⟨u, rfl⟩ := ha
  rw [map_pow, ← pow_apply_coe, hχ, one_apply_coe]

/-- An integer-valued character pushed into a ring takes the cast of its integer value. -/
theorem ringHomComp_intCast_apply_of_apply_eq {R R' : Type*} [CommMonoid R] [CommRing R']
    (χ : MulChar R ℤ) {a : R} {b : ℤ} (h : χ a = b) :
    χ.ringHomComp (Int.castRingHom R') a = b := by
  rw [ringHomComp_apply, h, eq_intCast]

/-- Extending a homomorphism of unit groups by zero commutes with a change of coefficients. -/
theorem ofUnitHom_comp_unitsMap {M R S : Type*} [CommMonoid M] [CommRing R] [CommRing S]
    (χ : Mˣ →* Rˣ) (σ : R →+* S) :
    ofUnitHom ((Units.map (σ : R →* S)).comp χ) = (ofUnitHom χ).ringHomComp σ := by
  refine MulChar.ext fun u ↦ ?_
  simp only [ofUnitHom_coe, ringHomComp_apply, MonoidHom.comp_apply, Units.coe_map,
    MonoidHom.coe_ofClass]

/-- Pushing a multiplicative character along an injective ring homomorphism of the coefficients
preserves its order. -/
@[simp]
theorem orderOf_ringHomComp {R R' R'' : Type*} [CommMonoid R] [CommRing R'] [CommRing R'']
    {f : R' →+* R''} (hf : Function.Injective f) (χ : MulChar R R') :
    orderOf (χ.ringHomComp f) = orderOf χ := by
  rw [← ringHomCompHom_apply, orderOf_injective _ (injective_ringHomComp hf)]

/-- **The Galois action on a character.** If `χ ^ n = 1` and a ring endomorphism `σ` of a domain
sends a primitive `n`-th root of unity `μ` to `μ ^ t`, then `σ ∘ χ = χ ^ t`: every value of `χ`
at a unit is a power of `μ`. -/
theorem ringHomComp_eq_pow {M R : Type*} [CommMonoid M] [CommRing R] [IsDomain R]
    {χ : MulChar M R} {n : ℕ} [NeZero n] (hχ : χ ^ n = 1) {μ : R} (hμ : IsPrimitiveRoot μ n)
    {σ : R →+* R} {t : ℕ} (hσ : σ μ = μ ^ t) : χ.ringHomComp σ = χ ^ t := by
  refine MulChar.ext fun u ↦ ?_
  rw [ringHomComp_apply, pow_apply_coe]
  exact hμ.map_eq_pow σ hσ <| by rw [← pow_apply_coe, hχ, one_apply_coe]

/-- The order of a character divides the exponent of `Mˣ`. -/
theorem orderOf_dvd_exponent {M R : Type*} [CommMonoid M] [CommMonoidWithZero R]
    (χ : MulChar M R) : orderOf χ ∣ Monoid.exponent Mˣ :=
  orderOf_dvd_of_pow_eq_one <| eq_one_iff.2 fun u ↦ by
    rw [pow_apply_coe, ← map_pow, ← Units.val_pow_eq_pow_val, Monoid.pow_exponent_eq_one,
      Units.val_one, map_one]

/-- A character that is injective on units has the exponent of `Mˣ` as its order. -/
theorem orderOf_eq_exponent_of_injective_toUnitHom {M R : Type*} [CommMonoid M]
    [CommMonoidWithZero R] {ω : MulChar M R} (hω : Function.Injective ω.toUnitHom) :
    orderOf ω = Monoid.exponent Mˣ := by
  refine Nat.dvd_antisymm ω.orderOf_dvd_exponent
    (Monoid.exponent_dvd_of_forall_pow_eq_one fun u ↦ hω <| Units.ext ?_)
  rw [map_pow, map_one, Units.val_pow_eq_pow_val, coe_toUnitHom, ← pow_apply_coe,
    pow_orderOf_eq_one, one_apply_coe, Units.val_one]

/-- The order of a character is the exponent of its image on units. -/
theorem orderOf_eq_exponent_range_toUnitHom {M R : Type*} [CommMonoid M] [CommMonoidWithZero R]
    (χ : MulChar M R) : orderOf χ = Monoid.exponent χ.toUnitHom.range := by
  rw [χ.toUnitHom.exponent_range_eq_orderOf, ← mulEquivToUnitHom.orderOf_eq χ,
    mulEquivToUnitHom_apply, ← toUnitHom_eq]

/-- On a commutative group with zero, a multiplicative character into a nontrivial commutative
monoid with zero is injective if and only if its restriction `toUnitHom` to units is injective. -/
theorem injective_iff_injective_toUnitHom {K R : Type*} [CommGroupWithZero K]
    [CommMonoidWithZero R] [Nontrivial R] {χ : MulChar K R} :
    Function.Injective χ ↔ Function.Injective χ.toUnitHom := by
  refine ⟨fun h u v huv ↦ Units.ext <| h <| by simpa using congrArg Units.val huv,
    fun h x y hxy ↦ ?_⟩
  have hzero : x = 0 ↔ y = 0 := by
    simp [← not_iff_not, ← isUnit_iff_ne_zero, ← χ.apply_eq_zero_iff, hxy]
  by_cases hx : x = 0
  · exact hx.trans (hzero.mp hx).symm
  · have hy : y ≠ 0 := mt hzero.mpr hx
    exact congrArg Units.val <| h <| Units.ext (u := χ.toUnitHom (Units.mk0 x hx))
      (v := χ.toUnitHom (Units.mk0 y hy)) (by simpa using hxy)

/-- A quadratic character takes the value `1` or `-1` at a unit. -/
theorem IsQuadratic.apply_eq_one_or_eq_neg_one {M R : Type*} [CommMonoid M] [CommRing R]
    {χ : MulChar M R} (hχ : χ.IsQuadratic) {a : M} (ha : IsUnit a) : χ a = 1 ∨ χ a = -1 := by
  rcases hχ a with h | h | h
  · exact Or.inl (h.trans (isUnit_zero_iff.mp (h ▸ ha.map χ)))
  · exact Or.inl h
  · exact Or.inr h

/-- In a ring where `2 = 0`, `1` and `-1` coincide, so every quadratic character is trivial. -/
theorem IsQuadratic.eq_one_of_two_eq_zero {M R : Type*} [CommMonoid M] [CommRing R]
    {χ : MulChar M R} (hχ : χ.IsQuadratic) (hR : (2 : R) = 0) : χ = 1 := by
  refine ext fun u ↦ ?_
  rcases hχ.apply_eq_one_or_eq_neg_one u.isUnit with h | h
  · rw [h, one_apply_coe]
  · rw [h, neg_eq_iff_add_eq_zero.mpr (one_add_one_eq_two.trans hR), one_apply_coe]

/-- The product of two quadratic characters is quadratic. -/
theorem IsQuadratic.mul {M R : Type*} [CommMonoid M] [CommRing R] {χ ψ : MulChar M R}
    (hχ : χ.IsQuadratic) (hψ : ψ.IsQuadratic) : (χ * ψ).IsQuadratic := by
  intro a
  rw [mul_apply]
  rcases hχ a with h | h | h <;> rcases hψ a with h' | h' | h' <;> simp [h, h']

/-- The trivial character is quadratic. -/
@[simp]
theorem isQuadratic_one {M R : Type*} [CommMonoid M] [CommRing R] :
    (1 : MulChar M R).IsQuadratic := by
  intro a
  by_cases ha : IsUnit a
  · exact Or.inr (Or.inl (one_apply ha))
  · exact Or.inl (map_nonunit 1 ha)

/-- A finite product of quadratic characters is quadratic. -/
theorem isQuadratic_prod {M R ι : Type*} [CommMonoid M] [CommRing R]
    {s : Finset ι} {χ : ι → MulChar M R} (hχ : ∀ i ∈ s, (χ i).IsQuadratic) :
    (∏ i ∈ s, χ i).IsQuadratic :=
  Finset.prod_induction χ IsQuadratic (fun _ _ ↦ IsQuadratic.mul) isQuadratic_one hχ

/-- A character satisfies `χ ^ d = 1` if and only if it is trivial on the `d`-th powers of units. -/
theorem pow_eq_one_iff_forall_mem_range_apply_eq_one {M R : Type*} [CommMonoid M]
    [CommMonoidWithZero R] (χ : MulChar M R) (d : ℕ) :
    χ ^ d = 1 ↔ ∀ h ∈ (powMonoidHom d : Mˣ →* Mˣ).range, χ h = 1 := by
  simp only [eq_one_iff, MonoidHom.mem_range, powMonoidHom_apply, forall_exists_index,
    forall_apply_eq_imp_iff, pow_apply_coe, Units.val_pow_eq_pow_val, map_pow]

/-- At a unit `v`, the inverse of a character takes the value `χ v⁻¹`, with the inverse in `Mˣ`. -/
theorem inv_apply_coe {M R : Type*} [CommMonoid M] [CommMonoidWithZero R] (χ : MulChar M R)
    (v : Mˣ) : χ⁻¹ v = χ ↑v⁻¹ := by
  have h : mulEquivToUnitHom χ⁻¹ v = mulEquivToUnitHom χ v⁻¹ := by
    simp only [map_inv, _root_.inv_apply]
  simpa only [mulEquivToUnitHom_apply, coe_equivToUnitHom] using congrArg Units.val h

/-- At a unit, the values of a character and of its inverse are inverse to each other. -/
theorem apply_mul_inv_apply_of_isUnit {M R : Type*} [CommMonoid M] [CommMonoidWithZero R]
    (χ : MulChar M R) {x : M} (hx : IsUnit x) : χ x * χ⁻¹ x = 1 := by
  rw [← mul_apply, mul_inv_cancel, one_apply hx]

/-- At a unit `v`, a finite product of characters takes the product of their values. At a
nonunit this fails for the empty product, the trivial character, which vanishes there. -/
theorem prod_apply_coe {M R ι : Type*} [CommMonoid M] [CommMonoidWithZero R] (s : Finset ι)
    (χ : ι → MulChar M R) (v : Mˣ) : (∏ i ∈ s, χ i) v = ∏ i ∈ s, χ i v := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [mul_apply, ih]

/-- A sum twisted by a multiplicative character only sees the units:
`∑ a, χ a * f a = ∑ u : Mˣ, χ u * f u`. -/
theorem sum_mul_eq_sum_units {M R : Type*} [CommMonoid M] [CommSemiring R] [Fintype M]
    [Fintype Mˣ] (χ : MulChar M R) (f : M → R) :
    ∑ a, χ a * f a = ∑ u : Mˣ, χ u * f u := by
  refine (Fintype.sum_of_injective Units.val Units.val_injective _ _
    (fun a ha ↦ ?_) fun _ ↦ rfl).symm
  rw [χ.map_nonunit fun h ↦ ha ⟨h.unit, h.unit_spec⟩, zero_mul]

/-- A nontrivial character sums to zero over a finite unit group, with values in any commutative
semiring in which nonzero factors right-cancel. -/
theorem sum_apply_units_eq_zero_of_ne_one {F K : Type*} [CommMonoid F] [Fintype Fˣ]
    [CommSemiring K] [IsRightCancelMulZero K] {χ : MulChar F K} (hχ : χ ≠ 1) :
    ∑ t : Fˣ, χ (t : F) = 0 := by
  -- Uses the unit-translation cancellation argument of Mathlib's `MulChar.sum_eq_zero_of_ne_one`.
  obtain ⟨b, hb⟩ := ne_one_iff.mp hχ
  refine eq_zero_of_mul_eq_self_left hb ?_
  simp only [Finset.mul_sum, ← map_mul, ← Units.val_mul]
  exact (Equiv.mulLeft b).bijective.sum_comp (fun t : Fˣ ↦ χ (t : F))

/-- A nontrivial character on a finite commutative monoid sums to zero when the target commutative
semiring admits right cancellation by nonzero elements. This weakens the target assumptions of
Mathlib's `MulChar.sum_eq_zero_of_ne_one` from an integral domain to a right-cancellative
commutative semiring. -/
theorem sum_eq_zero_of_ne_one_of_isRightCancelMulZero {R T : Type*} [CommMonoid R] [Fintype R]
    [CommSemiring T] [IsRightCancelMulZero T] {χ : MulChar R T} (hχ : χ ≠ 1) :
    ∑ x, χ x = 0 := by
  obtain ⟨u, hu⟩ := MulChar.ne_one_iff.mp hχ
  apply eq_zero_of_mul_eq_self_left hu
  simpa only [Finset.mul_sum, ← map_mul] using u.mulLeft_bijective.sum_comp χ

/-- The sum of a character over a finite commutative monoid `M` is the cast of the number of
units of `M` for the trivial character and zero otherwise, with values in any commutative semiring
in which nonzero factors right-cancel. This combines the trivial and nontrivial cases of character
sums into one statement. -/
@[simp]
theorem sum_eq_ite {M R : Type*} [CommMonoid M] [Fintype M] [CommSemiring R]
    [IsRightCancelMulZero R] (χ : MulChar M R) [Decidable (χ = 1)] :
    ∑ a, χ a = if χ = 1 then (Nat.card Mˣ : R) else 0 := by
  classical
  split_ifs with hχ
  · subst hχ
    simpa [Nat.card_eq_fintype_card] using sum_mul_eq_sum_units (1 : MulChar M R) (fun _ ↦ 1)
  · exact sum_eq_zero_of_ne_one_of_isRightCancelMulZero hχ

/-- A nontrivial character with values in a right-cancellative commutative semiring sums to zero
against any dilation: `∑ u, χ (a * u) = 0`. -/
theorem sum_apply_mul_eq_zero_of_ne_one {M R : Type*} [CommMonoid M] [Fintype M] [CommSemiring R]
    [IsRightCancelMulZero R] {χ : MulChar M R} (hχ : χ ≠ 1) (a : M) : ∑ u, χ (a * u) = 0 := by
  simp only [map_mul, ← Finset.mul_sum, sum_eq_zero_of_ne_one_of_isRightCancelMulZero hχ, mul_zero]

/-- A nontrivial character of a finite commutative ring with values in a right-cancellative
commutative semiring sums to zero against any translation: `∑ u, χ (u + a) = 0`. -/
theorem sum_apply_add_eq_zero_of_ne_one {R R' : Type*} [CommRing R] [Fintype R] [CommSemiring R']
    [IsRightCancelMulZero R'] {χ : MulChar R R'} (hχ : χ ≠ 1) (a : R) : ∑ u, χ (u + a) = 0 :=
  (Equiv.sum_comp (Equiv.addRight a) χ).trans (sum_eq_zero_of_ne_one_of_isRightCancelMulZero hχ)

/-- A nontrivial character of a finite commutative ring with values in a right-cancellative
commutative semiring sums to zero against any translation, in subtraction form:
`∑ u, χ (u - a) = 0`. -/
theorem sum_apply_sub_eq_zero_of_ne_one {R R' : Type*} [CommRing R] [Fintype R] [CommSemiring R']
    [IsRightCancelMulZero R'] {χ : MulChar R R'} (hχ : χ ≠ 1) (a : R) : ∑ u, χ (u - a) = 0 :=
  (Equiv.sum_comp (Equiv.subRight a) χ).trans (sum_eq_zero_of_ne_one_of_isRightCancelMulZero hχ)

/-- **Scaling the shift of a convolution.** On a finite commutative ring, for a unit `u` and any
`t`, `∑ x, χ x ψ (u t - x) = (χ ψ)(u) ∑ x, χ x ψ (t - x)`, by the substitution `x = u y`. This is
the two-character case of `TauCeti.multiJacobiSum_mul_of_isUnit`, with values in a commutative
semiring. -/
theorem sum_mul_apply_mul_sub_eq {F R : Type*} [CommRing F] [Fintype F] [CommSemiring R]
    (χ ψ : MulChar F R) (u : Fˣ) (t : F) :
    ∑ x, χ x * ψ (u * t - x) = (χ * ψ) u * ∑ x, χ x * ψ (t - x) := by
  rw [Finset.mul_sum,
    ← Fintype.sum_bijective ((u : F) * ·) u.mulLeft_bijective _ _ fun _ ↦ rfl]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_sub, map_mul, map_mul, mul_apply]
  ring

/-- With values in a commutative group with zero, an integer power of a character takes the
integer power of its value at a unit: `(χ ^ n) a = χ a ^ n`. Mathlib's `MulChar.zpow_apply_coe`
instead moves the power onto the unit, `(χ ^ n) a = χ (a ^ n)`. -/
theorem zpow_apply_coe_eq_zpow {R R' : Type*} [CommMonoid R] [CommGroupWithZero R']
    (χ : MulChar R R') (n : ℤ) (a : Rˣ) : (χ ^ n) a = χ a ^ n := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simp [inv_apply_eq_inv, pow_apply_coe]

/-- The values of a multiplicative character of a monoid with finitely many units are algebraic
integers: `0` at nonunits and roots of unity at units. -/
theorem isIntegral_apply {M R : Type*} [CommMonoid M] [Finite Mˣ] [CommRing R]
    (χ : MulChar M R) (x : M) : IsIntegral ℤ (χ x) := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    simpa using χ.toUnitHom.isIntegral_coe_apply u
  · rw [map_nonunit χ hx]
    exact isIntegral_zero

/-- A product of character values `∏ j ∈ s, χ j (y j)` vanishes when `∏ j ∈ s, y j = 0`:
in a nontrivial commutative monoid with zero, `0` is not a unit, so some `y j` is a nonunit
where its character vanishes. -/
theorem prod_apply_eq_zero_of_prod_eq_zero {M R ι : Type*} [CommMonoidWithZero M] [Nontrivial M]
    [CommMonoidWithZero R] {s : Finset ι} (χ : ι → MulChar M R) {y : ι → M}
    (hy : ∏ j ∈ s, y j = 0) : ∏ j ∈ s, χ j (y j) = 0 := by
  have ⟨j, hj, hju⟩ : ∃ j ∈ s, ¬ IsUnit (y j) := by
    by_contra! h
    exact not_isUnit_zero (hy ▸ IsUnit.prod_iff.mpr h)
  exact Finset.prod_eq_zero hj ((χ j).map_nonunit hju)

/-- The restriction of a multiplicative character to the units, as a monoid homomorphism, takes
the values of the character. -/
@[simp] theorem coe_comp_coeHom_apply {M R : Type*} [CommMonoid M] [CommMonoidWithZero R]
    (χ : MulChar M R) (u : Mˣ) :
    ((χ : M →* R).comp (Units.coeHom M)) u = χ u :=
  rfl

/-- A multiplicative character of a finite commutative group with zero (in particular, a finite
field) with `q` elements satisfies `χ ^ (q - 1) = 1`, as the unit group has `q - 1` elements. -/
theorem pow_card_sub_one_eq_one {F R : Type*} [CommGroupWithZero F] [Fintype F]
    [CommMonoidWithZero R] (χ : MulChar F R) : χ ^ (Fintype.card F - 1) = 1 := by
  classical
  rw [← Fintype.card_units]
  exact χ.pow_card_eq_one

section Transport

variable {R S R' R'' F : Type*} [CommMonoid R] [CommMonoid S] [CommMonoidWithZero R']
  [CommMonoidWithZero R''] [FunLike F R' R''] [MulHomClass F R' R''] {f : F}
  {χ : MulChar R R'} {χ' : MulChar S R''}

/-- If a multiplicative map `f` of the coefficients satisfies `f (χ a) = χ' b`, then
`f (χ⁻¹ a) = χ'⁻¹ b`. -/
theorem map_inv_apply_of_map_apply {a : R} {b : S} (h : f (χ a) = χ' b) :
    f (χ⁻¹ a) = χ'⁻¹ b := by
  -- `χ' b = f (χ a)` and `f (χ⁻¹ a)` satisfy the regular-inverse identities `h1` and `h2`,
  -- pinning `f (χ⁻¹ a)` to `χ'⁻¹ b` at a unit `b` and forcing both to `0` at a nonunit `b`.
  have h1 : χ' b * f (χ⁻¹ a) * χ' b = χ' b := by
    rw [← h, ← map_mul, ← map_mul, ← mul_apply, ← mul_apply, mul_inv_cancel, one_mul]
  have h2 : f (χ⁻¹ a) * χ' b * f (χ⁻¹ a) = f (χ⁻¹ a) := by
    rw [← h, ← map_mul, ← map_mul, ← mul_apply, ← mul_apply, inv_mul_cancel, one_mul]
  by_cases hb : IsUnit b
  · have hxy : χ' b * f (χ⁻¹ a) = 1 :=
      (hb.map χ').mul_right_cancel (by rwa [one_mul])
    rw [inv_apply_eq_inv χ', ← Ring.inverse_mul_cancel_left _ (f (χ⁻¹ a)) (hb.map χ'), hxy,
      mul_one]
  · rw [map_nonunit _ hb, mul_zero, zero_mul] at h2
    rw [← h2, map_nonunit _ hb]

/-- If a multiplicative map `f` of the coefficients satisfies `f (χ a) = χ' b`, then
`f ((χ ^ n) a) = (χ' ^ n) b` for every `n : ℕ`. -/
theorem map_pow_apply_of_map_apply {a : R} {b : S} (h : f (χ a) = χ' b) (n : ℕ) :
    f ((χ ^ n) a) = (χ' ^ n) b := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← inv_mul χ, ← inv_mul χ', mul_apply, mul_apply, map_mul,
      map_inv_apply_of_map_apply h, h]
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_apply, mul_apply, map_mul, ih, h]

end Transport

end MulChar

namespace TauCeti

/-- **Dedekind linear independence for multiplicative characters.** Distinct multiplicative
characters of a commutative monoid `M` with values in a commutative ring without zero divisors
are linearly independent as functions on `Mˣ`. This lifts Mathlib's
`linearIndependent_monoidHom` from `Mˣ →* R` to `MulChar M R`. -/
theorem linearIndependent_mulChar_apply_units (M R : Type*) [CommMonoid M] [CommRing R]
    [NoZeroDivisors R] :
    LinearIndependent R (fun (χ : MulChar M R) (u : Mˣ) ↦ χ u) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact linearIndependent_iff'.2 fun _ _ _ _ _ ↦ Subsingleton.elim _ _
  have : IsDomain R := NoZeroDivisors.to_isDomain R
  exact (linearIndependent_monoidHom Mˣ R).comp
    (fun χ : MulChar M R ↦ (χ : M →* R).comp (Units.coeHom M))
    (fun _ _ h ↦ MulChar.ext fun u ↦ by
      simpa only [MulChar.coe_comp_coeHom_apply] using DFunLike.congr_fun h u)

end TauCeti
