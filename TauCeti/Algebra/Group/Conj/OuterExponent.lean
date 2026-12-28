/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Conj.CoprimePow
public import TauCeti.Data.ZMod.Units

/-!
# The outer exponent of a monoid

Let `M` be a monoid of exponent `d`. Powering descends to the conjugacy classes of `M`
(`ConjClasses.pow`), and `C ^ a` depends only on `a` modulo `d`
(`ConjClasses.pow_eq_pow_of_modEq`). So the numbers prime to `d`, that is the units of `ℤ/d`, act
on the conjugacy classes by `[h] ↦ [h ^ a]`. The **outer exponent** of `M` is the least positive
divisor `e` of `d` such that this action factors through the reduction `(ℤ/d)ˣ → (ℤ/e)ˣ`: numbers
prime to `d` and congruent modulo `e` give the same power of every class. This is Definition 3.2
of Harpaz–Wittenberg, who use it to say when a class of a finite group is sent to a prescribed
power by an outer action through the cyclotomic character.

The outer exponent depends on the conjugacy classes, not only on the element orders. The cyclic
group of order `4` and the quaternion group both have exponent `4`; inversion fixes every class
of the quaternion group, so its outer exponent is `1`, while that of the cyclic group is `4`.
For an elementary abelian `2`-group the outer exponent `1` is smaller than the exponent `2`.

## Main definitions

* `TauCeti.IsConjPowModulus M e`: powers of the conjugacy classes of `M` by numbers prime to the
  exponent depend only on the residue of the power modulo `e`.
* `TauCeti.outerExponent M`: the least positive divisor of `Monoid.exponent M` with this property.

## Main statements

* `TauCeti.isConjPowModulus_iff` and `TauCeti.IsConjPowModulus.pow_eq_pow`: the definition
  unfolded, and its use on a class.
* `TauCeti.isConjPowModulus_exponent`: the exponent itself is a modulus.
* `TauCeti.IsConjPowModulus.of_exponent_eq_zero`: when the exponent is `0`, every `e` is a
  modulus, so the outer exponent is `1` (`TauCeti.outerExponent_eq_one_of_exponent_eq_zero`).
* `TauCeti.IsConjPowModulus.gcd`: the moduli are closed under `gcd`. The proof lifts a residue
  class prime to a divisor of `d` to a number prime to `d`
  (`Nat.Coprime.exists_coprime_modEq`).
* `TauCeti.outerExponent_dvd_iff`: the moduli are exactly the multiples of the outer exponent. In
  particular the outer exponent is a modulus (`TauCeti.isConjPowModulus_outerExponent`), divides
  the exponent (`TauCeti.outerExponent_dvd_exponent`) and is at most every positive modulus
  (`TauCeti.outerExponent_le`).
* `ConjClasses.pow_eq_pow_of_modEq_outerExponent`: powers by numbers prime to the exponent that are
  congruent modulo the outer exponent agree on every class.
* `TauCeti.isConjPowModulus_iff_pow_eq_self`: `e` is a modulus exactly when every power `a` prime
  to the exponent with `a ≡ 1 [MOD e]` fixes every class. For `e` dividing the exponent, this says
  that the action factors through the reduction `(ℤ/d)ˣ → (ℤ/e)ˣ`.
* `TauCeti.outerExponent_eq_of_mulEquiv`: isomorphic monoids have the same outer exponent.
* `TauCeti.isConjPowModulus_iff_pow_eq_pow`: in a commutative monoid the moduli are read on
  elements rather than classes.
* `TauCeti.outerExponent_eq_one_of_isConjPowModulus_two`: the outer exponent is `1` when `2` is a
  modulus, in particular when the exponent divides `2`
  (`TauCeti.outerExponent_eq_one_of_exponent_dvd_two`).

## Implementation notes

The powers are natural numbers prime to the exponent rather than units of `ZMod`, matching the
`Nat.ModEq` form of `ConjClasses.pow_eq_pow_of_modEq`. When the exponent is `0`, only `1` is prime
to it, so every `e` is a modulus and the outer exponent is `1`; the statements below need no
finiteness hypothesis.

## References

* Y. Harpaz, O. Wittenberg, *The Massey vanishing conjecture for number fields*, Duke Math. J.
  172 (2023), 1–41; arXiv:1904.06512v2, Definition 3.2, p. 9.
-/

public section

open Monoid

namespace TauCeti

variable (M : Type*) [Monoid M]

/-- `e` is a **modulus for the powering of conjugacy classes** of `M`: for natural numbers `a`
and `b` prime to the exponent of `M` with `a ≡ b [MOD e]`, every conjugacy class `C` has
`C ^ a = C ^ b`. For `e` dividing the exponent `d`, this says that the action of `(ℤ/d)ˣ` on the
conjugacy classes by powering factors through the reduction `(ℤ/d)ˣ → (ℤ/e)ˣ`
(`TauCeti.isConjPowModulus_iff_pow_eq_self`). -/
def IsConjPowModulus (e : ℕ) : Prop :=
  ∀ ⦃a b : ℕ⦄, a.Coprime (exponent M) → b.Coprime (exponent M) → a ≡ b [MOD e] →
    ∀ C : ConjClasses M, C ^ a = C ^ b

/-- The **outer exponent** of `M` (Harpaz–Wittenberg, Definition 3.2): the least positive divisor
`e` of the exponent of `M` such that powering the conjugacy classes by numbers prime to the
exponent depends only on the residue of the power modulo `e`. The exponent itself is such a
divisor, and when the exponent is `0` the outer exponent is `1`. -/
noncomputable def outerExponent : ℕ :=
  sInf {e : ℕ | 0 < e ∧ e ∣ exponent M ∧ IsConjPowModulus M e}

variable {M}

/-- Unfolding `TauCeti.IsConjPowModulus`. -/
theorem isConjPowModulus_iff {e : ℕ} :
    IsConjPowModulus M e ↔
      ∀ ⦃a b : ℕ⦄, a.Coprime (exponent M) → b.Coprime (exponent M) → a ≡ b [MOD e] →
        ∀ C : ConjClasses M, C ^ a = C ^ b :=
  Iff.rfl

/-- Powers by numbers prime to the exponent that are congruent modulo a modulus `e` agree on every
conjugacy class. -/
theorem IsConjPowModulus.pow_eq_pow {e : ℕ} (h : IsConjPowModulus M e) (C : ConjClasses M)
    {a b : ℕ} (ha : a.Coprime (exponent M)) (hb : b.Coprime (exponent M)) (hab : a ≡ b [MOD e]) :
    C ^ a = C ^ b :=
  h ha hb hab C

/-- A multiple of a modulus for the powering of conjugacy classes is again one. -/
theorem IsConjPowModulus.of_dvd {e e' : ℕ} (h : IsConjPowModulus M e) (he : e ∣ e') :
    IsConjPowModulus M e' :=
  fun _ _ ha hb hab ↦ h ha hb (hab.of_dvd he)

variable (M) in
/-- The exponent is a modulus for the powering of conjugacy classes. -/
@[simp]
theorem isConjPowModulus_exponent : IsConjPowModulus M (exponent M) :=
  fun _ _ _ _ hab C ↦ C.pow_eq_pow_of_modEq hab

/-- When the exponent is `0`, only `1` is prime to it, so every `e` is a modulus. -/
theorem IsConjPowModulus.of_exponent_eq_zero (hd : exponent M = 0) (e : ℕ) :
    IsConjPowModulus M e := by
  intro a b ha hb _ _
  rw [hd, Nat.coprime_zero_right] at ha hb
  rw [ha, hb]

/-- A modulus `e` stays a modulus after taking its `gcd` with the exponent `d`: a number `c` with
`c ≡ a [MOD d]` and `c ≡ b [MOD e]` links `C ^ a` to `C ^ b`. -/
private theorem IsConjPowModulus.gcd_exponent {e : ℕ} (h : IsConjPowModulus M e) :
    IsConjPowModulus M (e.gcd (exponent M)) := by
  intro a b ha hb hab C
  rw [Nat.gcd_comm] at hab
  obtain ⟨c, hca, hcb⟩ := Nat.chineseRemainder' hab
  have hc : c.Coprime (exponent M) := by
    rw [Nat.Coprime, hca.gcd_eq]
    exact ha
  rw [C.pow_eq_pow_of_modEq hca.symm]
  exact h hc hb hcb C

/-- Two moduli dividing a nonzero exponent `d` have a `gcd` that is again a modulus: for `a ≡ b`
modulo the `gcd`, a number prime to `d` congruent to `a` modulo `e₁` and to `b` modulo `e₂` links
`C ^ a` to `C ^ b`. -/
private theorem IsConjPowModulus.gcd_of_dvd {e₁ e₂ : ℕ} (h₁ : IsConjPowModulus M e₁)
    (h₂ : IsConjPowModulus M e₂) (he₁ : e₁ ∣ exponent M) (he₂ : e₂ ∣ exponent M)
    (hd : exponent M ≠ 0) : IsConjPowModulus M (e₁.gcd e₂) := by
  intro a b ha hb hab C
  obtain ⟨k, hka, hkb⟩ := Nat.chineseRemainder' hab
  -- `k` is prime to `e₁` and to `e₂`, hence to their least common multiple.
  have hk₁ : k.Coprime e₁ := by
    rw [Nat.Coprime, hka.gcd_eq]
    exact ha.coprime_dvd_right he₁
  have hk₂ : k.Coprime e₂ := by
    rw [Nat.Coprime, hkb.gcd_eq]
    exact hb.coprime_dvd_right he₂
  have hk : k.Coprime (e₁.lcm e₂) :=
    (Nat.Coprime.mul_right hk₁ hk₂).coprime_dvd_right (Nat.lcm_dvd_mul e₁ e₂)
  obtain ⟨c, hc, hck⟩ := hk.exists_coprime_modEq hd
  exact (h₁ ha hc ((hck.of_dvd (Nat.dvd_lcm_left e₁ e₂)).trans hka).symm C).trans
    (h₂ hc hb ((hck.of_dvd (Nat.dvd_lcm_right e₁ e₂)).trans hkb) C)

/-- **The moduli for the powering of conjugacy classes are closed under `gcd`.** -/
theorem IsConjPowModulus.gcd {e₁ e₂ : ℕ} (h₁ : IsConjPowModulus M e₁)
    (h₂ : IsConjPowModulus M e₂) : IsConjPowModulus M (e₁.gcd e₂) := by
  rcases eq_or_ne (exponent M) 0 with hd | hd
  · exact IsConjPowModulus.of_exponent_eq_zero hd _
  refine (h₁.gcd_exponent.gcd_of_dvd h₂.gcd_exponent (Nat.gcd_dvd_right _ _)
    (Nat.gcd_dvd_right _ _) hd).of_dvd ?_
  exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
    ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))

/-- The outer exponent is at most every positive divisor of the exponent that is a modulus for
the powering of conjugacy classes. -/
private theorem outerExponent_le_of_dvd {e : ℕ} (he : 0 < e) (hd : e ∣ exponent M)
    (h : IsConjPowModulus M e) : outerExponent M ≤ e := by
  rw [outerExponent]
  exact Nat.sInf_le ⟨he, hd, h⟩

/-- The outer exponent is a positive divisor of the exponent and a modulus for the powering of
conjugacy classes. -/
private theorem outerExponent_mem :
    0 < outerExponent M ∧ outerExponent M ∣ exponent M ∧
      IsConjPowModulus M (outerExponent M) := by
  rw [outerExponent]
  refine Nat.sInf_mem (s := {e : ℕ | 0 < e ∧ e ∣ exponent M ∧ IsConjPowModulus M e}) ?_
  rcases eq_or_ne (exponent M) 0 with hd | hd
  · exact ⟨1, Nat.one_pos, one_dvd _, IsConjPowModulus.of_exponent_eq_zero hd 1⟩
  · exact ⟨exponent M, Nat.pos_of_ne_zero hd, dvd_rfl, isConjPowModulus_exponent M⟩

variable (M) in
/-- The outer exponent is positive. -/
theorem outerExponent_pos : 0 < outerExponent M :=
  outerExponent_mem.1

variable (M) in
/-- **The outer exponent divides the exponent.** -/
@[simp]
theorem outerExponent_dvd_exponent : outerExponent M ∣ exponent M :=
  outerExponent_mem.2.1

variable (M) in
/-- **The outer exponent is a modulus for the powering of conjugacy classes.** -/
@[simp]
theorem isConjPowModulus_outerExponent : IsConjPowModulus M (outerExponent M) :=
  outerExponent_mem.2.2

/-- **The moduli for the powering of conjugacy classes are the multiples of the outer
exponent.** -/
theorem outerExponent_dvd_iff {e : ℕ} : outerExponent M ∣ e ↔ IsConjPowModulus M e := by
  refine ⟨(isConjPowModulus_outerExponent M).of_dvd, fun h ↦ ?_⟩
  -- `gcd (outerExponent M) e` is a positive divisor of the exponent and a modulus, so it is at
  -- least the outer exponent, which it divides.
  have hpos := outerExponent_pos M
  have hle : outerExponent M ≤ (outerExponent M).gcd e :=
    outerExponent_le_of_dvd (Nat.gcd_pos_of_pos_left e hpos)
      ((Nat.gcd_dvd_left _ _).trans (outerExponent_dvd_exponent M))
      ((isConjPowModulus_outerExponent M).gcd h)
  rw [← Nat.le_antisymm (Nat.le_of_dvd hpos (Nat.gcd_dvd_left _ e)) hle]
  exact Nat.gcd_dvd_right _ e

/-- **Minimality of the outer exponent:** it is at most every positive modulus for the powering
of conjugacy classes. -/
theorem outerExponent_le {e : ℕ} (he : 0 < e) (h : IsConjPowModulus M e) :
    outerExponent M ≤ e :=
  Nat.le_of_dvd he (outerExponent_dvd_iff.mpr h)

/-- The outer exponent is `1` exactly when `1` is a modulus for the powering of conjugacy
classes, that is, when every power prime to the exponent fixes every conjugacy class. -/
theorem outerExponent_eq_one_iff : outerExponent M = 1 ↔ IsConjPowModulus M 1 := by
  rw [← outerExponent_dvd_iff, Nat.dvd_one]

/-- The outer exponent is `1` when the exponent is `0`. -/
theorem outerExponent_eq_one_of_exponent_eq_zero (h : exponent M = 0) : outerExponent M = 1 :=
  outerExponent_eq_one_iff.mpr (.of_exponent_eq_zero h 1)

/-- **Moduli through the classes fixed by powering.** `e` is a modulus for the powering of
conjugacy classes exactly when every power `a` prime to the exponent with `a ≡ 1 [MOD e]` fixes
every conjugacy class. For `e` dividing the exponent `d`, this says that the action of `(ℤ/d)ˣ`
factors through the reduction `(ℤ/d)ˣ → (ℤ/e)ˣ`. -/
theorem isConjPowModulus_iff_pow_eq_self {e : ℕ} :
    IsConjPowModulus M e ↔
      ∀ ⦃a : ℕ⦄, a.Coprime (exponent M) → a ≡ 1 [MOD e] → ∀ C : ConjClasses M, C ^ a = C := by
  refine ⟨fun h a ha hae C ↦ (h ha (Nat.coprime_one_left _) hae C).trans C.pow_one,
    fun h a b ha hb hab C ↦ ?_⟩
  -- With `b'` an inverse of `b` modulo the exponent `d`, the power `a b'` fixes every class: it
  -- agrees modulo `d` with some `c ≡ 1 [MOD e]`. Then `C ^ a = (C ^ b) ^ (a b') = C ^ b`.
  set b' := ((b : ZMod (exponent M))⁻¹).val
  have hbb' : b * b' ≡ 1 [MOD exponent M] := ZMod.mul_val_inv_modEq_one hb
  have hb' : b'.Coprime (exponent M) :=
    Nat.coprime_of_mul_modEq_one b (by rwa [mul_comm] at hbb')
  have hab' : a * b' ≡ 1 [MOD (exponent M).gcd e] :=
    ((hab.of_dvd (Nat.gcd_dvd_right _ e)).mul_right b').trans
      (hbb'.of_dvd (Nat.gcd_dvd_left _ e))
  obtain ⟨c, hca, hce⟩ := Nat.chineseRemainder' hab'
  have hc : c.Coprime (exponent M) := by
    rw [Nat.Coprime, hca.gcd_eq]
    exact Nat.coprime_mul_iff_left.mpr ⟨ha, hb'⟩
  have hfix (D : ConjClasses M) : D ^ (a * b') = D :=
    (D.pow_eq_pow_of_modEq hca.symm).trans (h hc hce D)
  calc C ^ a = C ^ (b * (a * b')) :=
        C.pow_eq_pow_of_modEq (by simpa [mul_left_comm, mul_comm] using (hbb'.mul_left a).symm)
    _ = C ^ b := by rw [← ConjClasses.pow_mul, hfix]

/-- The outer exponent is `1` when `2` is a modulus for the powering of conjugacy classes. If the
exponent is even, every number prime to it is odd, hence congruent to `1` modulo `2`; if it is
odd, the modulus `gcd 2 (exponent M)` is `1`. -/
theorem outerExponent_eq_one_of_isConjPowModulus_two (h : IsConjPowModulus M 2) :
    outerExponent M = 1 := by
  rw [outerExponent_eq_one_iff]
  rcases Nat.even_or_odd (exponent M) with he | ho
  · refine isConjPowModulus_iff_pow_eq_self.mpr fun a ha _ C ↦ ?_
    have ha2 : a ≡ 1 [MOD 2] :=
      Nat.odd_iff.mp (Nat.coprime_two_right.mp (ha.coprime_dvd_right he.two_dvd))
    exact isConjPowModulus_iff_pow_eq_self.mp h ha ha2 C
  · have h1 : Nat.gcd 2 (exponent M) = 1 := Nat.coprime_two_left.mpr ho
    exact h1 ▸ h.gcd (isConjPowModulus_exponent M)

/-- The outer exponent is `1` when the exponent divides `2`: every number prime to the exponent is
then congruent to `1` modulo the exponent. -/
theorem outerExponent_eq_one_of_exponent_dvd_two (h : exponent M ∣ 2) : outerExponent M = 1 :=
  outerExponent_eq_one_of_isConjPowModulus_two ((isConjPowModulus_exponent M).of_dvd h)

/-- **Moduli in a commutative monoid.** The conjugacy classes of a commutative monoid are its
elements, so `e` is a modulus exactly when powers by numbers prime to the exponent that are
congruent modulo `e` agree on every element. -/
theorem isConjPowModulus_iff_pow_eq_pow {M : Type*} [CommMonoid M] {e : ℕ} :
    IsConjPowModulus M e ↔
      ∀ ⦃a b : ℕ⦄, a.Coprime (exponent M) → b.Coprime (exponent M) → a ≡ b [MOD e] →
        ∀ g : M, g ^ a = g ^ b := by
  simp only [IsConjPowModulus, ConjClasses.forall_isConj, ConjClasses.mk_pow,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_iff_eq]

/-- A modulus for the powering of conjugacy classes of `M` is one for every monoid isomorphic
to `M`. -/
private theorem IsConjPowModulus.of_mulEquiv {N : Type*} [Monoid N] {e : ℕ}
    (h : IsConjPowModulus M e) (f : M ≃* N) : IsConjPowModulus N e := by
  intro a b ha hb hab C
  rw [← exponent_eq_of_mulEquiv f] at ha hb
  obtain ⟨C, rfl⟩ := f.conjClassesEquiv.surjective C
  rw [← f.conjClassesEquiv_pow, ← f.conjClassesEquiv_pow, h ha hb hab C]

/-- Isomorphic monoids have the same moduli for the powering of conjugacy classes. -/
theorem isConjPowModulus_iff_of_mulEquiv {N : Type*} [Monoid N] (f : M ≃* N) {e : ℕ} :
    IsConjPowModulus M e ↔ IsConjPowModulus N e :=
  ⟨fun h ↦ h.of_mulEquiv f, fun h ↦ h.of_mulEquiv f.symm⟩

/-- **Isomorphic monoids have the same outer exponent.** -/
theorem outerExponent_eq_of_mulEquiv {N : Type*} [Monoid N] (f : M ≃* N) :
    outerExponent M = outerExponent N :=
  Nat.dvd_antisymm
    (outerExponent_dvd_iff.mpr ((isConjPowModulus_iff_of_mulEquiv f).mpr
      (isConjPowModulus_outerExponent N)))
    (outerExponent_dvd_iff.mpr ((isConjPowModulus_iff_of_mulEquiv f).mp
      (isConjPowModulus_outerExponent M)))

end TauCeti

namespace ConjClasses

variable {M : Type*} [Monoid M]

/-- **Powering factors through the outer exponent.** Powers by numbers prime to the exponent
that are congruent modulo the outer exponent agree on every conjugacy class. -/
theorem pow_eq_pow_of_modEq_outerExponent (C : ConjClasses M) {a b : ℕ}
    (ha : a.Coprime (Monoid.exponent M)) (hb : b.Coprime (Monoid.exponent M))
    (h : a ≡ b [MOD TauCeti.outerExponent M]) : C ^ a = C ^ b :=
  (TauCeti.isConjPowModulus_outerExponent M).pow_eq_pow C ha hb h

end ConjClasses
