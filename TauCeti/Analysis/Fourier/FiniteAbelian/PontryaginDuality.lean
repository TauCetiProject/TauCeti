/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.Data.ZMod.MulCastHom
public import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.Algebra.Group.AddChar.Equiv
import TauCeti.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# The standard pairing on `ℤ/n`, and the characters of a finite ring

Mathlib's `AddChar.zmodHom` indexes the circle-valued characters of `ZMod n` by `ZMod n` itself,
`a ↦ (b ↦ e(a b / n))` with `e(x) = exp(2 π i x)`. This file writes it multiplicatively, as a
pairing `TauCeti.zmodPairing n` on `Multiplicative (ZMod n)` that is a monoid homomorphism in each
variable, the form in which it can be composed with group homomorphisms into
`Multiplicative (ZMod n)`, such as discrete logarithms.

Over a finite commutative ring `R`, a primitive additive character `ψ` parametrizes all
characters with values in `ℂ` (or any `RCLike` field) in the same way: `a ↦ ψ.mulShift a` is an
isomorphism of `R` onto its character group, since it is a bijection
(`AddChar.IsPrimitive.bijective_mulShift`, for values in any domain). The primitive characters are
exactly the shifts by units (`AddChar.IsPrimitive.existsUnique_units_mulShift_eq`). Over a finite
field, where every nontrivial character is primitive, every additive character is thus a shift of
any fixed nontrivial one.

## Main definitions

* `TauCeti.zmodPairing n`: the pairing `(a, b) ↦ e(a b / n)` on `Multiplicative (ZMod n)`.
* `AddChar.IsPrimitive.mulShiftAddEquiv`: for a primitive character `ψ` of a finite ring `R`, the
  isomorphism `a ↦ ψ.mulShift a` of `R` onto its character group.

## Main results

* `AddChar.sum_sum_apply_eq_card_mul_card_filter`: character orthogonality summed over a finset,
  `∑ ψ : AddChar G ℂ, ∑ t ∈ s, ψ (f t) = |G| · #{t ∈ s | f t = 0}`.
* `AddChar.circleEquivComplex_apply`, `AddChar.coe_circleEquivComplex_symm_apply`: Mathlib's
  identification `AddChar.circleEquivComplex` of circle-valued and complex characters of a finite
  group preserves values.
* `AddChar.image_apply_of_forall_mem_zmultiples`: if `g` generates a finite group `A`, the
  nontrivial complex characters of `A` take at `g` the values `exp (2πik/|A|)` with `|A| ∤ k`;
  `AddChar.image_apply_add_apply_neg_of_forall_mem_zmultiples` is the corresponding statement for
  `ψ g + ψ (-g) = 2 cos (2πk/|A|)`.
* `AddChar.zmod_apply`: `AddChar.zmod n a b = ZMod.toCircle (a * b)`.
* `TauCeti.zmodPairing_apply`: `zmodPairing n a b = ZMod.toCircle (a b)`.
* `TauCeti.zmodPairing_comm`: the pairing is symmetric.
* `TauCeti.zmodPairing_eq_one_iff`: `e(a b / n) = 1` exactly when `a b = 0`; taking `b = 1`,
  the pairing is nondegenerate.
* `AddChar.IsPrimitive.existsUnique_mulShift_eq`: every character is the shift of a given
  primitive character by exactly one element.
-/

public section

open Multiplicative AddChar

/-- The character `AddChar.zmod n a` of `ZMod n` takes the value `ZMod.toCircle (a * b)` at `b`. -/
theorem AddChar.zmod_apply (n : ℕ) [NeZero n] (a b : ZMod n) :
    zmod n a b = ZMod.toCircle (a * b) := by
  simp [zmod, ZMod.toCircle, AddCircle.toCircle_addChar]

namespace TauCeti

variable (n : ℕ) [NeZero n]

/-- **The standard pairing on `ℤ/n`**, `(a, b) ↦ e(a b / n)`: Mathlib's `AddChar.zmodHom` written
multiplicatively, as a monoid homomorphism in each variable. -/
noncomputable def zmodPairing :
    Multiplicative (ZMod n) →* Multiplicative (ZMod n) →* Circle :=
  toMonoidHomMulEquiv.toMonoidHom.comp (zmodHom (n := n)).toMonoidHom

/-- The standard pairing on `ℤ/n` evaluates to `e(a b / n)`, that is,
`zmodPairing n a b = ZMod.toCircle (a b)`. -/
theorem zmodPairing_apply (a b : Multiplicative (ZMod n)) :
    zmodPairing n a b = ZMod.toCircle (a.toAdd * b.toAdd) := by
  -- `zmodPairing n a b` is by definition `AddChar.zmod n a.toAdd b.toAdd`.
  exact zmod_apply n a.toAdd b.toAdd

/-- The standard pairing on `ℤ/n` is symmetric. -/
theorem zmodPairing_comm (a b : Multiplicative (ZMod n)) :
    zmodPairing n a b = zmodPairing n b a := by
  rw [zmodPairing_apply, zmodPairing_apply, mul_comm]

/-- The standard pairing on `ℤ/n` is trivial exactly on the pairs with zero product:
`e(a b / n) = 1` if and only if `a b = 0` in `ZMod n`. Taking `b = 1` shows that **the pairing is
nondegenerate**: pairing with the generator `1` is trivial only at the identity. -/
@[simp]
theorem zmodPairing_eq_one_iff (a b : Multiplicative (ZMod n)) :
    zmodPairing n a b = 1 ↔ a.toAdd * b.toAdd = 0 := by
  rw [zmodPairing_apply]
  exact ZMod.injective_toCircle.eq_iff' (map_zero_eq_one _)

variable {n} in
/-- The dual of the inclusion of a cyclic group of order `m` into one of order `n`
is reduction of residues modulo `m`. The inclusion multiplies a representative by `n / m`. -/
theorem zmodPairing_mulCastHom {m : ℕ} [NeZero m] (h : m ∣ n)
    (a : ZMod n) (b : ZMod m) :
    zmodPairing n (ofAdd a) (ofAdd (ZMod.mulCastHom (n / m) (Nat.mul_div_cancel' h) b)) =
      zmodPairing m (ofAdd (ZMod.cast a)) (ofAdd b) := by
  simp only [zmodPairing_apply, toAdd_ofAdd]
  ext
  have := (ZMod.stdAddChar_castHom_mul (n / m) (Nat.mul_div_cancel' h) a b).symm
  simpa only [ZMod.stdAddChar_apply, ZMod.castHom_apply] using this

end TauCeti

namespace AddChar

open Finset in
/-- Character orthogonality summed over a finset `s`:
`∑ ψ : AddChar G ℂ, ∑ t ∈ s, ψ (f t) = |G| · #{t ∈ s | f t = 0}`. -/
theorem sum_sum_apply_eq_card_mul_card_filter {G ι : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (s : Finset ι) (f : ι → G) :
    ∑ ψ : AddChar G ℂ, ∑ t ∈ s, ψ (f t) = (Fintype.card G : ℂ) * #{t ∈ s | f t = 0} := by
  rw [Finset.sum_comm]
  simp_rw [AddChar.sum_apply_eq_ite]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The complex character attached to a circle-valued character `ψ` of a finite group by
`AddChar.circleEquivComplex` has the same values as `ψ`. -/
@[simp]
theorem circleEquivComplex_apply {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G Circle) (a : G) : circleEquivComplex ψ a = ψ a :=
  -- `AddChar.circleEquivComplex ψ` is `ψ` followed by the inclusion `Circle.coeHom`.
  (rfl)

/-- The circle-valued character attached to a complex character `ψ` of a finite group by
`AddChar.circleEquivComplex` has the same values as `ψ`. -/
@[simp]
theorem coe_circleEquivComplex_symm_apply {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) (a : G) : ((circleEquivComplex.symm ψ) a : ℂ) = ψ a :=
  -- `AddChar.circleEquivComplex.symm ψ` sends `a` to `ψ a` with the proof that it has norm one.
  (rfl)

/-- Let `g` generate a finite group `A`. The values at `g` of the nontrivial complex characters `ψ`
of `A` are the `|A|`-th roots of unity `exp (2πik/|A|)` other than `1`, where `k` runs through the
integers not divisible by `|A|`. Since `g` generates `A`, the value `ψ g` determines `ψ`. -/
theorem image_apply_of_forall_mem_zmultiples {A : Type*} [AddGroup A] [Finite A] {g : A}
    (hg : ∀ a, a ∈ AddSubgroup.zmultiples g) :
    (fun ψ : AddChar A ℂ ↦ ψ g) '' {0}ᶜ =
      (fun k : ℤ ↦ Complex.exp ((2 * Real.pi * k / Nat.card A : ℝ) * Complex.I)) ''
        {k | ¬(Nat.card A : ℤ) ∣ k} := by
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  -- Transport the characters of `ZMod (Nat.card A)` along the isomorphism sending `g` to `1`.
  let e : A ≃+ ZMod (Nat.card A) := (zmodAddEquivOfGenerator hg rfl).symm
  have he : e g = ((1 : ℤ) : ZMod (Nat.card A)) := by simp [e]
  let Φ (k : ℤ) : AddChar A ℂ := congrLeft e (zmodAddEquiv (k : ZMod (Nat.card A)))
  have hval (k : ℤ) :
      Φ k g = Complex.exp ((2 * Real.pi * k / Nat.card A : ℝ) * Complex.I) := by
    have h' : Φ k g = zmod (Nat.card A) (k : ZMod (Nat.card A)) (e g) := by
      simp [Φ, circleEquivComplex_apply]
    rw [h', he, zmod_intCast, Circle.coe_exp, Int.cast_one, mul_one, mul_div_assoc]
  have hzero (k : ℤ) : Φ k = 0 ↔ (Nat.card A : ℤ) ∣ k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← one_eq_zero,
      map_eq_one_iff _ (congrLeft e).injective, one_eq_zero, EmbeddingLike.map_eq_zero_iff]
  have hsurj (ψ : AddChar A ℂ) : ∃ k, Φ k = ψ := by
    obtain ⟨χ, rfl⟩ := (congrLeft e).surjective ψ
    obtain ⟨a, rfl⟩ := zmodAddEquiv.surjective χ
    obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
    exact ⟨k, rfl⟩
  ext z
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨k, rfl⟩ := hsurj ψ
    exact ⟨k, fun hk ↦ hψ ((hzero k).2 hk), (hval k).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Φ k, fun h ↦ hk ((hzero k).1 h), hval k⟩

/-- Let `g` generate a finite group `A`. The nontrivial complex characters `ψ` of `A` have
`ψ g + ψ (-g) = 2 cos (2πk/|A|)`, where `k` runs through the integers not divisible by `|A|`. -/
theorem image_apply_add_apply_neg_of_forall_mem_zmultiples {A : Type*} [AddGroup A] [Finite A]
    {g : A} (hg : ∀ a, a ∈ AddSubgroup.zmultiples g) :
    (fun ψ : AddChar A ℂ ↦ ψ g + ψ (-g)) '' {0}ᶜ =
      (fun k : ℤ ↦ ((2 * Real.cos (2 * Real.pi * k / Nat.card A) : ℝ) : ℂ)) ''
        {k | ¬(Nat.card A : ℤ) ∣ k} := by
  have h : (fun ψ : AddChar A ℂ ↦ ψ g + ψ (-g)) =
      (fun z ↦ z + (starRingEnd ℂ) z) ∘ fun ψ ↦ ψ g := by
    funext ψ
    rw [Function.comp_apply, map_neg_eq_inv, inv_apply_eq_conj]
  rw [h, Set.image_comp, image_apply_of_forall_mem_zmultiples hg, ← Set.image_comp]
  refine Set.image_congr fun k _ ↦ ?_
  rw [Function.comp_apply, Complex.add_conj, Complex.exp_ofReal_mul_I_re]

end AddChar

namespace AddChar

variable {R R' : Type*} [CommRing R] [Finite R] [RCLike R'] {ψ : AddChar R R'}

/-- A primitive additive character `ψ` of a finite ring `R` identifies `R` with its group of
characters, through `a ↦ ψ.mulShift a`. -/
noncomputable def IsPrimitive.mulShiftAddEquiv (hψ : ψ.IsPrimitive) : R ≃+ AddChar R R' :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' ψ.mulShift fun a b ↦ by ext x; simp [add_mul, map_add_eq_mul])
    hψ.bijective_mulShift

/-- The isomorphism `IsPrimitive.mulShiftAddEquiv` sends `a` to the shift `ψ.mulShift a`. -/
@[simp]
theorem IsPrimitive.mulShiftAddEquiv_apply (hψ : ψ.IsPrimitive) (a : R) :
    hψ.mulShiftAddEquiv a = ψ.mulShift a := by
  rfl

/-- The inverse of `IsPrimitive.mulShiftAddEquiv` reads off the shift parameter. -/
@[simp]
theorem IsPrimitive.mulShiftAddEquiv_symm_mulShift (hψ : ψ.IsPrimitive) (a : R) :
    hψ.mulShiftAddEquiv.symm (ψ.mulShift a) = a := by
  rw [← hψ.mulShiftAddEquiv_apply, AddEquiv.symm_apply_apply]

/-- Shifting by the parameter that `IsPrimitive.mulShiftAddEquiv` reads off a character recovers
that character. -/
@[simp]
theorem IsPrimitive.mulShift_mulShiftAddEquiv_symm (hψ : ψ.IsPrimitive) (φ : AddChar R R') :
    ψ.mulShift (hψ.mulShiftAddEquiv.symm φ) = φ := by
  rw [← hψ.mulShiftAddEquiv_apply, AddEquiv.apply_symm_apply]

/-- Every additive character of a finite ring is the shift of a given primitive character by
exactly one element. -/
theorem IsPrimitive.existsUnique_mulShift_eq (hψ : ψ.IsPrimitive) (φ : AddChar R R') :
    ∃! a : R, ψ.mulShift a = φ :=
  hψ.bijective_mulShift.existsUnique φ

end AddChar
