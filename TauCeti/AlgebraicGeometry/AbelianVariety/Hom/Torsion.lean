/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.TangentSpace

/-!
# Torsion in the homomorphism groups of abelian varieties

Let `A` and `B` be abelian varieties over a field `K`. This file proves that the group `A ⟶ B` of
homomorphisms, under the pointwise group law of `B`, has no `n`-torsion whenever multiplication
by `n` on `A` is an isogeny: if `f ^ n = 1`, then `f = 1`. The reason is that `f ^ n` is
multiplication by `n` on `A` followed by `f`, and an isogeny is faithfully flat, hence an
epimorphism of schemes, so it can be cancelled.

Multiplication by `n` is an isogeny when `n` is nonzero in `K`, since it then acts invertibly on
the tangent space at the identity (`AbelianVariety.isIsogeny_mulBy_of_ne_zero`). This gives
torsion-freeness prime to the characteristic, and in characteristic zero torsion-freeness, so
integral homomorphisms embed into homomorphisms with rational coefficients.

For `n` divisible by the characteristic `p` of `K` the tangent space gives no information, since
multiplication by `p` acts on it as zero. That multiplication by `p` is an isogeny rests instead on
an ample line bundle and the theorem of the cube (`AbelianVariety.isIsogeny_mulBy_of_isAmple`);
every abelian variety carries an ample class (`AbelianVariety.exists_isAmple`), so multiplication
by every nonzero integer is an isogeny (`AbelianVariety.isIsogeny_mulBy`).

## Main declarations

* `AbelianVariety.Hom.eq_one_of_zpow_eq_one_of_isIsogeny`: `f ^ n = 1` implies `f = 1` when
  multiplication by `n` on the source is an isogeny.
* `AbelianVariety.Hom.zpow_left_injective_of_isIsogeny`: then `f ↦ f ^ n` is injective.
* `AbelianVariety.Hom.eq_one_of_zpow_eq_one` and `AbelianVariety.Hom.zpow_left_injective`: the
  case `(n : K) ≠ 0`.
* `AbelianVariety.Hom.hasUniqueRoots` and `AbelianVariety.End.hasUniqueDiv`: in characteristic
  zero, homomorphism groups and endomorphism rings are torsion-free. Through Mathlib's
  `Algebra.TensorProduct.includeRight_injective`, the latter embeds `End A` into the rational
  endomorphism algebra `End0 A`.
* `AbelianVariety.CoefficientHom.ofHom_injective_of_isLocalization`: integral homomorphisms embed
  into homomorphisms with coefficients in a localization of `ℤ` at integers by which
  multiplication is an isogeny; `AbelianVariety.CoefficientHom.ofHom_injective` is the rational
  case in characteristic zero.

## References

* J. S. Milne, *Abelian Varieties*, revised 2022 version of the article in *Arithmetic Geometry*
  (Cornell–Silverman), Lemma 12.2: `Hom(A, B)` is torsion-free in every characteristic, deduced
  from faithfulness on Tate modules.
* D. Mumford, *Abelian Varieties*, §4, for the action of multiplication by `n` on the tangent
  space.
-/

public section

open CategoryTheory TensorProduct
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom nonZeroDivisors

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

namespace Hom

/-- **Homomorphisms have no torsion of isogenous order.** If multiplication by `n` on `A` is an
isogeny and a homomorphism `f : A ⟶ B` satisfies `f ^ n = 1` in the pointwise group law, then `f`
is the zero homomorphism `1`. -/
theorem eq_one_of_zpow_eq_one_of_isIsogeny {f : A ⟶ B} {n : ℤ} (hn : IsIsogeny (mulBy A n))
    (h : f ^ n = 1) : f = 1 := by
  have := hn.flat
  have := hn.surjective
  have : Epi (Hom.toSchemeHom (mulBy A n)) :=
    _root_.AlgebraicGeometry.Flat.epi_of_flat_of_surjective _
  -- `f ^ n` is multiplication by `n` on `A` followed by `f`; cancel the faithfully flat factor.
  have key : mulBy A n ≫ f = mulBy A n ≫ 1 := by
    rw [mulBy_comp, mulBy_eq_zpow, comp_zpow, Category.comp_id, h, Hom.comp_one]
  apply Hom.ext
  rw [← cancel_epi (Hom.toSchemeHom (mulBy A n)), ← Hom.toSchemeHom_comp,
    ← Hom.toSchemeHom_comp, key]

/-- Raising to the power `n` is injective on homomorphisms of abelian varieties out of `A` when
multiplication by `n` on `A` is an isogeny. -/
theorem zpow_left_injective_of_isIsogeny {n : ℤ} (hn : IsIsogeny (mulBy A n)) :
    Function.Injective fun f : A ⟶ B ↦ f ^ n := fun _ _ hfg ↦ div_eq_one.mp <|
  eq_one_of_zpow_eq_one_of_isIsogeny hn (by rw [div_zpow]; exact div_eq_one.mpr hfg)

/-- **Homomorphisms have no torsion prime to the characteristic.** If a homomorphism of abelian
varieties `f` satisfies `f ^ n = 1` in the pointwise group law, for an integer `n` that is nonzero
in `K`, then `f` is the zero homomorphism `1`. -/
theorem eq_one_of_zpow_eq_one {f : A ⟶ B} {n : ℤ} (hn : (n : K) ≠ 0) (h : f ^ n = 1) :
    f = 1 :=
  eq_one_of_zpow_eq_one_of_isIsogeny (isIsogeny_mulBy_of_ne_zero A hn) h

/-- Raising to the power `n` is injective on homomorphisms of abelian varieties when `n` is
nonzero in `K`. -/
theorem zpow_left_injective {n : ℤ} (hn : (n : K) ≠ 0) :
    Function.Injective fun f : A ⟶ B ↦ f ^ n :=
  zpow_left_injective_of_isIsogeny (isIsogeny_mulBy_of_ne_zero A hn)

/-- Two homomorphisms of abelian varieties are equal when their `n`-th powers are, for `n`
nonzero in `K`. -/
theorem zpow_left_inj {f g : A ⟶ B} {n : ℤ} (hn : (n : K) ≠ 0) : f ^ n = g ^ n ↔ f = g :=
  (zpow_left_injective hn).eq_iff

/-- In characteristic zero, the pointwise group of homomorphisms of abelian varieties is
torsion-free: raising to every nonzero natural power is injective. -/
scoped instance hasUniqueRoots [CharZero K] : HasUniqueRoots (A ⟶ B) where
  pow_left_injective n hn f g hfg := zpow_left_injective (n := n) (by exact_mod_cast hn)
    (by simpa only [zpow_natCast] using hfg)

end Hom

namespace End

/-- In characteristic zero, the endomorphism ring of an abelian variety is torsion-free as an
additive group: multiplication by every nonzero natural number is injective. -/
instance hasUniqueDiv [CharZero K] : HasUniqueDiv (End A) where
  nsmul_right_injective n hn x y hxy := toHom_injective <|
    Hom.zpow_left_injective (n := n) (by exact_mod_cast hn) (by
      simpa only [zpow_natCast, toHom_nsmul] using congrArg toHom hxy)

end End

namespace CoefficientHom

variable {R : Type*} [CommRing R]

/-- Integral homomorphisms of abelian varieties out of `A` embed into homomorphisms with
coefficients in a localization of `ℤ` at integers by which multiplication on `A` is an isogeny. -/
theorem ofHom_injective_of_isLocalization [Algebra ℤ R] (S : Submonoid ℤ) [IsLocalization S R]
    (hS : ∀ s ∈ S, IsIsogeny (mulBy A s)) :
    Function.Injective (ofHom R : (A ⟶ B) → CoefficientHom R A B) :=
  fun f g h ↦ by
    obtain ⟨n, hn⟩ := (ofHom_eq_iff_exists_zpow_eq S).mp h
    exact (Hom.zpow_left_injective_of_isIsogeny (hS n n.prop)) hn

/-- In characteristic zero, integral homomorphisms of abelian varieties embed into rational
homomorphisms. -/
theorem ofHom_injective [CharZero K] :
    Function.Injective (ofHom ℚ : (A ⟶ B) → CoefficientHom ℚ A B) :=
  ofHom_injective_of_isLocalization ℤ⁰ fun _ hs ↦
    isIsogeny_mulBy_of_ne_zero A (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hs))

end CoefficientHom

end TauCeti.AlgebraicGeometry.AbelianVariety
