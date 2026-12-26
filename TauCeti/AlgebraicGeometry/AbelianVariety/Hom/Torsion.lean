/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample

/-!
# Torsion in the homomorphism groups of abelian varieties

Let `A` and `B` be abelian varieties over a field `K`. This file proves that the group `A ⟶ B` of
homomorphisms, under the pointwise group law of `B`, is torsion-free, in every characteristic of
`K`: if `f ^ n = g ^ n` for a nonzero integer `n`, then `f = g`. The reason is that `f ^ n` is
multiplication by `n` on `A` followed by `f`, multiplication by a nonzero integer is an isogeny
(`AbelianVariety.isIsogeny_mulBy`, from an ample line bundle and the theorem of the cube), and an
isogeny is faithfully flat, hence an epimorphism of schemes, so it can be cancelled.

The statements for integer powers are then Mathlib's `zpow_left_injective`, `zpow_left_inj` and
`IsMulTorsionFree.zpow_eq_one_iff_left`, through the instance `AbelianVariety.Hom.hasUniqueRoots`.
Consequently endomorphism rings of abelian varieties are torsion-free, and integral homomorphisms
embed into homomorphisms with rational coefficients.

## Main declarations

* `AbelianVariety.Hom.hasUniqueRoots` and `AbelianVariety.End.hasUniqueDiv`: homomorphism groups
  and endomorphism rings are torsion-free. Through Mathlib's
  `Algebra.TensorProduct.includeRight_injective`, the latter embeds `End A` into the rational
  endomorphism algebra `End0 A`.
* `AbelianVariety.CoefficientHom.ofHom_injective_of_isLocalization`: integral homomorphisms embed
  into homomorphisms with coefficients in a localization of `ℤ` at nonzero integers;
  `AbelianVariety.CoefficientHom.ofHom_injective` is the rational case.

## References

* J. S. Milne, *Abelian Varieties*, revised 2022 version of the article in *Arithmetic Geometry*
  (Cornell–Silverman), Lemma 12.2: `Hom(A, B)` is torsion-free in every characteristic, deduced
  from faithfulness on Tate modules.
-/

public section

open CategoryTheory TensorProduct
open scoped TauCeti.AlgebraicGeometry.AbelianVariety.Hom nonZeroDivisors

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

namespace Hom

/-- **Homomorphisms have no torsion.** The pointwise group of homomorphisms of abelian varieties
is torsion-free, in every characteristic of `K`: raising to every nonzero natural power is
injective. If `f ^ n = g ^ n`, then `[n] ≫ f = [n] ≫ g`, and multiplication by `n ≠ 0` is an
isogeny, hence faithfully flat, so it can be cancelled. -/
scoped instance hasUniqueRoots : HasUniqueRoots (A ⟶ B) where
  pow_left_injective n hn f g hfg := by
    have hiso := isIsogeny_mulBy A (Int.natCast_ne_zero.mpr hn)
    have := hiso.flat
    have := hiso.surjective
    have : Epi (Hom.toSchemeHom (mulBy A n)) :=
      _root_.AlgebraicGeometry.Flat.epi_of_flat_of_surjective _
    -- `f ^ n` is multiplication by `n` on `A` followed by `f`; cancel the faithfully flat factor.
    have key : mulBy A n ≫ f = mulBy A n ≫ g := by
      simp only at hfg
      rw [mulBy_comp, mulBy_comp, mulBy_eq_zpow, comp_zpow, comp_zpow, Category.comp_id,
        Category.comp_id, zpow_natCast, zpow_natCast, hfg]
    apply Hom.ext
    rw [← cancel_epi (Hom.toSchemeHom (mulBy A n)), ← Hom.toSchemeHom_comp,
      ← Hom.toSchemeHom_comp, key]

end Hom

namespace End

/-- The endomorphism ring of an abelian variety is torsion-free as an additive group:
multiplication by every nonzero natural number is injective. -/
instance hasUniqueDiv : HasUniqueDiv (End A) where
  nsmul_right_injective n hn x y hxy := toHom_injective <|
    _root_.zpow_left_injective (n := n) (Int.natCast_ne_zero.mpr hn) (by
      simpa only [zpow_natCast, toHom_nsmul] using congrArg toHom hxy)

end End

namespace CoefficientHom

variable {R : Type*} [CommRing R]

/-- Integral homomorphisms of abelian varieties embed into homomorphisms with coefficients in a
localization of `ℤ` at a submonoid of nonzero integers. -/
theorem ofHom_injective_of_isLocalization [Algebra ℤ R] (S : Submonoid ℤ) [IsLocalization S R]
    (hS : S ≤ ℤ⁰) : Function.Injective (ofHom R : (A ⟶ B) → CoefficientHom R A B) :=
  fun f g h ↦ by
    obtain ⟨n, hn⟩ := (ofHom_eq_iff_exists_zpow_eq S).mp h
    exact zpow_left_injective (nonZeroDivisors.ne_zero (hS n.prop)) hn

/-- Integral homomorphisms of abelian varieties embed into rational homomorphisms. -/
theorem ofHom_injective : Function.Injective (ofHom ℚ : (A ⟶ B) → CoefficientHom ℚ A B) :=
  ofHom_injective_of_isLocalization ℤ⁰ le_rfl

end CoefficientHom

end TauCeti.AlgebraicGeometry.AbelianVariety
