/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Coefficient
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.End.TangentSpace
import TauCeti.AlgebraicGeometry.AbelianVariety.Image

/-!
# Torsion in the homomorphism groups of abelian varieties

Let `A` and `B` be abelian varieties over a field `K`, and let `n` be an integer which is nonzero
in `K`. This file proves that the group `A ⟶ B` of homomorphisms, under the pointwise group law
of `B`, has no `n`-torsion: if `f ^ n = 1`, then `f = 1`. In characteristic zero this says that
`A ⟶ B` is torsion-free, so integral homomorphisms embed into homomorphisms with rational
coefficients.

The argument goes through the image of `f` and the tangent space at the identity. The
homomorphism `f` factors as the faithfully flat `A ⟶ image f` followed by the closed immersion
`image f ⟶ B`, and `f ^ n` is `f` followed by multiplication by `n` on `B`. Cancelling the
epimorphism and the monomorphism shows that multiplication by `n` is zero on `image f`. That map
acts on the tangent space at the identity as the scalar `n`, which is invertible in `K`, so the
tangent space of `image f` vanishes. Its dimension is the dimension of `image f`, which is
therefore zero, and `f` factors through the zero abelian variety.

For `n` divisible by the characteristic `p` of `K` the tangent space gives no information, since
multiplication by `p` acts on it as zero. Torsion-freeness for such `n` needs that multiplication
by `p` is an isogeny, which rests on the theorem of the cube, and is not proved here.

## Main declarations

* `AbelianVariety.mulBy_eq_one_iff_dim_eq_zero`: for `(n : K) ≠ 0`, multiplication by `n` is zero
  exactly on abelian varieties of dimension zero.
* `AbelianVariety.Hom.eq_one_of_zpow_eq_one`: `f ^ n = 1` implies `f = 1` when `(n : K) ≠ 0`.
* `AbelianVariety.Hom.zpow_left_injective`: `f ↦ f ^ n` is injective when `(n : K) ≠ 0`.
* `AbelianVariety.Hom.hasUniqueRoots` and `AbelianVariety.End.hasUniqueDiv`: in characteristic
  zero, homomorphism groups and endomorphism rings are torsion-free. Through Mathlib's
  `Algebra.TensorProduct.includeRight_injective`, the latter embeds `End A` into the rational
  endomorphism algebra `End0 A`.
* `AbelianVariety.CoefficientHom.ofHom_injective_of_isLocalization`: integral homomorphisms embed
  into homomorphisms with coefficients in a localization of `ℤ` at integers invertible in `K`;
  `AbelianVariety.CoefficientHom.ofHom_injective` is the rational case in characteristic zero.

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

/-- For an integer `n` that is nonzero in `K`, multiplication by `n` on an abelian variety is the
zero homomorphism, written `1`, exactly when the abelian variety has dimension zero: it acts on
the tangent space at the identity as the invertible scalar `n`. -/
theorem mulBy_eq_one_iff_dim_eq_zero {n : ℤ} (hn : (n : K) ≠ 0) : mulBy A n = 1 ↔ A.dim = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ((isZero_iff_dim_eq_zero A).mpr h).eq_of_src _ _⟩
  have : Subsingleton A.TangentSpace := subsingleton_of_forall_eq 0 fun v ↦ by
    have hnv : (n : K) • v = 0 := by
      rw [Int.cast_smul_eq_zsmul, ← tangentSpaceMap_mulBy_apply, h, tangentSpaceMap_one,
        LinearMap.zero_apply]
    exact (smul_eq_zero.mp hnv).resolve_left hn
  rw [← finrank_tangentSpace_eq_dim, Module.finrank_zero_of_subsingleton, Nat.cast_zero]

namespace Hom

/-- **Homomorphisms have no torsion prime to the characteristic.** If a homomorphism of abelian
varieties `f` satisfies `f ^ n = 1` in the pointwise group law, for an integer `n` that is nonzero
in `K`, then `f` is the zero homomorphism `1`. -/
theorem eq_one_of_zpow_eq_one {f : A ⟶ B} {n : ℤ} (hn : (n : K) ≠ 0) (h : f ^ n = 1) :
    f = 1 := by
  have : Epi (Hom.toSchemeHom (toImage f)) :=
    _root_.AlgebraicGeometry.Flat.epi_of_flat_of_surjective _
  -- `f ^ n` is `f` followed by multiplication by `n` on `B`, which restricts to the image.
  have key : toImage f ≫ mulBy (image f) n ≫ imageι f = toImage f ≫ 1 ≫ imageι f := by
    rw [mulBy_comp, ← Category.assoc, toImage_imageι, mulBy_eq_zpow, comp_zpow, Category.comp_id,
      h, Hom.one_comp, Hom.comp_one]
  -- Hence multiplication by `n` is zero on the image: cancel the faithfully flat factor of `f` on
  -- the left and the closed immersion on the right.
  have hmul : mulBy (image f) n = 1 := by
    apply Hom.ext
    rw [← cancel_epi (Hom.toSchemeHom (toImage f)), ← cancel_mono (Hom.toSchemeHom (imageι f))]
    simpa only [Hom.toSchemeHom_comp, Category.assoc] using congrArg Hom.toSchemeHom key
  have hz : toImage f = 1 := ((isZero_iff_dim_eq_zero (image f)).mpr
    ((mulBy_eq_one_iff_dim_eq_zero hn).mp hmul)).eq_of_tgt _ _
  rw [← toImage_imageι f, hz, Hom.one_comp]

/-- Raising to the power `n` is injective on homomorphisms of abelian varieties when `n` is
nonzero in `K`. -/
theorem zpow_left_injective {n : ℤ} (hn : (n : K) ≠ 0) :
    Function.Injective fun f : A ⟶ B ↦ f ^ n := fun _ _ hfg ↦
  div_eq_one.mp (eq_one_of_zpow_eq_one hn (by rw [div_zpow]; exact div_eq_one.mpr hfg))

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

/-- Integral homomorphisms of abelian varieties embed into homomorphisms with coefficients in a
localization of `ℤ` at integers that are all nonzero in `K`. -/
theorem ofHom_injective_of_isLocalization [Algebra ℤ R] (S : Submonoid ℤ) [IsLocalization S R]
    (hS : ∀ s ∈ S, (s : K) ≠ 0) : Function.Injective (ofHom R : (A ⟶ B) → CoefficientHom R A B) :=
  fun f g h ↦ by
    obtain ⟨n, hn⟩ := (ofHom_eq_iff_exists_zpow_eq S).mp h
    exact (Hom.zpow_left_injective (hS n n.prop)) hn

/-- In characteristic zero, integral homomorphisms of abelian varieties embed into rational
homomorphisms. -/
theorem ofHom_injective [CharZero K] :
    Function.Injective (ofHom ℚ : (A ⟶ B) → CoefficientHom ℚ A B) :=
  ofHom_injective_of_isLocalization ℤ⁰ fun _ hs ↦
    Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hs)

end CoefficientHom

end TauCeti.AlgebraicGeometry.AbelianVariety
