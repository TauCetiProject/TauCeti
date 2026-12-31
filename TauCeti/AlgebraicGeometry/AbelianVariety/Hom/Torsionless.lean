/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import TauCeti.AlgebraicGeometry.AbelianVariety.MorphismGroup
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Numerical.Trivial
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.LinearAlgebra.Dual.DoubleDual

/-!
# Intersection numbers separate homomorphisms of abelian varieties

Let `A` and `B` be abelian varieties over a field `K`. This file shows that additive functionals
`Hom(A, B) → ℤ` separate the points of `Hom(A, B)`: the group is *torsionless*, which is stronger
than being torsion-free and excludes, for example, a copy of `ℚ` inside it.

The functionals come from the theorem of the cube. A line bundle `L` on `B` gives a
bimultiplicative pairing `⟨g, f⟩_L = (g + f)^* L ⊗ g^* L⁻¹ ⊗ f^* L⁻¹` of homomorphisms `A ⟶ B` with
values in `Pic A`, so each homomorphism `f` and each integral curve `C ⊆ A` give an additive
functional `g ↦ (⟨g, f⟩_L · C)`. For `g = f` the pairing is `f^* (L ⊗ [-1]^* L)`. When `L` is ample
and `f` is nonzero, this class is not numerically trivial, because `L ⊗ [-1]^* L` restricts to an
ample class on the positive-dimensional image of `f`; hence some `C` gives a functional which does
not vanish at `f`.

## Main results

* `AbelianVariety.homPairing`: the bimultiplicative pairing `⟨g, f⟩_L` on `Hom(A, B)`, with
  `AbelianVariety.pairing_toOverHom_self` identifying `⟨f, f⟩_L` with `f^* (L ⊗ [-1]^* L)`.
* `AbelianVariety.not_numericallyTrivial_pullback_toSchemeHom`: the pullback of an ample class
  along a nonzero homomorphism is not numerically trivial.
* `AbelianVariety.injective_dual_eval_hom`: additive functionals separate the points of
  `Hom(A, B)`.

## References

* D. Mumford, *Abelian Varieties*, §6, Corollary 2 to the theorem of the cube, and §19, for the
  finiteness theorem this serves.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open LineBundleClass
open scoped CategoryTheory.MonObj Hom

universe u

variable {K : Type u} [Field K] {A B : AbelianVariety K}

/-- The **cube pairing on homomorphisms**: for a class `c` on `B` and homomorphisms
`x, y : A ⟶ B`, the class `⟨x, y⟩_c = (x + y)^* c ⊗ (x^* c)⁻¹ ⊗ (y^* c)⁻¹` on `A`. By the theorem of
the cube it is bimultiplicative, that is, biadditive in the additively written group
`Hom(A, B)`. -/
noncomputable def homPairing (c : LineBundleClass B.toScheme) :
    (A ⟶ B) →* (A ⟶ B) →* LineBundleClass A.toScheme :=
  ((pairingHom (cubeClass_eq_one c) A.toOver).compl₂
    (MonoidHom.mk' Hom.toOverHom Hom.toOverHom_mul)).comp
      (MonoidHom.mk' Hom.toOverHom Hom.toOverHom_mul)

@[simp]
theorem homPairing_apply (c : LineBundleClass B.toScheme) (x y : A ⟶ B) :
    homPairing c x y = pairing c (Hom.toOverHom x) (Hom.toOverHom y) := by
  simp only [homPairing, MonoidHom.comp_apply, MonoidHom.compl₂_apply, MonoidHom.mk'_apply,
    pairingHom_apply]

/-- For a class `c` on `B` and a homomorphism `f : A ⟶ B`, the cube pairing of `f` with itself,
`⟨f, f⟩_c = (f + f)^* c ⊗ (f^* c)⁻²`, is the pullback of `c ⊗ [-1]^* c` along `f`. -/
theorem pairing_toOverHom_self (c : LineBundleClass B.toScheme) (f : A ⟶ B) :
    pairing c (Hom.toOverHom f) (Hom.toOverHom f) =
      pullback (Hom.toSchemeHom f) (c * pullback ι[B.toOver].left c) := by
  have h1 : pullback (1 : A.toOver ⟶ B.toOver).left c = 1 :=
    pullback_one_point (Subsingleton.elim (α := LineBundleClass (Spec (.of K))) _ _)
  rw [pairing_self_of_cubeClass_eq_one (cubeClass_eq_one _), h1, div_one, div_one,
    pullback_inv_point, pullback_mul]

/-- The pullback of an ample class along a nonzero homomorphism of abelian varieties is not
numerically trivial. The zero homomorphism is written as `1`. -/
theorem not_numericallyTrivial_pullback_toSchemeHom {f : A ⟶ B} (hf : f ≠ 1)
    {c : LineBundleClass B.toScheme} (hc : c.IsAmple) :
    ¬ NumericallyTrivial K A.toOver.hom (pullback (Hom.toSchemeHom f) c) := by
  intro h
  -- numerical triviality descends along the surjection of `A` onto the image of `f`
  have hι : NumericallyTrivial K (image f).toOver.hom
      (pullback (Hom.toSchemeHom (imageι f)) c) := by
    rw [← relNumericallyTrivial_iff_numericallyTrivial] at h ⊢
    have hw := Hom.toSchemeHom_comp_hom (toImage f)
    have : IsProper (Hom.toSchemeHom (toImage f) ≫ (image f).toOver.hom) := hw ▸ A.isProper
    rwa [← relNumericallyTrivial_pullback_iff_of_surjective (Hom.toSchemeHom (toImage f)), hw,
      pullback_comp, ← Hom.toSchemeHom_comp, toImage_imageι]
  -- so the image carries an ample numerically trivial class, and is a point
  have hz := (isZero_iff_dim_eq_zero (image f)).2
    ((image f).isFinite_toOver_hom_iff.1 (hι.isFinite_of_isAmple (hc.pullback _)))
  exact hf (by rw [← toImage_imageι f, hz.eq_of_tgt (toImage f) 1, Hom.one_comp])

/-- **Homomorphisms of abelian varieties are separated by integer-valued functionals.** Every
nonzero homomorphism `f : A ⟶ B` has nonzero value under some additive map `Hom(A, B) → ℤ`, that
is, the evaluation map of the `ℤ`-module `Hom(A, B)` into its double dual is injective. -/
theorem injective_dual_eval_hom (A B : AbelianVariety K) :
    Function.Injective (Module.Dual.eval ℤ (Additive (A ⟶ B))) := by
  refine TauCeti.Module.Dual.injective_eval_iff.2 fun f hf ↦ ?_
  induction f using Additive.rec with | ofMul f
  obtain ⟨c, hc⟩ := B.exists_isAmple
  have h := not_numericallyTrivial_pullback_toSchemeHom (f := f) hf
    (hc.mul_pullback (f := ι[B.toOver].left) hc)
  rw [← pairing_toOverHom_self, numericallyTrivial_iff] at h
  push Not at h
  obtain ⟨C, _, _, i, _, hi, hC, hne⟩ := h
  have : IsProper (C ↘ Spec (.of K)) := hi ▸ inferInstance
  have : RelativeDimensionLE 1 (C ↘ Spec (.of K)) := (relativeDimensionLE_iff_of_field _).2 hC.le
  exact ⟨((intersectionNumberHom K i).comp
    (MonoidHom.toAdditive ((homPairing c).flip f))).toIntLinearMap, by simpa using hne⟩

end TauCeti.AlgebraicGeometry.AbelianVariety
