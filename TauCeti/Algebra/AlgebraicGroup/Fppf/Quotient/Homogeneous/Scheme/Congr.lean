/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Congr
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Map

/-!
# Representing schemes along an isomorphism of affine groups

Let `e : H' ≅ H` be the coordinate map of an isomorphism `φ : G ≅ G'` of affine groups over a
commutative ring `R` carrying a closed subgroup `N` of `G` onto a closed subgroup `N'` of `G'`.
If `X` and `Y` are schemes over `Spec R` representing the fppf homogeneous quotients `G/N` and
`G'/N'`, the isomorphism `G/N ≅ G'/N'` of `CommHopfAlgCat.fppfHomogeneousQuotientCongr` is induced
by a unique isomorphism `X ≅ Y` over `Spec R`, because schemes are determined by their fppf
sheaves of affine points. On `A`-valued points it sends the image of `g ∈ G(A)` in `X` to the
image of `φ(g)` in `Y`.

The isomorphism need not be equivariant: it intertwines left translation by `g` on `X` with left
translation by `φ(g)` on `Y`. It is the tool for exhibiting isomorphisms of homogeneous varieties
that are not isomorphisms of homogeneous spaces, such as the two projective planes of `GL₃`.

## Main declarations

* `CommHopfAlgCat.representedQuotientCongr`: the isomorphism `X ≅ Y`.
* `CommHopfAlgCat.comp_representedQuotientCongr_hom`: its value on points.

## References

* J. S. Milne, *Algebraic Groups* (2017), Proposition 5.22 (the quotient universal property).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace CommHopfAlgCat

open TauCeti TauCeti.CommHopfAlgCat

universe u

noncomputable section

variable {R : Type u} [CommRing R] {H H' : _root_.CommHopfAlgCat.{u} R}
  (e : H' ≅ H) (I : HopfIdeal R H) (I' : HopfIdeal R H')
  (h : I.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso e.hom).2 = I')
  {X Y : Over (Spec (CommRingCat.of R))}
  (eX : fppfHomogeneousQuotient H I ≅ CommAlgCat.pointsSheaf X)
  (eY : fppfHomogeneousQuotient H' I' ≅ CommAlgCat.pointsSheaf Y)

/-- **Representing schemes along an isomorphism of groups.** If `X` represents `G/N`, `Y`
represents `G'/N'`, and the coordinate isomorphism `e` carries `N` onto `N'`, this is the
isomorphism `X ≅ Y` over `Spec R` inducing `gN ↦ φ(g)N'` on points. -/
def representedQuotientCongr : X ≅ Y :=
  (CommAlgCat.fullyFaithfulPointsSheafFunctor R).preimageIso
    (eX.symm ≪≫ fppfHomogeneousQuotientCongr e I I' h ≪≫ eY)

/-- On sheaves of points, the isomorphism of representing schemes is the isomorphism of
homogeneous quotients transported along the representing isomorphisms. -/
@[simp]
theorem pointsSheafFunctor_mapIso_representedQuotientCongr :
    (CommAlgCat.pointsSheafFunctor R).mapIso (representedQuotientCongr e I I' h eX eY) =
      eX.symm ≪≫ fppfHomogeneousQuotientCongr e I I' h ≪≫ eY :=
  Iso.ext ((CommAlgCat.fullyFaithfulPointsSheafFunctor R).map_preimage _)

/-- **The isomorphism of representing schemes on points.** For every value algebra `A` and every
`g ∈ G(A)`, it sends the `A`-point of `X` representing `gN` to the `A`-point of `Y` representing
`φ(g)N'`, where `φ(g) = g ∘ e`. -/
@[reassoc (attr := simp)]
theorem comp_representedQuotientCongr_hom (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H) A.unop.unop) :
    dsimp% (eX.hom.hom.app A ((fppfHomogeneousQuotientProjection H I).app A (ULift.up g))).down ≫
        (representedQuotientCongr e I I' h eX eY).hom =
      (eY.hom.hom.app A ((fppfHomogeneousQuotientProjection H' I').app A
        (ULift.up (WithConv.toConv (g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)))))).down := by
  have hmap : (CommAlgCat.pointsSheafFunctor R).map (representedQuotientCongr e I I' h eX eY).hom =
      eX.inv ≫ (fppfHomogeneousQuotientCongr e I I' h).hom ≫ eY.hom :=
    (CommAlgCat.fullyFaithfulPointsSheafFunctor R).map_preimage _
  -- Postcomposition with a morphism of schemes is the induced map on sheaves of points.
  calc _ = (((CommAlgCat.pointsSheafFunctor R).map (representedQuotientCongr e I I' h eX eY).hom
        ).hom.app A (eX.hom.hom.app A
          ((fppfHomogeneousQuotientProjection H I).app A (ULift.up g)))).down := (rfl)
    _ = _ := by
      have hinv := congrArg (fun α ↦ α.hom.app A
        ((fppfHomogeneousQuotientProjection H I).app A (ULift.up g))) eX.hom_inv_id
      simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
        ConcreteCategory.comp_apply, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app,
        ConcreteCategory.id_apply] at hinv
      rw [hmap]
      simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
        ConcreteCategory.comp_apply]
      rw [hinv, fppfHomogeneousQuotientCongr_hom_app_projection]

end

end CommHopfAlgCat
