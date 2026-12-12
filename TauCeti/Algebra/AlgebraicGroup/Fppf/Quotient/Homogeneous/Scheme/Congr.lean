/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Congr
public import TauCeti.Algebra.AlgebraicGroup.Fppf.Quotient.Homogeneous.Scheme.Basic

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
* `CommHopfAlgCat.comp_representedQuotientCongr_hom` and
  `CommHopfAlgCat.comp_representedQuotientCongr_inv`: its value and that of its inverse on
  points.
* `CommHopfAlgCat.representedQuotientTranslation_hom_comp_representedQuotientCongr_hom`: it turns
  translation by `g` into translation by `φ(g)`.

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
isomorphism `X ≅ Y` over `Spec R` inducing `gN ↦ φ(g)N'` on points. Through
`CommHopfAlgCat.fppfHomogeneousQuotientCongr`, `X` also represents `G'/N'`, so this is the
canonical isomorphism `CommHopfAlgCat.representedQuotientIso` of two schemes representing
`G'/N'`. -/
def representedQuotientCongr : X ≅ Y :=
  representedQuotientIso H' I' ((fppfHomogeneousQuotientCongr e I I' h).symm ≪≫ eX) eY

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
  have hg : WithConv.toConv (((g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)).comp
      (e.inv.hom : H →ₐ[R] H'))) = g := by
    ext x
    simp
  rw [representedQuotientCongr, representedQuotientIso_hom,
    ← comp_fppfHomogeneousQuotientSchemeMap H' le_rfl
      ((fppfHomogeneousQuotientCongr e I I' h).symm ≪≫ eX) eY]
  simp [hg]

/-- **The inverse isomorphism of representing schemes on points.** For every value algebra `A`
and every `g' ∈ G'(A)`, it sends the `A`-point of `Y` representing `g'N'` to the `A`-point of `X`
representing `φ⁻¹(g')N`, where `φ⁻¹(g') = g' ∘ e⁻¹`. -/
@[reassoc (attr := simp)]
theorem comp_representedQuotientCongr_inv (A : ((CommAlgCat.{u} R)ᵒᵖ)ᵒᵖ)
    (g : HopfAlgebra.points (R := R) (H := H') A.unop.unop) :
    dsimp% (eY.hom.hom.app A ((fppfHomogeneousQuotientProjection H' I').app A (ULift.up g))).down ≫
        (representedQuotientCongr e I I' h eX eY).inv =
      (eX.hom.hom.app A ((fppfHomogeneousQuotientProjection H I).app A
        (ULift.up (WithConv.toConv (g.ofConv.comp (e.inv.hom : H →ₐ[R] H')))))).down := by
  rw [representedQuotientCongr, representedQuotientIso_inv,
    comp_fppfHomogeneousQuotientSchemeMap H' le_rfl eY
      ((fppfHomogeneousQuotientCongr e I I' h).symm ≪≫ eX)]
  simp

/-- **Translation along an isomorphism of groups.** The isomorphism `X ≅ Y` turns left translation
by an `R`-point `g` of `G` on `X` into left translation by `φ(g) = g ∘ e` on `Y`. -/
@[reassoc]
theorem representedQuotientTranslation_hom_comp_representedQuotientCongr_hom
    (g : HopfAlgebra.points (R := R) (H := H) (CommAlgCat.of R R)) :
    (representedQuotientTranslation H I eX g).hom ≫ (representedQuotientCongr e I I' h eX eY).hom =
      (representedQuotientCongr e I I' h eX eY).hom ≫
        (representedQuotientTranslation H' I' eY
          (WithConv.toConv (g.ofConv.comp (e.hom.hom : H' →ₐ[R] H)))).hom := by
  apply (CommAlgCat.pointsSheafFunctor R).map_injective
  simp [representedQuotientCongr, pointsSheafFunctor_map_fppfHomogeneousQuotientSchemeMap,
    fppfHomogeneousQuotientTranslation_hom_comp_congr_hom_assoc]

end

end CommHopfAlgCat
