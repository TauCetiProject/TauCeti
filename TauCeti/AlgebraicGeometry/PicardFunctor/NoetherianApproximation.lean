/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Noetherian.Approximation
public import TauCeti.AlgebraicGeometry.PicardFunctor.Limit

/-!
# Noetherian approximation of relative Picard sections

For a quasi-compact quasi-separated family over a Noetherian scheme `S`, the relative Picard
group on a test scheme affine over `S` is a colimit of relative Picard groups on Noetherian test
schemes affine and of finite type over `S`. In particular, this applies to any affine test
scheme over a field, even when its coordinate algebra is not of finite type.
The approximation comes from `Scheme.Hom.exists_isLimit_finiteType_of_isAffineHom`
and the colimit comparison from `IsLimit.isColimitRelativePicardPresheaf`.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, p. 15 of the preprint, for reduction to Noetherian tests.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry

namespace CategoryTheory.Over

universe u

/-- For a quasi-compact quasi-separated family over a Noetherian base, sections of the relative
Picard presheaf on a test scheme affine over the base are computed as a filtered colimit of
sections on Noetherian schemes affine and locally of finite type over the base. -/
theorem exists_isColimit_relativePicardPresheaf_of_isAffineHom
    {S X : Scheme.{u}} [IsNoetherian S] (T : Over S) [IsAffineHom T.hom]
    (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f] :
    ∃ (I : Type u) (_ : SmallCategory I) (_ : IsCofiltered I) (D : I ⥤ Over S)
      (π : (Functor.const I).obj T ⟶ D),
      Nonempty (IsLimit (Cone.mk T π)) ∧
      (∀ ⦃i j : I⦄ (g : i ⟶ j), IsAffineHom (D.map g).left) ∧
      (∀ i, IsNoetherian (D.obj i).left ∧ IsAffineHom (D.obj i).hom ∧
        LocallyOfFiniteType (D.obj i).hom) ∧
      Nonempty (IsColimit ((relativePicardPresheaf f).mapCocone (Cone.mk T π).op)) := by
  obtain ⟨I, hI, hcof, D, π, ⟨hc⟩, htrans, hstage⟩ :=
    T.exists_isLimit_noetherian_of_isAffineHom
  let := hI
  let := hcof
  let i₀ : I := Classical.choice hcof.nonempty
  have {i j : I} (g : i ⟶ j) : IsAffineHom (D.map g).left := htrans g
  have : CompactSpace (D.obj i₀).left := (hstage i₀).1.toCompactSpace
  have : IsLocallyNoetherian (D.obj i₀).left := (hstage i₀).1.toIsLocallyNoetherian
  exact ⟨I, hI, hcof, D, π, ⟨hc⟩, htrans, hstage, ⟨hc.isColimitRelativePicardPresheaf f i₀⟩⟩

end CategoryTheory.Over
