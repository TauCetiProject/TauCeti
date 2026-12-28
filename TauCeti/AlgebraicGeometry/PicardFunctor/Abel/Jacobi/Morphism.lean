/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.ComponentBaseChange

/-!
# The normalized Abel–Jacobi morphism into the degree-zero Picard component

For a smooth proper family of geometrically connected curves with a section, the class of
the difference of the graph of a point and the graph of the section defines a morphism to the
degree-zero Picard component whenever it is representable. It sends the given section to
the identity and commutes with base change of the family and the section.

For any scheme representing the degree-zero Picard fppf sheaf, the represented Abel–Jacobi
morphism of the base-changed family is the base change of the represented Abel–Jacobi morphism
(`isPullback_abelJacobi_baseChange`).

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Exercise 6.21 and Section 9.3.
-/

public section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S S' X : Scheme.{u}} (f : X ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

section Represented

variable {J : Over S}
  (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)
  (g : S' ⟶ S)

/-- If `J` represents the degree-zero Picard fppf sheaf, the Abel–Jacobi image in the pullback of
`J` of a point of the pulled-back curve corresponds to the Abel–Jacobi image in `J` of the same
point over the original base. -/
theorem homEquiv_symm_comp_abelJacobi_baseChangeRepresentableBy {T : Over S'}
    (x : T ⟶ Over.mk (pullback.fst g f)) :
    ((Over.mapPullbackAdj g).homEquiv T J).symm
        (x ≫ abelJacobi (pullback.fst g f) (baseChangeSection_fst f x₀ hx₀ (Over.mk g))
          (relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy f g hPic)) =
      baseChangePointToBase f g x ≫ abelJacobi f hx₀ hPic := by
  apply hPic.homEquiv.injective
  refine (relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy_homEquiv f g hPic _).symm.trans
    ?_
  rw [homEquiv_comp_abelJacobi, homEquiv_comp_abelJacobi]
  exact relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_abelJacobiMapToPicZeroFppf
    f g hx₀ x

/-- **The represented Abel–Jacobi morphism commutes with base change.** If `J` represents the
degree-zero Picard fppf sheaf of `f`, the Abel–Jacobi morphism of the pulled-back family, into the
pullback of `J` with its induced representation, is the base change of the Abel–Jacobi morphism
of `f`. -/
theorem isPullback_abelJacobi_baseChange :
    IsPullback (pullback.snd g f)
      (abelJacobi (pullback.fst g f) (baseChangeSection_fst f x₀ hx₀ (Over.mk g))
        (relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy f g hPic)).left
      (abelJacobi f hx₀ hPic).left (pullback.fst J.hom g) := by
  have h := congrArg (fun φ ↦ φ.left)
    (homEquiv_symm_comp_abelJacobi_baseChangeRepresentableBy f hx₀ hPic g (𝟙 _))
  rw [Over.mapPullbackAdj_homEquiv_symm_left, Category.id_comp, Over.comp_left,
    baseChangePointToBase_left, Over.id_left, Category.id_comp] at h
  refine .of_bot ?_ h.symm (IsPullback.of_hasPullback J.hom g)
  rw [Over.w, ← Over.pullback_obj_hom, Over.w]
  exact (IsPullback.of_hasPullback g f).flip

end Represented

variable [HasPicardComponent f 0]

/-- The chosen section maps to the identity of the degree-zero Picard component. -/
@[simp]
theorem basePoint_comp_abelJacobi (T : Over S) :
    basePoint hx₀ T ≫ abelJacobi f hx₀ (picardComponentZeroRepresentableBy f) = 1 := by
  apply (picardComponentZeroHomMulEquiv f T).injective
  rw [map_one]
  apply Multiplicative.toAdd.injective
  exact (picardComponentZeroHomMulEquiv_toAdd f _).trans
    (homEquiv_basePoint_comp_abelJacobi f hx₀ _ T)

variable (g : S' ⟶ S)

/-- Under the Picard component base-change isomorphism, the image of a point of the
pulled-back curve corresponds to the image of the same point over the original base. -/
theorem homEquiv_symm_comp_abelJacobi_baseChange {T : Over S'}
    (x : T ⟶ Over.mk (pullback.fst g f)) :
    ((Over.mapPullbackAdj g).homEquiv T (picardComponent f 0)).symm
        (x ≫ abelJacobi (pullback.fst g f) (baseChangeSection_fst f x₀ hx₀ (Over.mk g))
          (picardComponentZeroRepresentableBy (pullback.fst g f)) ≫
          (picardComponentBaseChangeIso f g 0).hom) =
      baseChangePointToBase f g x ≫ abelJacobi f hx₀ (picardComponentZeroRepresentableBy f) := by
  apply (picardComponentZeroRepresentableBy f).homEquiv.injective
  rw [← Category.assoc, picardComponentZeroRepresentableBy_homEquiv_baseChange,
    homEquiv_comp_abelJacobi, homEquiv_comp_abelJacobi]
  exact relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_abelJacobiMapToPicZeroFppf
    f g hx₀ x

/-- The normalized Abel–Jacobi morphism of the pulled-back curve is the pullback of the
original morphism, via the canonical isomorphisms of the source and target. -/
theorem abelJacobi_comp_baseChangeIso_hom :
    abelJacobi (pullback.fst g f) (baseChangeSection_fst f x₀ hx₀ (Over.mk g))
        (picardComponentZeroRepresentableBy (pullback.fst g f)) ≫
        (picardComponentBaseChangeIso f g 0).hom =
      ((baseChangePointEquiv f g (Over.mk (pullback.fst g f))).trans
        ((Over.mapPullbackAdj g).homEquiv _ (Over.mk f))) (𝟙 _) ≫
          (Over.pullback g).map (abelJacobi f hx₀ (picardComponentZeroRepresentableBy f)) := by
  apply ((Over.mapPullbackAdj g).homEquiv _ (picardComponent f 0)).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, baseChangePointEquiv_apply]
  simpa only [Category.id_comp] using
    homEquiv_symm_comp_abelJacobi_baseChange f hx₀ g (𝟙 _)

end

end TauCeti.AlgebraicGeometry
