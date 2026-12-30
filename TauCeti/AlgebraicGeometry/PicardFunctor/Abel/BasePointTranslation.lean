/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.CurveDifference
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Trivialization
import TauCeti.CategoryTheory.Sites.EpiMono
import TauCeti.CategoryTheory.Subfunctor.Representable
import TauCeti.CategoryTheory.Yoneda

/-!
# Translating Picard components to degree zero by a base point

Let `f : X ⟶ S` be a smooth proper geometrically connected family of curves with a section `x₀`.
The class of `𝒪(d x₀)` is a section of `Picᵈ_{X/S}`, namely `d` times the degree-one class of
`𝒪(x₀)` (`picardComponentZSMul_abelMapToPicOneFppf_basePoint`). Translation by it
(`picardComponentIsoOfSection`) identifies `Picᵈ_{X/S}` with any scheme `J` representing the
degree-zero Picard sheaf, such as the Jacobian: `L ↦ L(-d x₀)`. This isomorphism carries the Abel
morphism `D ↦ 𝒪(D)` to the normalized Abel–Jacobi morphism `D ↦ 𝒪(D - d x₀)`.

## Main declarations

* `TauCeti.AlgebraicGeometry.picardComponentBasePoint`: the section of `Picᵈ_{X/S}` given by the
  class of `𝒪(d x₀)`;
* `TauCeti.AlgebraicGeometry.picardComponentZSMul_abelMapToPicOneFppf_basePoint`: this section is
  `d` times the degree-one class of `𝒪(x₀)`;
* `TauCeti.AlgebraicGeometry.abelMorphismOfDegree_comp_picardComponentIsoOfSection_hom`:
  translation by this section carries the Abel morphism to the normalized Abel–Jacobi morphism.

## References

* J. S. Milne, *Jacobian varieties*, in *Arithmetic Geometry* (G. Cornell, J. H. Silverman,
  eds.), Springer, 1986, Sections 4 and 5 (the maps `D ↦ 𝒪(D - d P)` from `Symᵈ X` to the
  Jacobian).
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

section BasePoint

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  [GeometricallyConnected f] {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) (d : ℕ) [HasPicardComponent f d]

/-- The section of `Picᵈ_{X/S}` given by the class of `𝒪(d x₀)`, for a section `x₀` of the
curve. -/
def picardComponentBasePoint : 𝟙_ (Over S) ⟶ picardComponent f d :=
  (picardComponentRepresentableBy f d).homEquiv.symm (basePointClass f hx₀ d (op (𝟙_ (Over S))))

/-- Over a test scheme `T`, the section `picardComponentBasePoint` is the class of `d` times the
divisor of the base point on `X_T`. -/
theorem picardComponentRepresentableBy_homEquiv_toUnit_comp_picardComponentBasePoint_val
    (T : Over S) :
    ((picardComponentRepresentableBy f d).homEquiv
        (toUnit T ≫ picardComponentBasePoint f hx₀ d)).val =
      (basePointClass f hx₀ d (op T)).val := by
  rw [(picardComponentRepresentableBy f d).homEquiv_comp_val, picardComponentBasePoint,
    Equiv.apply_symm_apply]
  exact map_basePointClass_val f hx₀ d (toUnit T).op

omit [HasPicardComponent f d] in
/-- The class of `𝒪(d x₀)` is `d` times the class of `𝒪(x₀)`. -/
theorem basePointClass_val_eq_nsmul (T : Over S) :
    (basePointClass f hx₀ d (op T)).val =
      d • (abelMapToPicFppf f).app (op T) ⟨basePoint hx₀ T⟩ := by
  rw [basePointClass_val, abelMapToPicFppf_app_eq_relativePicardToFppfSheafOfMul,
    ← abelMapMonoidHom_apply, ← abelMapMonoidHom_apply, map_pow]
  induction d with
  | zero => rw [pow_zero, zero_smul]; exact relativePicardToFppfSheafOfMul_app_one f
  | succ d ih =>
    rw [pow_succ, succ_nsmul, ← ih]
    exact relativePicardToFppfSheafOfMul_app_mul f _ _

/-- The section `picardComponentBasePoint` is `d` times the degree-one class of `𝒪(x₀)`. -/
theorem picardComponentZSMul_abelMapToPicOneFppf_basePoint :
    picardComponentZSMul ((abelMapToPicOneFppf f).app (op (Over.mk (𝟙 S))) ⟨basePoint hx₀ _⟩) d
      (mul_one _) = picardComponentBasePoint f hx₀ d := by
  refine (picardComponentRepresentableBy f d).homEquiv.injective (Subtype.ext ?_)
  rw [picardComponentRepresentableBy_homEquiv_picardComponentZSMul_val,
    picardComponentBasePoint, Equiv.apply_symm_apply, abelMapToPicOneFppf_app_val,
    natCast_zsmul]
  exact (basePointClass_val_eq_nsmul f hx₀ d _).symm

variable [HasPicardComponent f 0] {J : Over S}
  (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)

/-- **Translation by the base point normalizes the Abel morphism.** The class of `𝒪(D)`, translated
to degree zero by `L ↦ L(-d x₀)`, is the normalized class of `𝒪(D - d x₀)`. -/
@[reassoc (attr := simp)]
theorem abelMorphismOfDegree_comp_picardComponentIsoOfSection_hom {D : Over S}
    (rD : (relativeEffectiveCartierDegreeSubfunctor f d).toFunctor.RepresentableBy D) :
    abelMorphismOfDegree f rD (picardComponentRepresentableBy f d) ≫
        (picardComponentIsoOfSection (picardComponentBasePoint f hx₀ d) hPic).hom =
      abelJacobiMorphismOfDegree f hx₀ hPic rD := by
  apply hPic.homEquiv.injective
  apply Sheaf.injective_app_of_mono (relativePicardDegreeZeroFppfSheafι f) (op D)
  refine (relativePicardDegreeZeroFppfSheafι_hom_app_homEquiv_comp_picardComponentIsoOfSection_hom
    (picardComponentBasePoint f hx₀ d) hPic _).trans ?_
  rw [homEquiv_abelJacobiMorphismOfDegree,
    picardComponentRepresentableBy_homEquiv_toUnit_comp_picardComponentBasePoint_val,
    homEquiv_abelMorphismOfDegree,
    Functor.RepresentableBy.representableByUliftFunctorEquiv_symm_homEquiv_apply]
  exact (relativePicardDegreeZeroFppfSheafι_hom_app_abelJacobiMapOfDegreeToPicZeroFppf_app f hx₀
    (rD.homEquiv (𝟙 D))).symm

end BasePoint

end

end TauCeti.AlgebraicGeometry
