/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.ComponentBaseChange

/-!
# The normalized Abel–Jacobi morphism into the degree-zero Picard component

For a smooth proper family of geometrically connected curves with a section, the class of
the difference of the graph of a point and the graph of the section defines a morphism to the
degree-zero Picard component whenever it is representable. It sends the given section to
the identity and commutes with base change of the family and the section.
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
  [HasPicardComponent f 0] {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- The normalized Abel–Jacobi morphism sends a point to the class of its graph divisor
minus the graph divisor of the given section. -/
def abelJacobiMorphism : Over.mk f ⟶ picardComponent f 0 :=
  (picardComponentZeroRepresentableBy f).homEquiv.symm
    ((abelJacobiMapToPicZeroFppf f hx₀).app (op (Over.mk f)) ⟨𝟙 _⟩)

/-- The Abel–Jacobi morphism on points over any test scheme is the normalized Abel–Jacobi
class in the degree-zero Picard fppf sheaf. -/
theorem picardComponentZeroRepresentableBy_homEquiv_comp_abelJacobiMorphism
    {T : Over S} (x : T ⟶ Over.mk f) :
    (picardComponentZeroRepresentableBy f).homEquiv (x ≫ abelJacobiMorphism f hx₀) =
      (abelJacobiMapToPicZeroFppf f hx₀).app (op T) ⟨x⟩ := by
  rw [Functor.RepresentableBy.homEquiv_comp, abelJacobiMorphism, Equiv.apply_symm_apply]
  refine (ConcreteCategory.congr_hom
    ((abelJacobiMapToPicZeroFppf f hx₀).naturality x.op) ⟨𝟙 _⟩).symm.trans ?_
  simp

/-- The chosen section maps to the identity of the degree-zero Picard component. -/
theorem basePoint_comp_abelJacobiMorphism (T : Over S) :
    basePoint hx₀ T ≫ abelJacobiMorphism f hx₀ = 1 := by
  apply (picardComponentZeroHomMulEquiv f T).injective
  rw [map_one]
  apply Multiplicative.toAdd.injective
  exact (picardComponentZeroHomMulEquiv_toAdd f _).trans
    ((picardComponentZeroRepresentableBy_homEquiv_comp_abelJacobiMorphism f hx₀ _).trans
      (abelJacobiMapToPicZeroFppf_app_basePoint f hx₀ (op T)))

variable (g : S' ⟶ S)

/-- Under the Picard component base-change isomorphism, the image of a point of the
pulled-back curve corresponds to the image of the same point over the original base. -/
theorem homEquiv_symm_comp_abelJacobiMorphism_baseChange {T : Over S'}
    (x : T ⟶ Over.mk (pullback.fst g f)) :
    ((Over.mapPullbackAdj g).homEquiv T (picardComponent f 0)).symm
        (x ≫ abelJacobiMorphism (pullback.fst g f) (baseChangeSection_fst f x₀ hx₀ (Over.mk g)) ≫
          (picardComponentZeroBaseChangeIso f g).hom) =
      baseChangePointToBase f g x ≫ abelJacobiMorphism f hx₀ := by
  apply (picardComponentZeroRepresentableBy f).homEquiv.injective
  rw [← Category.assoc, picardComponentZeroRepresentableBy_homEquiv_baseChange,
    picardComponentZeroRepresentableBy_homEquiv_comp_abelJacobiMorphism,
    picardComponentZeroRepresentableBy_homEquiv_comp_abelJacobiMorphism]
  exact relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_abelJacobiMapToPicZeroFppf f g hx₀ x

/-- The normalized Abel–Jacobi morphism of the pulled-back curve is the pullback of the
original morphism, via the canonical isomorphisms of the source and target. -/
theorem abelJacobiMorphism_comp_baseChangeIso_hom :
    abelJacobiMorphism (pullback.fst g f) (baseChangeSection_fst f x₀ hx₀ (Over.mk g)) ≫
        (picardComponentZeroBaseChangeIso f g).hom =
      ((baseChangePointEquiv f g (Over.mk (pullback.fst g f))).trans
        ((Over.mapPullbackAdj g).homEquiv _ (Over.mk f))) (𝟙 _) ≫
          (Over.pullback g).map (abelJacobiMorphism f hx₀) := by
  apply ((Over.mapPullbackAdj g).homEquiv _ (picardComponent f 0)).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm]
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply, baseChangePointEquiv_apply]
  simpa only [Category.id_comp] using
    homEquiv_symm_comp_abelJacobiMorphism_baseChange f hx₀ g (𝟙 _)

end

end TauCeti.AlgebraicGeometry
