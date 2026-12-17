/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Jacobi.Morphism
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.ComponentBaseChangeComposition

/-!
# Successive base changes of the Abel–Jacobi morphism

The Abel–Jacobi maps defined by direct and successive base change agree under the canonical
comparison of the curves and the induced pullback on the degree-zero Picard components.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {X S S' S'' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (h : S'' ⟶ S')
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [HasPicardComponent f 0] {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

private noncomputable def curveComparison :
    Over.mk (pullback.fst (h ≫ g) f) ⟶ Over.mk (pullback.fst h (pullback.fst g f)) :=
  Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp)

private theorem abelJacobi_baseChangeIso_hom_comp :
    (curveComparison f g h ≫
      abelJacobi (pullback.fst h (pullback.fst g f))
        (baseChangeSection_fst (pullback.fst g f) (baseChangeSection f x₀ hx₀ (Over.mk g))
          (baseChangeSection_fst f x₀ hx₀ (Over.mk g)) (Over.mk h))
        (picardComponentZeroRepresentableBy (pullback.fst h (pullback.fst g f))) ≫
      (picardComponentZeroBaseChangeIso (pullback.fst g f) h).hom ≫
      (Over.pullback h).map (picardComponentZeroBaseChangeIso f g).hom) ≫
        (Over.pullbackComp h g).inv.app (picardComponent f 0) =
    abelJacobi (pullback.fst (h ≫ g) f) (baseChangeSection_fst f x₀ hx₀ (Over.mk (h ≫ g)))
        (picardComponentZeroRepresentableBy (pullback.fst (h ≫ g) f)) ≫
      (picardComponentZeroBaseChangeIso f (h ≫ g)).hom := by
  apply ((Over.mapPullbackAdj (h ≫ g)).homEquiv _ _).symm.injective
  rw [Over.pullbackComp_homEquiv_symm, ← Category.assoc (curveComparison f g h),
    ← Category.assoc (curveComparison f g h ≫ _),
    (Over.mapPullbackAdj h).homEquiv_naturality_right_symm, Category.assoc (curveComparison f g h),
    homEquiv_symm_comp_abelJacobi_baseChange (pullback.fst g f)
      (baseChangeSection_fst f x₀ hx₀ (Over.mk g)) h (curveComparison f g h),
    Category.assoc (baseChangePointToBase (pullback.fst g f) h (curveComparison f g h)),
    homEquiv_symm_comp_abelJacobi_baseChange f hx₀ g]
  have hdirect := homEquiv_symm_comp_abelJacobi_baseChange f hx₀ (h ≫ g)
    (𝟙 (Over.mk (pullback.fst (h ≫ g) f)))
  rw [Category.id_comp] at hdirect
  rw [hdirect, ← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  simp [curveComparison, Category.assoc]

/-- Identifying the direct and successive base changes of the pointed curve and pulling back
line-bundle classes identifies their Abel–Jacobi morphisms. -/
theorem abelJacobi_comp_relativePicardDegreeZeroRepresentedPullback_baseChange_comp :
    (Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp) :
      Over.mk (pullback.fst (h ≫ g) f) ⟶ Over.mk (pullback.fst h (pullback.fst g f))) ≫
      abelJacobi (pullback.fst h (pullback.fst g f))
        (baseChangeSection_fst (pullback.fst g f) (baseChangeSection f x₀ hx₀ (Over.mk g))
          (baseChangeSection_fst f x₀ hx₀ (Over.mk g)) (Over.mk h))
        (picardComponentZeroRepresentableBy (pullback.fst h (pullback.fst g f))) ≫
      relativePicardDegreeZeroRepresentedPullback
        (Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp) :
          Over.mk (pullback.fst (h ≫ g) f) ⟶ Over.mk (pullback.fst h (pullback.fst g f)))
        (picardComponentZeroRepresentableBy (pullback.fst (h ≫ g) f))
        (picardComponentZeroRepresentableBy (pullback.fst h (pullback.fst g f))) =
    abelJacobi (pullback.fst (h ≫ g) f) (baseChangeSection_fst f x₀ hx₀ (Over.mk (h ≫ g)))
      (picardComponentZeroRepresentableBy (pullback.fst (h ≫ g) f)) := by
  have he := abelJacobi_baseChangeIso_hom_comp f g h hx₀
  have hc := picardComponentZeroBaseChangeIso_inv_comp f g h
  have he' := congrArg (fun m ↦ m ≫ (picardComponentZeroBaseChangeIso f (h ≫ g)).inv) he
  simp only [Category.assoc] at he'
  rw [← hc] at he'
  simp only [← Functor.map_comp_assoc, Iso.hom_inv_id, Category.comp_id] at he'
  rw [(Over.pullback h).map_id, Category.id_comp, Iso.hom_inv_id_assoc] at he'
  exact he'

end TauCeti.AlgebraicGeometry
