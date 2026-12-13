/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.PointSeparation
public import TauCeti.AlgebraicGeometry.PicardFunctor.Abel.Represented
import TauCeti.AlgebraicGeometry.PicardFunctor.SheafPoints
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Universal injectivity of the represented Abel–Jacobi morphism

For a smooth proper pointed curve family whose field-valued fibres have positive genus,
the Abel–Jacobi morphism into a scheme representing the degree-zero Picard fppf sheaf is
universally injective. Field-valued point separation in the relative Picard presheaf
survives sheafification because the Picard comparison is injective at field-valued points.
If the representing scheme is separated over the base, the morphism is finite.

See J. S. Milne, *Jacobian Varieties*, Section 2.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]
  [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S)

/-- On a field-valued fibre of positive genus, the normalized Abel–Jacobi map into the relative
degree-zero Picard fppf sheaf separates points. -/
theorem abelJacobiMapToPicZeroFppf_app_injective {K : Type u} [Field K]
    (ξ : Spec (.of K) ⟶ S)
    (hg : Nontrivial (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback ξ f)).obj 1)) :
    Function.Injective ((abelJacobiMapToPicZeroFppf f hx₀).app (op (Over.mk ξ))) := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsIntegral (pullback ξ f) :=
    GeometricallyIntegral.geometrically_isIntegral ξ _ _ (IsPullback.of_hasPullback ξ f).flip
  let T := op (Over.mk ξ)
  have hinj : Function.Injective ((relativePicardDegreeZeroToFppfSheaf f).app T) := by
    intro c d h
    apply (AddCommGrpCat.mono_iff_injective ((relativePicardDegreeZeroAddPresheafι f).app T)).mp
      inferInstance
    apply relativePicardToFppfSheaf_app_injective f ξ
    simpa only [relativePicardDegreeZeroFppfSheafι_hom_app_toFppfSheaf f (T := T)] using
      congrArg ((relativePicardDegreeZeroFppfSheafι f).hom.app T) h
  intro x y h
  apply abelJacobiMap_app_injective_of_nontrivial_cohomology f hx₀ ξ hg
  rw [abelJacobiMapToPicZeroFppf_app_apply, abelJacobiMapToPicZeroFppf_app_apply] at h
  have h' := (relativePicardDegreeZeroAddPresheafAddEquiv f T).injective (hinj h)
  have h'' := congrArg (fun a ↦ (relativePicardDegreeZeroFunctorι f).app T
    (Additive.toMul a)) h'
  have hx := abelJacobiMapToPicZero_app_apply_val f hx₀ (T := op (Over.mk ξ)) x
  have hy := abelJacobiMapToPicZero_app_apply_val f hx₀ (T := op (Over.mk ξ)) y
  refine hx.symm.trans (Eq.trans ?_ hy)
  simpa only [toMul_ofMul, relativePicardDegreeZeroFunctorι_app_mk] using h''

variable {J : Over S}
  (hPic : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)

/-- The represented Abel–Jacobi morphism is universally injective if all field-valued fibres of
the curve have positive genus. -/
theorem universallyInjective_abelJacobi
    (hg : ∀ (K : Type u) [Field K] (ξ : Spec (.of K) ⟶ S),
      Nontrivial (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback ξ f)).obj 1)) :
    UniversallyInjective (abelJacobi f hx₀ hPic).left := by
  let a := abelJacobi f hx₀ hPic
  apply ((tfae_universallyInjective a.left).out 1 2).mpr
  intro K _ x y h
  let ξ := x ≫ f
  have hy : y ≫ f = ξ := by
    simpa only [Category.assoc, Over.w, Over.mk_hom, ξ] using
      congrArg (· ≫ J.hom) h.symm
  let x' : Over.mk ξ ⟶ Over.mk f := Over.homMk x
  let y' : Over.mk ξ ⟶ Over.mk f := Over.homMk y hy
  have hcomp : x' ≫ a = y' ≫ a := Over.OverMorphism.ext h
  have hclass := congrArg hPic.homEquiv hcomp
  rw [homEquiv_comp_abelJacobi, homEquiv_comp_abelJacobi] at hclass
  have hp := abelJacobiMapToPicZeroFppf_app_injective f hx₀ ξ (hg K ξ) hclass
  exact congrArg (fun p : ULift (Over.mk ξ ⟶ Over.mk f) ↦ p.down.left) hp

/-- The represented Abel–Jacobi morphism is finite if the representing scheme is separated over
the base and all field-valued fibres of the curve have positive genus. -/
theorem isFinite_abelJacobi [IsSeparated J.hom]
    (hg : ∀ (K : Type u) [Field K] (ξ : Spec (.of K) ⟶ S),
      Nontrivial (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback ξ f)).obj 1)) :
    IsFinite (abelJacobi f hx₀ hPic).left := by
  have := universallyInjective_abelJacobi f hx₀ hPic hg
  have : IsProper ((abelJacobi f hx₀ hPic).left ≫ J.hom) := by
    rw [Over.w]
    exact inferInstanceAs (IsProper f)
  have := IsProper.of_comp (abelJacobi f hx₀ hPic).left J.hom
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end TauCeti.AlgebraicGeometry
