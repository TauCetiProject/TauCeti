/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Curve.Pullback
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Rigidified
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Poincare

/-!
# Universal families for Picard pullback to a pointed curve

Let `G` be a monoid scheme with a preconnected, locally Noetherian representative `P`
of its rigidified Picard-zero functor. Let `J` represent the degree-zero fppf Picard sheaf
of a pointed smooth proper geometrically connected curve. If the relative degree-zero
presheaf maps isomorphically to its fppf sheafification, `J` carries a universal rigidified
bundle. Pullback of classes along a pointed morphism from the curve to `G` identifies the
two pulled-back universal bundles and preserves their trivializations along the marked
section. This comparison characterizes the represented morphism `P ⟶ J`.

## References

* J. S. Milne, *Jacobian Varieties*, Lemmas 6.8 and 6.9.
* The rigidified class comparison, isomorphism, and uniqueness theorems for monoid scheme
  homomorphisms in `TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.MonoidScheme.Represented`
  provide the formal model for the pointed curve statements below.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory MonObj Opposite
  TauCeti.AlgebraicGeometry TauCeti.GroupScheme Over.Hom

namespace CategoryTheory.Functor.RepresentableBy

universe u

noncomputable section

variable {S X : Scheme.{u}} {G P J : Over S} [MonObj G]
  {f : X ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [IsLocallyNoetherian P.left] [PreconnectedSpace P.left]
  {x₀ : S ⟶ X} (hx₀ : x₀ ≫ f = 𝟙 S) [IsIso (relativePicardDegreeZeroToFppfSheaf f)]
  (hP : (rigidifiedPicardZeroFunctor G ⋙ forget CommGrpCat).RepresentableBy P)
  (g : Over.mk f ⟶ G) (hg : x₀ ≫ g.left = η[G].left)
  (hJ : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙ forget AddCommGrpCat).RepresentableBy J)

/-- A point of the represented pullback classifies the rigidified pullback along the
pointed curve morphism, on every test scheme. -/
theorem rigidifiedPicardDegreeZeroFunctorι_app_homEquiv_comp_picardZeroPullbackMap
    {T : Over S} (a : T ⟶ P) :
    (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀).app (op T)
        ((hJ.toRigidifiedPicardDegreeZero x₀ hx₀).homEquiv (a ≫ hP.picardZeroPullbackMap g hJ)) =
      (rigidifiedPicardFunctorPullback hx₀ (η[G].w.trans Over.tensorUnit_hom) g hg).app (op T)
        ((rigidifiedPicardZeroFunctorι G).app (op T) (hP.homEquiv a)) := by
  let b := (picardZeroPullback ⟨hP⟩ g).app (op T) (hP.homEquiv a)
  have he : (hJ.toRigidifiedPicardDegreeZero x₀ hx₀).homEquiv (a ≫ hP.picardZeroPullbackMap g hJ) =
      (relativePicardDegreeZeroToRigidified f x₀ hx₀).app (op T) b := by
    rw [hJ.toRigidifiedPicardDegreeZero_homEquiv_apply,
      hP.homEquiv_comp_picardZeroPullbackMap]
    simp [b]
  rw [he, relativePicardDegreeZeroToRigidified_comp_rigidifiedPicardDegreeZeroFunctorι_app_apply]
  apply (ConcreteCategory.bijective_of_isIso
    ((rigidifiedPicardFunctorIso f x₀ hx₀).hom.app (op T))).1
  rw [Iso.inv_hom_id_app_apply]
  exact relativePicardDegreeZeroFunctorι_app_picardZeroPullback_of_pointed
    ⟨hP⟩ g hx₀ hg (op T) (hP.homEquiv a)

/-- Pullback on the curve factor and pullback on the parameter factor give the same
rigidified class of the universal family. -/
theorem mk_pullback_rigidifiedPicardZeroUniversalBundle_eq_mk_pullback_picardZeroPullbackMap :
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      ((baseChangeSection_comp_whiskerLeft_left hx₀ (η[G].w.trans Over.tensorUnit_hom) g hg P).trans
        (Category.id_comp _).symm) hP.rigidifiedPicardZeroUniversalBundle) =
    RigidifiedLineBundleClass.mk (RigidifiedLineBundle.pullback
      (baseChangeSection_comp_baseChangeMap f x₀ hx₀ (hP.picardZeroPullbackMap g hJ))
      (hJ.toRigidifiedPicardDegreeZero x₀ hx₀).degreeZeroPoincareLineBundle) := by
  rw [mk_pullback_degreeZeroPoincareLineBundle,
    ← Category.id_comp (hP.picardZeroPullbackMap g hJ),
    rigidifiedPicardDegreeZeroFunctorι_app_homEquiv_comp_picardZeroPullbackMap
      hx₀ hP g hg hJ]
  exact hP.mk_pullback_rigidifiedPicardZeroUniversalBundle_of_pointed hx₀ g hg

/-- The two pulled-back universal line bundles are isomorphic with their marked-section
trivializations preserved. -/
theorem exists_iso_pullback_rigidifiedPicardZeroUniversalBundle_of_pointed :
    Nonempty (RigidifiedIso
      (RigidifiedLineBundle.pullback
        ((baseChangeSection_comp_whiskerLeft_left hx₀ (η[G].w.trans Over.tensorUnit_hom)
          g hg P).trans (Category.id_comp _).symm) hP.rigidifiedPicardZeroUniversalBundle)
      (RigidifiedLineBundle.pullback
        (baseChangeSection_comp_baseChangeMap f x₀ hx₀ (hP.picardZeroPullbackMap g hJ))
        (hJ.toRigidifiedPicardDegreeZero x₀ hx₀).degreeZeroPoincareLineBundle)) :=
  RigidifiedLineBundleClass.mk_eq_mk_iff.mp
    (mk_pullback_rigidifiedPicardZeroUniversalBundle_eq_mk_pullback_picardZeroPullbackMap
      hx₀ hP g hg hJ)

/-- The rigidified comparison of the universal bundles characterizes the induced map
to the degree-zero Picard representative. -/
theorem eq_picardZeroPullbackMap_iff (d : P ⟶ J) :
    d = hP.picardZeroPullbackMap g hJ ↔
      Nonempty (RigidifiedIso
        (RigidifiedLineBundle.pullback
          ((baseChangeSection_comp_whiskerLeft_left hx₀ (η[G].w.trans Over.tensorUnit_hom)
            g hg P).trans (Category.id_comp _).symm) hP.rigidifiedPicardZeroUniversalBundle)
        (RigidifiedLineBundle.pullback (baseChangeSection_comp_baseChangeMap f x₀ hx₀ d)
          (hJ.toRigidifiedPicardDegreeZero x₀ hx₀).degreeZeroPoincareLineBundle)) :=
  (hJ.toRigidifiedPicardDegreeZero x₀ hx₀).eq_iff_nonempty_rigidifiedIso_pullback
    (Functor.whiskerRight (rigidifiedPicardDegreeZeroFunctorι f x₀ hx₀) (forget CommGrpCat))
    (rigidifiedPicardDegreeZeroFunctorι_app_injective f x₀ hx₀ (op P))
    (hJ.toRigidifiedPicardDegreeZero x₀ hx₀).mk_pullback_degreeZeroPoincareLineBundle
    (mk_pullback_rigidifiedPicardZeroUniversalBundle_eq_mk_pullback_picardZeroPullbackMap
      hx₀ hP g hg hJ) d

end

end CategoryTheory.Functor.RepresentableBy
