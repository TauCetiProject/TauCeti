/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Base change of represented Picard degree components

## Main results

* `relativePicardDegreeFppfSubfunctorBaseChangeRepresentableBy`: the pullback of any representing
  scheme for a degree component represents the same degree for the pulled-back family.
* `instHasPicardComponentFstPullback` and `picardComponentBaseChangeIso`: representability is
  preserved by base change and the chosen representative is isomorphic to the pullback.
* `locallyOfFiniteType_picardComponent_pullback_fst`: a represented component locally of finite
  type stays locally of finite type after arbitrary base change.
* `picardComponentBaseChangeIso_hom_comp_map_ι`, `picardComponentBaseChangeIso_add`, and
  `picardComponentBaseChangeIso_smul`: the comparison respects inclusion into the ambient Picard
  scheme, tensor-product addition, and the degree-zero action.

The agreement with the degree-zero Picard fppf sheaf comparison and the commutative group scheme
isomorphism are in `TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.ComponentBaseChange`.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Exercise 4.4 (base change) and Sections 9.2 and 9.4 (degree components and
  tensor action).
-/

public noncomputable section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

section BaseChange

variable {S S' X : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (d : ℤ)

/-- The pullback of a representing component represents degree `d` for the pulled-back family. -/
def relativePicardDegreeFppfSubfunctorBaseChangeRepresentableBy {P : Over S}
    (e : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P) :
    (relativePicardDegreeFppfSubfunctor (pullback.fst g f) d).toFunctor.RepresentableBy
      ((Over.pullback g).obj P) :=
  ((Over.mapPullbackAdj g).representableByComp e).ofIso
    (relativePicardDegreeFppfSubfunctorBaseChangeIso f g d).symm

/-- A point in the pulled-back representative is classified by its adjoint point over `S`. -/
@[simp↓]
theorem relativePicardDegreeFppfSubfunctorBaseChangeRepresentableBy_homEquiv {P : Over S}
    (e : (relativePicardDegreeFppfSubfunctor f d).toFunctor.RepresentableBy P)
    {T : Over S'} (φ : T ⟶ (Over.pullback g).obj P) :
    (relativePicardDegreeFppfSubfunctorBaseChangeRepresentableBy f g d e).homEquiv φ =
      (relativePicardDegreeFppfSubfunctorBaseChangeIso f g d).inv.app (op T)
        (e.homEquiv (((Over.mapPullbackAdj g).homEquiv T P).symm φ)) := by
  rw [relativePicardDegreeFppfSubfunctorBaseChangeRepresentableBy,
    Functor.RepresentableBy.ofIso_homEquiv_apply, Adjunction.representableByComp_homEquiv_apply,
    Iso.symm_hom]

/-- Representability of the component is preserved by arbitrary base change. -/
instance instHasPicardComponentFstPullback [HasPicardComponent f d] :
    HasPicardComponent (pullback.fst g f) d :=
  (relativePicardDegreeFppfSubfunctorBaseChangeRepresentableBy f g d
    (picardComponentRepresentableBy f d)).isRepresentable

variable [HasPicardComponent f d]

/-- The represented component after base change is the pullback of the original component. -/
def picardComponentBaseChangeIso :
    picardComponent (pullback.fst g f) d ≅ (Over.pullback g).obj (picardComponent f d) :=
  ((relativePicardDegreeFppfSubfunctorBaseChangeRepresentableBy f g d
    (picardComponentRepresentableBy f d)).uniqueUpToIso
      (picardComponentRepresentableBy (pullback.fst g f) d)).symm

/-- A represented Picard component locally of finite type stays locally of finite type after
base change, since it is the pullback of the original one. -/
instance locallyOfFiniteType_picardComponent_pullback_fst
    [LocallyOfFiniteType (picardComponent f d).hom] :
    LocallyOfFiniteType (picardComponent (pullback.fst g f) d).hom := by
  rw [← Over.w (picardComponentBaseChangeIso f g d).hom]
  simp only [Over.pullback_obj_hom]
  infer_instance

/-- The represented base change comparison sends a point to the same class viewed over `S`. -/
theorem picardComponentRepresentableBy_homEquiv_baseChange
    {T : Over S'} (φ : T ⟶ picardComponent (pullback.fst g f) d) :
      (picardComponentRepresentableBy f d).homEquiv
          (((Over.mapPullbackAdj g).homEquiv T (picardComponent f d)).symm
            (φ ≫ (picardComponentBaseChangeIso f g d).hom)) =
        (relativePicardDegreeFppfSubfunctorBaseChangeIso f g d).hom.app (op T)
          ((picardComponentRepresentableBy (pullback.fst g f) d).homEquiv φ) := by
  have h : (relativePicardDegreeFppfSubfunctorBaseChangeRepresentableBy f g d
      (picardComponentRepresentableBy f d)).homEquiv
      (φ ≫ (picardComponentBaseChangeIso f g d).hom) =
        (picardComponentRepresentableBy (pullback.fst g f) d).homEquiv φ := by
    rw [picardComponentBaseChangeIso, Iso.symm_hom,
      Functor.RepresentableBy.homEquiv_comp_uniqueUpToIso_inv]
  rw [relativePicardDegreeFppfSubfunctorBaseChangeRepresentableBy_homEquiv] at h
  rw [← h, Iso.inv_hom_id_app_apply]

/-- Base changing the inclusion of the degree component gives the inclusion of the
degree component of the pulled-back family. -/
@[reassoc]
theorem picardComponentBaseChangeIso_hom_comp_map_ι [HasPicardScheme f] :
    (picardComponentBaseChangeIso f g d).hom ≫ (Over.pullback g).map (picardComponentι f d) =
      picardComponentι (pullback.fst g f) d ≫ (picardSchemeBaseChangeIso f g).hom := by
  apply ((Over.mapPullbackAdj g).homEquiv _ (picardScheme f)).symm.injective
  apply (picardSchemeRepresentableBy f).homEquiv.injective
  rw [Adjunction.homEquiv_naturality_right_symm,
    picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]
  have h := picardComponentRepresentableBy_homEquiv_baseChange f g d (𝟙 _)
  rw [Category.id_comp] at h
  rw [h, relativePicardDegreeFppfSubfunctorBaseChangeIso_hom_app_val]
  symm
  rw [← relativePicardFppfSheafBaseChangeIso_hom_app_homEquiv_comp_baseChangeIso_inv]
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← Category.id_comp (picardComponentι (pullback.fst g f) d),
    picardSchemeRepresentableBy_homEquiv_comp_picardComponentι]

end BaseChange

open scoped CategoryTheory.Obj

variable {S S' X : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (d : ℤ)
  [HasPicardComponent f d]
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  (e d' : ℤ) (h : d + e = d') [HasPicardComponent f e] [HasPicardComponent f d']

/-- The adjoint point of a sum of points in base-changed components is the sum of their adjoint
points, where addition corresponds to tensor product of line bundle classes. -/
theorem picardComponentBaseChangeIso_add {T : Over S'}
    (x : T ⟶ picardComponent (pullback.fst g f) d)
    (y : T ⟶ picardComponent (pullback.fst g f) e) :
    ((Over.mapPullbackAdj g).homEquiv T (picardComponent f d')).symm
      (CartesianMonoidalCategory.lift x y ≫ picardComponentAdd (pullback.fst g f) d e d' h ≫
        (picardComponentBaseChangeIso f g d').hom) =
      CartesianMonoidalCategory.lift
        (((Over.mapPullbackAdj g).homEquiv T (picardComponent f d)).symm
          (x ≫ (picardComponentBaseChangeIso f g d).hom))
        (((Over.mapPullbackAdj g).homEquiv T (picardComponent f e)).symm
          (y ≫ (picardComponentBaseChangeIso f g e).hom)) ≫ picardComponentAdd f d e d' h := by
  apply (picardComponentRepresentableBy f d').homEquiv.injective
  apply Subtype.ext
  rw [← Category.assoc, picardComponentRepresentableBy_homEquiv_baseChange,
    relativePicardDegreeFppfSubfunctorBaseChangeIso_hom_app_val,
    picardComponentRepresentableBy_homEquiv_add_val,
    picardComponentRepresentableBy_homEquiv_add_val,
    picardComponentRepresentableBy_homEquiv_baseChange,
    picardComponentRepresentableBy_homEquiv_baseChange,
    relativePicardDegreeFppfSubfunctorBaseChangeIso_hom_app_val,
    relativePicardDegreeFppfSubfunctorBaseChangeIso_hom_app_val]
  exact ((relativePicardFppfSheafBaseChangeIso f g).hom.hom.app (op T)).hom.map_add _ _

/-- The degree-zero action on points commutes with base change under the pullback adjunction. -/
theorem picardComponentBaseChangeIso_smul [HasPicardComponent f 0] {T : Over S'}
    (m : T ⟶ picardComponent (pullback.fst g f) 0)
    (x : T ⟶ picardComponent (pullback.fst g f) d) :
    ((Over.mapPullbackAdj g).homEquiv T (picardComponent f d)).symm
      ((m • x) ≫ (picardComponentBaseChangeIso f g d).hom) =
      ((Over.mapPullbackAdj g).homEquiv T (picardComponent f 0)).symm
        (m ≫ (picardComponentBaseChangeIso f g 0).hom) •
      ((Over.mapPullbackAdj g).homEquiv T (picardComponent f d)).symm
        (x ≫ (picardComponentBaseChangeIso f g d).hom) := by
  simpa only [picardComponent_smul_def, picardComponentSMul_eq_add, Category.assoc] using
    picardComponentBaseChangeIso_add f g 0 d d (zero_add d) m x

end TauCeti.AlgebraicGeometry
