/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.BaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.BaseChange
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Base change of the degree-zero Picard component

`TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.BaseChange` constructs
`picardComponentBaseChangeIso` for arbitrary represented degrees. Here we study its
degree-zero specialization.

## Main results

* `relativePicardDegreeZeroFppfSheafIso_hom_app_baseChange`: the comparison for the degree-zero
  Picard fppf sheaf agrees with the comparison for the degree-zero subfunctor.
* `picardComponentZeroRepresentableBy_homEquiv_baseChange`: on points the degree-zero scheme
  comparison induces `relativePicardDegreeZeroFppfSheafBaseChangeIso` on the represented classes.
* `picardComponentZeroBaseChangeCommGrpIso`: the degree-zero comparison is an isomorphism of
  commutative group schemes, whose underlying isomorphism is `picardComponentBaseChangeIso` at zero.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Exercises 4.4 and 6.21.
-/

public section

open CategoryTheory Limits Opposite CartesianMonoidalCategory
open scoped MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S S' X : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

/-- Identifying sections of the degree-zero Picard sheaf with the degree-zero subfunctor
commutes with the two base-change comparisons. -/
theorem relativePicardDegreeZeroFppfSheafIso_hom_app_baseChange {T : (Over S')ᵒᵖ}
    (a : (relativePicardDegreeZeroFppfSheaf (pullback.fst g f)).obj.obj T) :
    (relativePicardDegreeZeroFppfSheafIso f).hom.app ((Over.map g).op.obj T)
        ((relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app T a) =
      (relativePicardDegreeFppfSubfunctorBaseChangeIso f g 0).hom.app T
        ((relativePicardDegreeZeroFppfSheafIso (pullback.fst g f)).hom.app T a) := by
  apply Subtype.ext
  let b : (relativePicardDegreeZeroFppfSheaf f).obj.obj ((Over.map g).op.obj T) :=
    (relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app T a
  -- The inclusion square is stated for an object of `Over S`. For `Over.mk f` its
  -- structure map is definitionally `f`, so it carries the same curve hypotheses.
  have : IsProper (Over.mk f).hom := ‹IsProper f›
  have : SmoothOfRelativeDimension 1 (Over.mk f).hom := ‹SmoothOfRelativeDimension 1 f›
  have : GeometricallyConnected (Over.mk f).hom := ‹GeometricallyConnected f›
  have h := congrArg (fun k ↦ k.hom)
    (relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_comp_ι (X := Over.mk f) g)
  refine (relativePicardDegreeZeroFppfSheafIso_hom_app_val f b).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app h T) a).trans ?_)
  rw [relativePicardDegreeFppfSubfunctorBaseChangeIso_hom_app_val,
    relativePicardDegreeZeroFppfSheafIso_hom_app_val]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  -- The two component maps now differ only by `(Over.mk f).hom` versus `f`.
  rfl

variable [HasPicardComponent f 0]

/-- Under the scheme comparison, a point of the base-changed degree-zero component represents
the base change of its class in the degree-zero Picard sheaf. -/
theorem picardComponentZeroRepresentableBy_homEquiv_baseChange {T : Over S'}
    (φ : T ⟶ picardComponent (pullback.fst g f) 0) :
    (picardComponentZeroRepresentableBy f).homEquiv
        (((Over.mapPullbackAdj g).homEquiv T (picardComponent f 0)).symm
          (φ ≫ (picardComponentBaseChangeIso f g 0).hom)) =
      (relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app (op T)
        ((picardComponentZeroRepresentableBy (pullback.fst g f)).homEquiv φ) := by
  rw [picardComponentZeroRepresentableBy_homEquiv,
    picardComponentRepresentableBy_homEquiv_baseChange,
    picardComponentZeroRepresentableBy_homEquiv]
  let e := relativePicardDegreeZeroFppfSheafIso f
  let e' := relativePicardDegreeZeroFppfSheafIso (pullback.fst g f)
  let b := (picardComponentRepresentableBy (pullback.fst g f) 0).homEquiv φ
  apply (e.app (op ((Over.map g).obj T))).toEquiv.injective
  rw [Iso.toEquiv_fun, Iso.app_hom, Iso.inv_hom_id_app_apply]
  symm
  exact (relativePicardDegreeZeroFppfSheafIso_hom_app_baseChange f g
    (e'.inv.app (op T) b)).trans
    (congrArg ((relativePicardDegreeFppfSubfunctorBaseChangeIso f g 0).hom.app (op T))
      (Iso.inv_hom_id_app_apply e' (op T) b))

private theorem isMonHom_picardComponentBaseChangeIso_zero :
    IsMonHom (picardComponentBaseChangeIso f g 0).hom := by
  apply (isMonHom_iff_mul_hom _).2
  rw [← lift_fst_comp_snd_comp, ← Hom.mul_def]
  let P := picardComponent (pullback.fst g f) 0
  let T := P ⊗ P
  apply ((Over.mapPullbackAdj g).homEquiv T (picardComponent f 0)).symm.injective
  rw [Over.mapPullbackAdj_homEquiv_symm_mul]
  have h := picardComponentBaseChangeIso_add f g 0 0 0 (zero_add 0) (fst P P) (snd P P)
  rw [← Category.assoc, lift_fst_snd, Category.id_comp] at h
  simpa only [Hom.mul_def, ← picardComponentSMul_zero, picardComponentSMul_eq_add] using h

/-- The base-change isomorphism of degree-zero Picard components is an isomorphism of
commutative group schemes. -/
def picardComponentZeroBaseChangeCommGrpIso :
    CommGrp.mk (picardComponent (pullback.fst g f) 0) ≅
      (Over.pullback g).mapCommGrp.obj (CommGrp.mk (picardComponent f 0)) :=
  letI := isMonHom_picardComponentBaseChangeIso_zero f g
  CommGrp.mkIso' (picardComponentBaseChangeIso f g 0)

/-- The forward group isomorphism has the underlying morphism of the representation comparison. -/
@[simp]
theorem picardComponentZeroBaseChangeCommGrpIso_hom_hom_hom_hom :
    (picardComponentZeroBaseChangeCommGrpIso f g).hom.hom.hom.hom =
      (picardComponentBaseChangeIso f g 0).hom := (rfl)

/-- The inverse group isomorphism has the underlying inverse of the representation comparison. -/
@[simp]
theorem picardComponentZeroBaseChangeCommGrpIso_inv_hom_hom_hom :
    (picardComponentZeroBaseChangeCommGrpIso f g).inv.hom.hom.hom =
      (picardComponentBaseChangeIso f g 0).inv := (rfl)

/-- The underlying scheme isomorphism is the one induced by the two representations. -/
theorem picardComponentZeroBaseChangeCommGrpIso_forget :
    (CommGrp.forget _).mapIso (picardComponentZeroBaseChangeCommGrpIso f g) =
      picardComponentBaseChangeIso f g 0 :=
  Iso.ext (picardComponentZeroBaseChangeCommGrpIso_hom_hom_hom_hom f g)

end

end TauCeti.AlgebraicGeometry
