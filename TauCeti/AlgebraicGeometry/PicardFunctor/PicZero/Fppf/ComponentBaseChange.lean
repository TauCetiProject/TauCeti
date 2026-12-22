/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.CategoryTheory.Yoneda

/-!
# Base change of the degree-zero Picard component

The pullback of a representing degree-zero Picard component represents the degree-zero Picard
fppf sheaf of the pulled-back curve. The representing isomorphism preserves the group law
given by tensor product of line-bundle classes.

## References

* S. Kleiman, *The Picard scheme*, in *Fundamental Algebraic Geometry: Grothendieck's FGA
  Explained*, Exercises 4.4 and 6.21.
-/

public section

open CategoryTheory Limits Opposite
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {S S' X : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [HasPicardComponent f 0]

/-- Existence of the degree-zero Picard component is preserved by arbitrary base change. -/
instance instHasPicardComponentZeroFstPullback : HasPicardComponent (pullback.fst g f) 0 :=
  ((relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy f g
    (picardComponentZeroRepresentableBy f)).ofIso
      (relativePicardDegreeZeroFppfSheafIso (pullback.fst g f))).isRepresentable

/-- The degree-zero Picard component of the pulled-back curve is the pullback of the
degree-zero Picard component. -/
def picardComponentZeroBaseChangeIso :
    picardComponent (pullback.fst g f) 0 ≅ (Over.pullback g).obj (picardComponent f 0) :=
  (picardComponentZeroRepresentableBy (pullback.fst g f)).uniqueUpToIso
    (relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy f g
      (picardComponentZeroRepresentableBy f))

/-- A degree-zero Picard component locally of finite type stays locally of finite type after
base change, since it is the pullback of the original one. -/
instance locallyOfFiniteType_picardComponent_zero_fst_pullback
    [LocallyOfFiniteType (picardComponent f 0).hom] :
    LocallyOfFiniteType (picardComponent (pullback.fst g f) 0).hom := by
  rw [← Over.w (picardComponentZeroBaseChangeIso f g).hom]
  simp only [Over.pullback_obj_hom]
  infer_instance

/-- The base-change isomorphism on `T`-points sends a Picard class to the class on
`T` viewed over the original base. -/
theorem picardComponentZeroRepresentableBy_homEquiv_baseChange {T : Over S'}
    (φ : T ⟶ picardComponent (pullback.fst g f) 0) :
    (picardComponentZeroRepresentableBy f).homEquiv
        (((Over.mapPullbackAdj g).homEquiv T (picardComponent f 0)).symm
          (φ ≫ (picardComponentZeroBaseChangeIso f g).hom)) =
      (relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app (op T)
        ((picardComponentZeroRepresentableBy (pullback.fst g f)).homEquiv φ) := by
  rw [← relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy_homEquiv]
  congr 1
  let e := picardComponentZeroRepresentableBy (pullback.fst g f)
  let e' := relativePicardDegreeZeroFppfSheafBaseChangeRepresentableBy f g
    (picardComponentZeroRepresentableBy f)
  -- Expose the comparison as the unique isomorphism of the two representations.
  change e'.homEquiv (φ ≫ (e.uniqueUpToIso e').hom) = e.homEquiv φ
  rw [e'.homEquiv_comp, e.homEquiv_uniqueUpToIso_hom e', ← e.homEquiv_comp, Category.comp_id]

private theorem isMonHom_picardComponentZeroBaseChangeIso :
    IsMonHom (picardComponentZeroBaseChangeIso f g).hom := by
  rw [isMonHom_iff_forall_one_comp_mul_comp]
  let f' := pullback.fst g f
  let e (T : Over S') : (T ⟶ (Over.pullback g).obj (picardComponent f 0)) ≃* _ :=
    (GroupScheme.baseChangePointMulEquiv g (Grp.mk (picardComponent f 0)) T).trans
      (picardComponentZeroHomMulEquiv f ((Over.map g).obj T))
  have he (T : Over S') (p : T ⟶ (Over.pullback g).obj (picardComponent f 0)) :
      e T p = picardComponentZeroHomMulEquiv f ((Over.map g).obj T)
        (((Over.mapPullbackAdj g).homEquiv T (picardComponent f 0)).symm p) :=
    congrArg (picardComponentZeroHomMulEquiv f ((Over.map g).obj T))
      (GroupScheme.baseChangePointMulEquiv_apply g (Grp.mk (picardComponent f 0)) T p)
  have h (T : Over S') (φ : T ⟶ picardComponent f' 0) :
      e T (φ ≫ (picardComponentZeroBaseChangeIso f g).hom) =
        Multiplicative.ofAdd
          ((relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app (op T)
            (picardComponentZeroHomMulEquiv f' T φ).toAdd) := by
    apply Multiplicative.toAdd.injective
    rw [he, picardComponentZeroHomMulEquiv_toAdd, picardComponentZeroHomMulEquiv_toAdd]
    exact picardComponentZeroRepresentableBy_homEquiv_baseChange f g φ
  intro T
  constructor
  · apply (e T).injective
    rw [h, map_one, map_one]
    exact congrArg Multiplicative.ofAdd (map_zero _)
  · intro φ ψ
    apply (e T).injective
    rw [h, map_mul (e T), h, h, map_mul]
    exact congrArg Multiplicative.ofAdd (map_add _ _ _)

/-- The base-change isomorphism of degree-zero Picard components is an isomorphism of
commutative group schemes. -/
def picardComponentZeroBaseChangeCommGrpIso :
    CommGrp.mk (picardComponent (pullback.fst g f) 0) ≅
      (Over.pullback g).mapCommGrp.obj (CommGrp.mk (picardComponent f 0)) :=
  letI := isMonHom_picardComponentZeroBaseChangeIso f g
  CommGrp.mkIso' (picardComponentZeroBaseChangeIso f g)

/-- The forward group isomorphism has the underlying morphism of the representation comparison. -/
@[simp]
theorem picardComponentZeroBaseChangeCommGrpIso_hom_hom_hom_hom :
    (picardComponentZeroBaseChangeCommGrpIso f g).hom.hom.hom.hom =
      (picardComponentZeroBaseChangeIso f g).hom := (rfl)

/-- The inverse group isomorphism has the underlying inverse of the representation comparison. -/
@[simp]
theorem picardComponentZeroBaseChangeCommGrpIso_inv_hom_hom_hom :
    (picardComponentZeroBaseChangeCommGrpIso f g).inv.hom.hom.hom =
      (picardComponentZeroBaseChangeIso f g).inv := (rfl)

/-- The underlying scheme isomorphism is the one induced by the two representations. -/
theorem picardComponentZeroBaseChangeCommGrpIso_forget :
    (CommGrp.forget _).mapIso (picardComponentZeroBaseChangeCommGrpIso f g) =
      picardComponentZeroBaseChangeIso f g :=
  Iso.ext (picardComponentZeroBaseChangeCommGrpIso_hom_hom_hom_hom f g)

end

end TauCeti.AlgebraicGeometry
