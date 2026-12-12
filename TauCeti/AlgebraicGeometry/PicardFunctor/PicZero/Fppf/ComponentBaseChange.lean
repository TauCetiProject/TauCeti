/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.ComponentTorsor
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.BaseChange
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# Base change of the degree-zero Picard component

The pullback of a representing degree-zero Picard component represents the degree-zero Picard
fppf sheaf of the pulled-back curve. The representing isomorphism preserves the group law
given by tensor product of line-bundle classes.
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
  -- Expand the uniqueness isomorphism as the point representing the universal class.
  change e'.homEquiv (φ ≫ e'.homEquiv.symm (e.homEquiv (𝟙 _))) = e.homEquiv φ
  rw [e'.comp_homEquiv_symm, Equiv.apply_symm_apply, ← e.homEquiv_comp, Category.comp_id]

/-- The pullback adjunction preserves the product of points of a monoid object. -/
private def pullbackHomMulEquiv {P : Over S} [MonObj P] (T : Over S') :
    ((Over.map g).obj T ⟶ P) ≃* (T ⟶ (Over.pullback g).obj P) where
  toEquiv := (Over.mapPullbackAdj g).homEquiv T _
  map_mul' φ ψ := by
    -- Use the adjunction equivalence explicitly so the unit formula matches the goal.
    change (Over.mapPullbackAdj g).homEquiv T P (φ * ψ) =
      (Over.mapPullbackAdj g).homEquiv T P φ * (Over.mapPullbackAdj g).homEquiv T P ψ
    simp only [Adjunction.homEquiv_unit, Functor.map_mul, MonObj.comp_mul]

private theorem isMonHom_picardComponentZeroBaseChangeIso :
    IsMonHom (picardComponentZeroBaseChangeIso f g).hom := by
  rw [isMonHom_iff_forall_one_comp_mul_comp]
  let f' := pullback.fst g f
  let e (T : Over S') := (pullbackHomMulEquiv g T).symm.trans
    (picardComponentZeroHomMulEquiv f ((Over.map g).obj T))
  have h (T : Over S') (φ : T ⟶ picardComponent f' 0) :
      e T (φ ≫ (picardComponentZeroBaseChangeIso f g).hom) =
        Multiplicative.ofAdd
          ((relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app (op T)
            (picardComponentZeroHomMulEquiv f' T φ).toAdd) := by
    apply Multiplicative.toAdd.injective
    simp only [e, MulEquiv.trans_apply, picardComponentZeroHomMulEquiv_toAdd]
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

/-- The underlying scheme isomorphism is the one induced by the two representations. -/
theorem picardComponentZeroBaseChangeCommGrpIso_forget :
    (CommGrp.forget _).mapIso (picardComponentZeroBaseChangeCommGrpIso f g) =
      picardComponentZeroBaseChangeIso f g := Iso.ext rfl

end

end TauCeti.AlgebraicGeometry
