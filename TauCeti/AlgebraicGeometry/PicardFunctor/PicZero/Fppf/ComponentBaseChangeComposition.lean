/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.ComponentBaseChange
public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Pullback
import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.BaseChangeComposition
import TauCeti.CategoryTheory.Sites.EpiMono

/-!
# Successive base changes of the degree-zero Picard component

The direct and iterated base-change isomorphisms of the degree-zero Picard component agree
after identifying the corresponding curve families and the pullbacks of the original component.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {X S S' S'' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (h : S'' ⟶ S')
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
  [HasPicardComponent f 0]

private theorem baseChangeIso_inv_homEquiv {T : Over S'}
    (ψ : T ⟶ (Over.pullback g).obj (picardComponent f 0)) :
    (relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app (op T)
      ((picardComponentZeroRepresentableBy (pullback.fst g f)).homEquiv
        (ψ ≫ (picardComponentZeroBaseChangeIso f g).inv)) =
      (picardComponentZeroRepresentableBy f).homEquiv
        (((Over.mapPullbackAdj g).homEquiv T (picardComponent f 0)).symm ψ) := by
  rw [← picardComponentZeroRepresentableBy_homEquiv_baseChange f g]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

omit [HasPicardComponent f 0] in
private theorem homEquiv_pullbackComp_inv_app {P : Over S}
    (e : ((relativePicardDegreeZeroFppfSheaf f).obj ⋙
      forget AddCommGrpCat).RepresentableBy P) {T : Over S''}
    (ψ : T ⟶ (Over.pullback h).obj ((Over.pullback g).obj P)) :
    (relativePicardDegreeZeroFppfSheaf f).obj.map (((Over.mapComp h g).inv.app T).op)
      (e.homEquiv (((Over.mapPullbackAdj (h ≫ g)).homEquiv T P).symm
        (ψ ≫ (Over.pullbackComp h g).inv.app P))) =
      e.homEquiv (((Over.mapPullbackAdj g).homEquiv ((Over.map h).obj T) P).symm
        (((Over.mapPullbackAdj h).homEquiv T ((Over.pullback g).obj P)).symm ψ)) := by
  rw [Over.pullbackComp_homEquiv_symm, Functor.RepresentableBy.homEquiv_comp, Functor.comp_map,
    ConcreteCategory.forget_map_eq_ofHom, TypeCat.ofHom_apply]
  let e' := (relativePicardDegreeZeroFppfSheaf f).obj.mapIso ((Over.mapComp h g).app T).op
  exact e'.inv_hom_id_apply _

private theorem baseChangeIso_inv_homEquiv_iterated {T : Over S''}
    (ψ : T ⟶ (Over.pullback h).obj ((Over.pullback g).obj (picardComponent f 0))) :
    (relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app (op ((Over.map h).obj T))
      ((relativePicardDegreeZeroFppfSheafBaseChangeIso (pullback.fst g f) h).hom.hom.app
        (op T) ((picardComponentZeroRepresentableBy (pullback.fst h (pullback.fst g f))).homEquiv
          (ψ ≫ (Over.pullback h).map (picardComponentZeroBaseChangeIso f g).inv ≫
            (picardComponentZeroBaseChangeIso (pullback.fst g f) h).inv))) =
      (picardComponentZeroRepresentableBy f).homEquiv
        (((Over.mapPullbackAdj g).homEquiv ((Over.map h).obj T) (picardComponent f 0)).symm
          (((Over.mapPullbackAdj h).homEquiv T _).symm ψ)) := by
  rw [← Category.assoc ψ]
  erw [baseChangeIso_inv_homEquiv (pullback.fst g f) h,
    (Over.mapPullbackAdj h).homEquiv_naturality_right_symm, baseChangeIso_inv_homEquiv f g]

/-- The direct and successive comparisons of degree-zero Picard components commute with
the canonical isomorphism of the base-changed curves. -/
theorem picardComponentZeroBaseChangeIso_inv_comp :
    (Over.pullback h).map (picardComponentZeroBaseChangeIso f g).inv ≫
        (picardComponentZeroBaseChangeIso (pullback.fst g f) h).inv ≫
        relativePicardDegreeZeroRepresentedPullback
          (Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp) :
            Over.mk (pullback.fst (h ≫ g) f) ⟶
              Over.mk (pullback.fst h (pullback.fst g f)))
          (picardComponentZeroRepresentableBy (pullback.fst (h ≫ g) f))
          (picardComponentZeroRepresentableBy (pullback.fst h (pullback.fst g f))) =
      (Over.pullbackComp h g).inv.app (picardComponent f 0) ≫
        (picardComponentZeroBaseChangeIso f (h ≫ g)).inv := by
  let T := (Over.pullback h).obj ((Over.pullback g).obj (picardComponent f 0))
  apply (picardComponentZeroRepresentableBy (pullback.fst (h ≫ g) f)).homEquiv.injective
  apply Sheaf.injective_app_of_mono (relativePicardDegreeZeroFppfSheafBaseChangeIso f (h ≫ g)).hom
    (op T)
  apply (ConcreteCategory.bijective_of_isIso
    ((relativePicardDegreeZeroFppfSheaf f).obj.map (((Over.mapComp h g).inv.app T).op))).injective
  -- Apply the class comparison at the universal point of the twice pulled back component.
  let φ : Over.mk (pullback.fst (h ≫ g) f) ⟶ Over.mk (pullback.fst h (pullback.fst g f)) :=
    Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp)
  have hp := homEquiv_comp_relativePicardDegreeZeroRepresentedPullback φ
    (picardComponentZeroRepresentableBy (pullback.fst (h ≫ g) f))
    (picardComponentZeroRepresentableBy (pullback.fst h (pullback.fst g f)))
    ((Over.pullback h).map (picardComponentZeroBaseChangeIso f g).inv ≫
      (picardComponentZeroBaseChangeIso (pullback.fst g f) h).inv)
  erw [← Category.assoc (f := (Over.pullback h).map (picardComponentZeroBaseChangeIso f g).inv), hp,
    relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_comp]
  let ψ : T ⟶ T := 𝟙 T
  have hi := baseChangeIso_inv_homEquiv_iterated f g h ψ
  simp only [ψ, Category.id_comp] at hi
  have he := homEquiv_pullbackComp_inv_app f g h (picardComponentZeroRepresentableBy f) ψ
  simp only [ψ, Category.id_comp] at he
  erw [hi, baseChangeIso_inv_homEquiv f (h ≫ g)]
  exact he.symm

end TauCeti.AlgebraicGeometry
