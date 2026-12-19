/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.PicZero.Fppf.Pullback
import TauCeti.AlgebraicGeometry.PicardFunctor.BaseChange.Composition
import TauCeti.CategoryTheory.Sites.EpiMono

/-!
# Successive base changes of the degree-zero Picard sheaf

The canonical comparison for a composite base change of a smooth proper curve agrees with the
successive comparisons on degree-zero Picard classes.
-/

public section

open CategoryTheory Limits Opposite

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {X S S' S'' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (h : S'' ⟶ S')
  [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

private theorem degreeZeroBaseChange_app_ι (T : Over S')
    (c : (relativePicardDegreeZeroFppfSheaf (pullback.fst g f)).obj.obj (op T)) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app (op ((Over.map g).obj T))
        ((relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app (op T) c) =
      (relativePicardFppfSheafBaseChangeIso f g).hom.hom.app (op T)
        ((relativePicardDegreeZeroFppfSheafι (pullback.fst g f)).hom.app (op T) c) := by
  let : IsProper (Over.mk f).hom := inferInstanceAs (IsProper f)
  let : SmoothOfRelativeDimension 1 (Over.mk f).hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 f)
  let : GeometricallyConnected (Over.mk f).hom := inferInstanceAs (GeometricallyConnected f)
  have he := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg (fun α ↦ α.hom)
      (relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_comp_ι (X := Over.mk f) g)) (op T)) c
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    Functor.sheafPushforwardContinuous_map_hom_app, Over.mk_hom] at he
  exact he

/-- On degree-zero classes over each test scheme, direct and iterated base change agree after
identifying the two pulled back curves and the two test schemes over the original base. -/
theorem relativePicardDegreeZeroFppfSheafBaseChangeIso_hom_app_comp (T : Over S'')
    (c : (relativePicardDegreeZeroFppfSheaf (pullback.fst h (pullback.fst g f))).obj.obj (op T)) :
    (relativePicardDegreeZeroFppfSheaf f).obj.map (((Over.mapComp h g).inv.app T).op)
        ((relativePicardDegreeZeroFppfSheafBaseChangeIso f (h ≫ g)).hom.hom.app (op T)
          ((relativePicardDegreeZeroFppfSheafPullback
            (Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp) :
              Over.mk (pullback.fst (h ≫ g) f) ⟶
                Over.mk (pullback.fst h (pullback.fst g f)))).hom.app (op T) c)) =
      (relativePicardDegreeZeroFppfSheafBaseChangeIso f g).hom.hom.app (op ((Over.map h).obj T))
        ((relativePicardDegreeZeroFppfSheafBaseChangeIso (pullback.fst g f) h).hom.hom.app
          (op T) c) := by
  apply Sheaf.injective_app_of_mono (relativePicardDegreeZeroFppfSheafι f) _
  let φ : Over.mk (pullback.fst (h ≫ g) f) ⟶ Over.mk (pullback.fst h (pullback.fst g f)) :=
    Over.homMk (pullbackRightPullbackFstIso g f h).inv (by simp)
  have hp := relativePicardDegreeZeroFppfSheafι_hom_app_relativePicardDegreeZeroFppfSheafPullback
    φ (op T) c
  simp only [Over.mk_hom] at hp
  erw [NatTrans.naturality_apply, degreeZeroBaseChange_app_ι, degreeZeroBaseChange_app_ι, hp,
    degreeZeroBaseChange_app_ι (pullback.fst g f) h T c]
  exact relativePicardFppfSheafBaseChangeIso_hom_app_comp f g h T _

end TauCeti.AlgebraicGeometry
