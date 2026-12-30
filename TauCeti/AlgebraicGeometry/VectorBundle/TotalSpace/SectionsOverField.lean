/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-!
# Sections of a vector bundle on a proper scheme over a field

For a vector bundle on a proper scheme over a field, the total space of
its direct image represents the sections of the bundle after base change.
The representing map is evaluation. Flat base change applies to every
test scheme over the field.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite

universe u

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) [IsProper f] (E : FiniteLocallyFreeSheaf X)

local notation "S" => Spec (CommRingCat.of k)

/-- The direct image of a vector bundle along a proper morphism to a field,
as a finite locally free sheaf. -/
def pushforwardToField : FiniteLocallyFreeSheaf S :=
  letI : X.Over S := ⟨f⟩
  let : IsProper (X ↘ S) := ‹IsProper f›
  ⟨(pushforward f).obj E.obj,
    (isFiniteLocallyFree S).prop_of_iso (f.higherDirectImageZeroIso.app E.obj)
      (isFiniteLocallyFree_higherDirectImage_of_isProper_of_field E.obj 0)⟩

/-- The underlying module of the direct image is the ordinary pushforward. -/
lemma pushforwardToField_obj : (pushforwardToField f E).obj = (pushforward f).obj E.obj :=
  (rfl)

private def evaluation : (FiniteLocallyFreeSheaf.pullback f).obj (pushforwardToField f E) ⟶ E :=
  ObjectProperty.homMk
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f _) ≫
      eqToHom (congrArg (Scheme.Modules.pullback f).obj (pushforwardToField_obj f E)) ≫
      (pullbackPushforwardAdjunction f).counit.app E.obj)

/-- Projecting a pulled back point of a total space recovers the original point
precomposed with the projection to its test scheme. -/
private theorem totalSpacePullbackFst_map_point {Y B : Scheme.{u}} (g : Y ⟶ B)
    (F : FiniteLocallyFreeSheaf B) (T : Over B)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ B).obj ((totalSpaceScheme B).obj F)) :
    (Over.map g).map ((Over.pullback g).map t ≫
      (MorphismProperty.Over.forget _ _ Y).map ((totalSpaceSchemeBaseChangeIso g).inv.app F)) ≫
      totalSpacePullbackFst g F = Over.homMk (pullback.fst T.hom g) pullback.condition ≫ t := by
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, Over.map_map_left]
  have hi := totalSpaceSchemeBaseChangeIso_inv_app_left_totalSpacePullbackFst g F
  exact (Category.assoc _ _ _).trans
    ((congrArg (((Over.pullback g).map t).left ≫ ·) hi).trans (pullback.lift_fst _ _ _))

/-- The evaluation map from the base change of the space of global sections
to the total space of the original bundle. -/
def totalSpaceEvaluation :
    (Over.pullback f).obj ((MorphismProperty.Over.forget _ _ S).obj
      ((totalSpaceScheme S).obj (pushforwardToField f E))) ⟶
      (MorphismProperty.Over.forget _ _ X).obj ((totalSpaceScheme X).obj E) :=
  (MorphismProperty.Over.forget _ _ X).map ((totalSpaceSchemeBaseChangeIso f).inv.app _) ≫
    (MorphismProperty.Over.forget _ _ X).map ((totalSpaceScheme X).map (evaluation f E))

private theorem totalSpaceEvaluation_comp (T : Over S)
    (t : T ⟶ (MorphismProperty.Over.forget _ _ S).obj
      ((totalSpaceScheme S).obj (pushforwardToField f E))) :
    let Z := (Over.pullback f).obj T
    let p : Z.left ⟶ T.left := pullback.fst T.hom f
    let H : IsPullback Z.hom p f T.hom := (IsPullback.of_hasPullback T.hom f).flip
    totalSpaceHomEquiv E Z ((Over.pullback f).map t ≫ totalSpaceEvaluation f E) =
      (pullbackObjUnitIso p).inv ≫
        ((pullbackPushforwardAdjunction p).homEquiv _ _).symm
          (totalSpaceHomEquiv (pushforwardToField f E) T t ≫
            eqToHom (congrArg (Scheme.Modules.pullback T.hom).obj (pushforwardToField_obj f E)) ≫
            (pushforwardBaseChange H.toCommSq).app E.obj) := by
  dsimp only
  let F := pushforwardToField f E
  let Z := (Over.pullback f).obj T
  let p : Z.left ⟶ T.left := pullback.fst T.hom f
  let H : IsPullback Z.hom p f T.hom := (IsPullback.of_hasPullback T.hom f).flip
  let i := (MorphismProperty.Over.forget _ _ X).map ((totalSpaceSchemeBaseChangeIso f).inv.app F)
  let a := (Over.pullback f).map t ≫ i
  let π : (Over.map f).obj Z ⟶ T := Over.homMk p H.w.symm
  have ha : (Over.map f).map a ≫ totalSpacePullbackFst f F = π ≫ t :=
    totalSpacePullbackFst_map_point f F T t
  have hsec := totalSpaceHomEquiv_map_comp_totalSpacePullbackFst f F a
  rw [ha, totalSpaceHomEquiv_comp F π t] at hsec
  refine (congrArg (totalSpaceHomEquiv E Z) (Category.assoc _ _ _).symm).trans ?_
  refine (totalSpaceHomEquiv_comp_map (evaluation f E) Z a).trans ?_
  have hcomp := pullback_map_pushforwardBaseChange_app_comp_counit H.toCommSq E.obj
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [hcomp]
  -- Both paths pull the section of the direct image back to the same fibre product.
  have hc : eqToHom (congrArg (Scheme.Modules.pullback T.hom).obj
      (pushforwardToField_obj f E)) = 𝟙 ((Scheme.Modules.pullback T.hom).obj F.obj) := rfl
  have hd : eqToHom (congrArg (Scheme.Modules.pullback f).obj
      (pushforwardToField_obj f E)) = 𝟙 ((Scheme.Modules.pullback f).obj F.obj) := rfl
  simp only [evaluation, ObjectProperty.homMk_hom, Functor.map_comp, hc, hd,
    pullbackCompIsoOfCommSq_inv_app, eqToHom_map, Category.assoc]
  -- Use the same pullback comparison on both sides before cancelling its two components.
  let K := (pullbackComp Z.hom f).app F.obj
  let L := (pullbackComp p T.hom).app F.obj
  let M := (pullbackCongr H.w.symm).app F.obj
  let b := (pullbackObjUnitIso p).inv ≫
    (Scheme.Modules.pullback p).map (totalSpaceHomEquiv F T t)
  let s := totalSpaceHomEquiv ((FiniteLocallyFreeSheaf.pullback f).obj F) Z a
  let q := eqToHom (congrArg (Scheme.Modules.pullback Z.hom).obj
    (FiniteLocallyFreeSheaf.pullback_obj_obj f F))
  have hs : b ≫ L.hom ≫ M.hom = s ≫ q ≫ K.hom := (Category.assoc _ _ _).trans hsec
  have ht : s ≫ q = b ≫ L.hom ≫ M.hom ≫ K.inv := by
    rw [← cancel_mono K.hom]
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hs.symm
  -- The pullback maps here use the unbundled scheme module categories.
  have hmap := (Scheme.Modules.pullback p).map_id ((Scheme.Modules.pullback T.hom).obj F.obj)
  erw [Category.id_comp, hmap, Category.id_comp]
  let d : (Scheme.Modules.pullback Z.hom).obj ((Scheme.Modules.pullback f).obj F.obj) ⟶
      (Scheme.Modules.pullback Z.hom).obj E.obj :=
    (Scheme.Modules.pullback Z.hom).map ((pullbackPushforwardAdjunction f).counit.app E.obj)
  calc
    s ≫ q ≫ d = (s ≫ q) ≫ d := (Category.assoc _ _ _).symm
    _ = (b ≫ L.hom ≫ M.hom ≫ K.inv) ≫ d := congrArg (· ≫ d) ht
    _ = b ≫ L.hom ≫ M.hom ≫ K.inv ≫ d := by simp only [Category.assoc]

/-- After base change along any scheme over the field, sections of the vector bundle
correspond to points of the total space of its direct image. -/
theorem bijective_totalSpaceEvaluation (T : Over S) :
    Function.Bijective (fun t : T ⟶ ((MorphismProperty.Over.forget _ _ S).obj
      ((totalSpaceScheme S).obj (pushforwardToField f E))) ↦
      (Over.pullback f).map t ≫ totalSpaceEvaluation f E) := by
  let Z := (Over.pullback f).obj T
  let p : Z.left ⟶ T.left := pullback.fst T.hom f
  let H : IsPullback Z.hom p f T.hom := (IsPullback.of_hasPullback T.hom f).flip
  have := isIso_pushforwardBaseChange_app H E.obj
  let c := eqToIso (congrArg (Scheme.Modules.pullback T.hom).obj (pushforwardToField_obj f E))
    ≪≫ asIso ((pushforwardBaseChange H.toCommSq).app E.obj)
  let e := (totalSpaceHomEquiv (pushforwardToField f E) T).trans
    (((Iso.refl _).homCongr c).trans
      (((pullbackPushforwardAdjunction p).homEquiv _ _).symm.trans
        (((pullbackObjUnitIso p).homCongr (Iso.refl _)).trans
          (totalSpaceHomEquiv E Z).symm)))
  convert e.bijective using 1
  funext t
  exact (totalSpaceHomEquiv E Z).injective (by
    simp only [e, c, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Iso.refl_hom,
      Iso.trans_hom, eqToIso.hom, asIso_hom, Category.id_comp, Category.comp_id,
      Equiv.apply_symm_apply]
    exact totalSpaceEvaluation_comp f E T t)

end TauCeti.AlgebraicGeometry
