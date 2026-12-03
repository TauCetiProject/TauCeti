/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.Strict.Pseudofunctor
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.CategoryTheory.Limits.Cones

/-!
# Stage functors of a pseudofunctor

A diagram `D : I ⥤ B` and a category-valued pseudofunctor on `LocallyDiscrete B` give a
category at each stage `i` and a transition functor along each arrow of `I`, with the unit and
composition comparisons of the pseudofunctor. A square in the arrow category of `I` gives a
comparison between the transitions around it, compatible with these unit and composition
comparisons. A cocone over `D` adds the base change from each stage to the cone point, and its
comparison with a transition followed by base change.

These are the functors on the stage categories themselves. The presheaf-domain functors used for
stage recovery are their opposites.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits

namespace CategoryTheory.Pseudofunctor

universe v u

variable {I B : Type*} [Category I] [Category B]
variable (F : LocallyDiscrete B ⥤ᵖ Cat.{v, u})

section Stage

variable (D : I ⥤ B)

/-- The category-valued transition along an arrow of the index category. -/
abbrev stageFunctor {i j : I} (a : i ⟶ j) :
    F.obj (.mk (D.obj i)) ⥤ F.obj (.mk (D.obj j)) :=
  (F.map (D.map a).toLoc).toFunctor

/-- The unit comparison for the category-valued transition. -/
abbrev stageFunctorId (i : I) : F.stageFunctor D (𝟙 i) ≅ 𝟭 (F.obj (.mk (D.obj i))) :=
  Cat.Hom.toNatIso (F.mapId' (D.map (𝟙 i)).toLoc (congrArg Quiver.Hom.toLoc (D.map_id i)))

/-- The pseudofunctor's comparison from a composite transition to its factors. -/
abbrev stageFunctorComp {i j k : I} (a : i ⟶ j) (b : j ⟶ k) :
    F.stageFunctor D (a ≫ b) ≅ F.stageFunctor D a ⋙ F.stageFunctor D b :=
  Cat.Hom.toNatIso (F.mapComp' (D.map a).toLoc (D.map b).toLoc (D.map (a ≫ b)).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_comp a b).symm))

/-- The pseudofunctor comparison for a specified factorization of a stage arrow. -/
abbrev stageFunctorFactorization {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
    (r : i ⟶ k) (hr : a ≫ b = r) :
    F.stageFunctor D r ≅ F.stageFunctor D a ⋙ F.stageFunctor D b :=
  Cat.Hom.toNatIso (F.mapComp' (D.map a).toLoc (D.map b).toLoc (D.map r).toLoc
    (congrArg Quiver.Hom.toLoc ((D.map_comp a b).symm.trans (congrArg D.map hr))))

end Stage

section ArrowSquare

variable (D : I ⥤ B)

/-- The pseudofunctor comparison of the paths around an arrow-category square. -/
def stageArrowSquareIso {a b : Arrow I} (g : a ⟶ b) :
    F.stageFunctor D a.hom ⋙ F.stageFunctor D g.right ≅
      F.stageFunctor D g.left ⋙ F.stageFunctor D b.hom :=
  Cat.Hom.toNatIso (F.isoMapOfCommSq (D.map_commSq ⟨(Arrow.w g).symm⟩).toLoc)

/-- The square comparison factors through the pseudofunctor image of
any diagonal of the square. -/
theorem stageArrowSquareIso_hom_app_factor {a b : Arrow I} (q : a ⟶ b)
    (r : a.left ⟶ b.right) (hr₁ : a.hom ≫ q.right = r) (hr₂ : q.left ≫ b.hom = r)
    (V : F.obj (.mk (D.obj a.left))) :
    (F.stageArrowSquareIso D q).hom.app V =
      (F.stageFunctorFactorization D a.hom q.right r hr₁).inv.app V ≫
        (F.stageFunctorFactorization D q.left b.hom r hr₂).hom.app V := by
  unfold stageArrowSquareIso
  have hIso := F.isoMapOfCommSq_eq (D.map_commSq ⟨(Arrow.w q).symm⟩).toLoc (D.map r).toLoc
    (congrArg Quiver.Hom.toLoc ((D.map_comp a.hom q.right).symm.trans (congrArg D.map hr₁)))
  exact NatTrans.congr_app (congrArg (fun e ↦ Cat.Hom₂.toNatTrans e.hom) hIso) V

/-- Over an identity square, the square comparison followed by the source unit comparison
is the target unit comparison. -/
@[reassoc]
lemma stageArrowSquareIso_id_app (a : Arrow I) (X : F.obj (.mk (D.obj a.left))) :
    (F.stageArrowSquareIso D (𝟙 a)).hom.app X ≫
      (F.stageFunctor D a.hom).map ((F.stageFunctorId D a.left).hom.app X) =
      (F.stageFunctorId D a.right).hom.app ((F.stageFunctor D a.hom).obj X) :=
  F.isoMapOfCommSq_hom_whiskerRight_mapId'_app (D.map_commSq ⟨(Arrow.w (𝟙 a)).symm⟩).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_id a.left))
    (congrArg Quiver.Hom.toLoc (D.map_id a.right)) X

/-- The square comparison of a composite square, followed by the source composition
comparison, is the target composition comparison followed by the two square comparisons. -/
@[reassoc]
lemma stageArrowSquareIso_comp_app {a b c : Arrow I} (f : a ⟶ b) (g : b ⟶ c)
    (X : F.obj (.mk (D.obj a.left))) :
    (F.stageArrowSquareIso D (f ≫ g)).hom.app X ≫
      (F.stageFunctor D c.hom).map ((F.stageFunctorComp D f.left g.left).hom.app X) =
      (F.stageFunctorComp D f.right g.right).hom.app ((F.stageFunctor D a.hom).obj X) ≫
        (F.stageFunctor D g.right).map ((F.stageArrowSquareIso D f).hom.app X) ≫
          (F.stageArrowSquareIso D g).hom.app ((F.stageFunctor D f.left).obj X) :=
  F.isoMapOfCommSq_hom_whiskerRight_mapComp'_app
    (D.map_commSq ⟨(Arrow.w f).symm⟩).toLoc (D.map_commSq ⟨(Arrow.w g).symm⟩).toLoc
    (D.map_commSq ⟨(Arrow.w (f ≫ g)).symm⟩).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_comp f.left g.left).symm)
    (congrArg Quiver.Hom.toLoc (D.map_comp f.right g.right).symm) X

/-- Over the square between identity arrows given by `f` on both sides, the square comparison
followed by the target unit comparison is the transition of the source unit comparison. -/
theorem stageArrowSquareIso_diagonal {i j : I} (f : i ⟶ j)
    (V : F.obj (.mk (D.obj i))) :
    (F.stageArrowSquareIso D
        (Arrow.homMk f f (by simp) : Arrow.mk (𝟙 i) ⟶ Arrow.mk (𝟙 j))).hom.app V ≫
      (F.stageFunctorId D j).hom.app ((F.stageFunctor D f).obj V) =
      (F.stageFunctor D f).map ((F.stageFunctorId D i).hom.app V) :=
  F.isoMapOfCommSq_hom_whiskerLeft_mapId'_app
    (D.map_commSq ⟨(Category.id_comp f).trans (Category.comp_id f).symm⟩).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_id i))
    (congrArg Quiver.Hom.toLoc (D.map_id j)) V

/-- The square comparison on a fixed-source row becomes the inverse
factorization comparison after removing the source identity. -/
@[reassoc]
theorem stageArrowSquareIso_sourceRow {i : I} {a b : Under i} (f : a ⟶ b)
    (V : F.obj (.mk (D.obj i))) :
    (F.stageArrowSquareIso D (Arrow.homMk (𝟙 i) f.right
        ((Category.id_comp _).trans (Under.w f).symm) :
        Arrow.mk a.hom ⟶ Arrow.mk b.hom)).hom.app V ≫
      (F.stageFunctor D b.hom).map ((F.stageFunctorId D i).hom.app V) =
    (F.stageFunctorFactorization D a.hom f.right b.hom (Under.w f)).inv.app V := by
  let q : Arrow.mk a.hom ⟶ Arrow.mk b.hom :=
    Arrow.homMk (𝟙 i) f.right ((Category.id_comp _).trans (Under.w f).symm)
  let R := F.stageFunctorFactorization D a.hom f.right b.hom (Under.w f)
  let S := F.stageFunctorFactorization D (𝟙 i) b.hom b.hom (Category.id_comp _)
  have h : (F.stageArrowSquareIso D q).hom.app V = R.inv.app V ≫ S.hom.app V :=
    F.stageArrowSquareIso_hom_app_factor D q b.hom (Under.w f) (Category.id_comp _) V
  have hId : S.hom.app V ≫
      (F.stageFunctor D b.hom).map ((F.stageFunctorId D i).hom.app V) = 𝟙 _ :=
    F.mapComp'_hom_app_comp_map_mapId'_hom_app (D.map (𝟙 i)).toLoc
      (congrArg Quiver.Hom.toLoc (D.map_id i)) (D.map b.hom).toLoc
      (congrArg Quiver.Hom.toLoc ((D.map_comp (𝟙 i) b.hom).symm.trans
        (congrArg D.map (Category.id_comp b.hom)))) V
  -- The source-row square has identity left component.
  change (F.stageArrowSquareIso D q).hom.app V ≫
      (F.stageFunctor D b.hom).map ((F.stageFunctorId D i).hom.app V) = R.inv.app V
  rw [h, Category.assoc, hId, Category.comp_id]

end ArrowSquare

section Limit

variable {D : I ⥤ B} (c : Cocone D)

/-- The base change from a stage to the cone point. -/
abbrev stageLimitFunctor (i : I) :
    F.obj (.mk (D.obj i)) ⥤ F.obj (.mk c.pt) :=
  (F.map (c.ι.app i).toLoc).toFunctor

/-- The comparison from a stage transition followed by base change to the direct
base change to the cone point. -/
abbrev stageLimitFunctorIso {i j : I} (a : i ⟶ j) :
    F.stageFunctor D a ⋙ F.stageLimitFunctor c j ≅ F.stageLimitFunctor c i :=
  (Cat.Hom.toNatIso
    (F.mapComp' (D.map a).toLoc (c.ι.app j).toLoc (c.ι.app i).toLoc
      (congrArg Quiver.Hom.toLoc (c.w a)))).symm

/-- Base change along an identity removes its unit comparison. -/
@[reassoc]
theorem stageLimitFunctorIso_id_hom_app (i : I) (V : F.obj (.mk (D.obj i))) :
    (F.stageLimitFunctorIso c (𝟙 i)).hom.app V =
      (F.stageLimitFunctor c i).map ((F.stageFunctorId D i).hom.app V) := by
  apply (cancel_epi ((F.stageLimitFunctorIso c (𝟙 i)).inv.app V)).mp
  rw [Iso.inv_hom_id_app]
  exact (F.mapComp'_hom_app_comp_map_mapId'_hom_app (D.map (𝟙 i)).toLoc
    (congrArg Quiver.Hom.toLoc (D.map_id i)) (c.ι.app i).toLoc
    (congrArg Quiver.Hom.toLoc (c.w (𝟙 i))) V).symm

/-- Base-change comparisons compose along a pair of stage arrows. -/
@[reassoc]
theorem stageLimitFunctorIso_comp_hom_app {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
    (V : F.obj (.mk (D.obj i))) :
    (F.stageLimitFunctor c k).map ((F.stageFunctorComp D a b).hom.app V) ≫
        (F.stageLimitFunctorIso c b).hom.app ((F.stageFunctor D a).obj V) ≫
        (F.stageLimitFunctorIso c a).hom.app V =
      (F.stageLimitFunctorIso c (a ≫ b)).hom.app V := by
  have h : (F.stageLimitFunctorIso c (a ≫ b)).inv.app V ≫
        (F.stageLimitFunctor c k).map ((F.stageFunctorComp D a b).hom.app V) =
      (F.stageLimitFunctorIso c a).inv.app V ≫
        (F.stageLimitFunctorIso c b).inv.app ((F.stageFunctor D a).obj V) :=
    F.mapComp'_hom_app_comp_map_mapComp'_hom_app
      (D.map a).toLoc (D.map b).toLoc (c.ι.app k).toLoc (D.map (a ≫ b)).toLoc
      (c.ι.app j).toLoc (c.ι.app i).toLoc
      (congrArg Quiver.Hom.toLoc (D.map_comp a b).symm)
      (congrArg Quiver.Hom.toLoc (c.w b))
      (congrArg Quiver.Hom.toLoc (c.w (a ≫ b)))
      (congrArg Quiver.Hom.toLoc (c.w a)) V
  apply (cancel_epi ((F.stageLimitFunctorIso c (a ≫ b)).inv.app V)).mp
  simp only [reassoc_of% h, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]

/-- Base-change comparisons compose along a specified factorization of a stage arrow. -/
@[reassoc]
theorem stageLimitFunctorIso_factor {i j k : I} (a : i ⟶ j) (b : j ⟶ k)
    (r : i ⟶ k) (hr : a ≫ b = r) (V : F.obj (.mk (D.obj i))) :
    (F.stageLimitFunctor c k).map ((F.stageFunctorFactorization D a b r hr).hom.app V) ≫
        (F.stageLimitFunctorIso c b).hom.app ((F.stageFunctor D a).obj V) ≫
        (F.stageLimitFunctorIso c a).hom.app V =
      (F.stageLimitFunctorIso c r).hom.app V := by
  subst r
  exact F.stageLimitFunctorIso_comp_hom_app c a b V

/-- Base change to the cone point carries the square comparison of an arrow-category square to
the base-change comparisons around the square. -/
@[reassoc]
theorem stageLimitFunctorIso_stageArrowSquareIso {a b : Arrow I} (q : a ⟶ b)
    (V : F.obj (.mk (D.obj a.left))) :
    (F.stageLimitFunctor c b.right).map ((F.stageArrowSquareIso D q).hom.app V) ≫
        (F.stageLimitFunctorIso c b.hom).hom.app ((F.stageFunctor D q.left).obj V) ≫
        (F.stageLimitFunctorIso c q.left).hom.app V =
      (F.stageLimitFunctorIso c q.right).hom.app ((F.stageFunctor D a.hom).obj V) ≫
        (F.stageLimitFunctorIso c a.hom).hom.app V := by
  let r := a.hom ≫ q.right
  let R := stageFunctorFactorization F (D := D) a.hom q.right r rfl
  let S := stageFunctorFactorization F (D := D) q.left b.hom r q.w
  have h : (F.stageArrowSquareIso D q).hom.app V = R.inv.app V ≫ S.hom.app V :=
    F.stageArrowSquareIso_hom_app_factor D q r rfl q.w V
  let L := F.stageLimitFunctor c b.right
  apply (cancel_epi (L.map (R.hom.app V))).mp
  rw [h]
  simp only [Functor.map_comp, Category.assoc]
  have cancel : L.map (R.hom.app V) ≫ L.map (R.inv.app V) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]
  rw [reassoc_of% cancel]
  exact (F.stageLimitFunctorIso_factor c q.left b.hom r q.w V).trans
    (F.stageLimitFunctorIso_factor c a.hom q.right r rfl V).symm

end Limit

end CategoryTheory.Pseudofunctor
