/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

import TauCeti.AlgebraicGeometry.Modules.Pullback.Coherence

/-!
# Functorial pullback of finite locally free sheaves

Pulling back a finite locally free sheaf along the identity is naturally isomorphic to the
original sheaf. Pullback along a composite is naturally isomorphic to successive pullback. The
pullback of the structure sheaf is the structure sheaf. These comparisons are the restrictions of
the corresponding comparisons for all modules on a scheme. The same restriction gives the
comparison of composite pullbacks around a commutative square. These comparisons are the data needed
for base-change naturality of the vector-bundle equivalence.

The construction follows the full-subcategory comparisons for invertible sheaves in
`TauCeti/AlgebraicGeometry/LineBundle/Functoriality.lean`; finite local freeness replaces
invertibility throughout.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

noncomputable section

namespace FiniteLocallyFreeSheaf

variable {X Y Z W : Scheme.{u}}

/-- Pullback along the identity is naturally isomorphic to the identity functor on finite locally
free sheaves. -/
def pullbackId (X : Scheme.{u}) : pullback (𝟙 X) ≅ 𝟭 (FiniteLocallyFreeSheaf X) :=
  NatIso.ofComponents (fun E ↦
    ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree X)
      ((eqToIso (pullback_obj_obj (𝟙 X) E)) ≪≫
        (Scheme.Modules.pullbackId X).app E.obj)) (by
    intro E F φ
    apply ObjectProperty.hom_ext
    simp [ObjectProperty.isoMk, ObjectProperty.homMk, pullback_map_hom,
      Category.assoc, (Scheme.Modules.pullbackId X).hom.naturality φ.hom])

/-- On underlying modules, the identity comparison is Mathlib's pullback identity comparison. -/
@[simp]
theorem pullbackId_app_hom_hom (X : Scheme.{u}) (E : FiniteLocallyFreeSheaf X) :
    ((pullbackId X).hom.app E).hom =
      eqToHom (pullback_obj_obj (𝟙 X) E) ≫
        (Scheme.Modules.pullbackId X).hom.app E.obj := by
  simp only [pullbackId, NatIso.ofComponents_hom_app, ObjectProperty.isoMk_hom,
    Iso.trans_hom, eqToIso.hom, ObjectProperty.homMk_hom, Iso.app_hom]

/-- The inverse identity comparison on underlying modules is Mathlib's inverse comparison. -/
@[simp]
theorem pullbackId_inv_app_hom (X : Scheme.{u}) (E : FiniteLocallyFreeSheaf X) :
    ((pullbackId X).inv.app E).hom =
      (Scheme.Modules.pullbackId X).inv.app E.obj ≫
        eqToHom (pullback_obj_obj (𝟙 X) E).symm := by
  simp only [pullbackId, NatIso.ofComponents_inv_app, ObjectProperty.isoMk_inv,
    Iso.trans_inv, eqToIso.inv, ObjectProperty.homMk_hom, Iso.app_inv]

private lemma pullbackComp_obj_obj (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : FiniteLocallyFreeSheaf Z) :
    ((pullback g ⋙ pullback f).obj E).obj =
      (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).obj E.obj :=
  (pullback_obj_obj f ((pullback g).obj E)).trans
    (congrArg (Scheme.Modules.pullback f).obj (pullback_obj_obj g E))

/-- Pullback along a composite is naturally isomorphic to successive pullback of finite locally
free sheaves. -/
def pullbackComp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullback g ⋙ pullback f ≅ pullback (f ≫ g) :=
  NatIso.ofComponents (fun E ↦
    ObjectProperty.isoMk (Scheme.Modules.isFiniteLocallyFree X)
      ((eqToIso (pullbackComp_obj_obj f g E)) ≪≫
        (Scheme.Modules.pullbackComp f g).app E.obj ≪≫
        eqToIso (pullback_obj_obj (f ≫ g) E).symm)) (by
    intro E F φ
    apply ObjectProperty.hom_ext
    simp only [Functor.comp_obj, Functor.comp_map, ObjectProperty.isoMk_hom,
      Iso.trans_hom, eqToIso.hom, Iso.app_hom, ObjectProperty.FullSubcategory.comp_hom,
      pullback_map_hom, Functor.map_comp, Category.assoc, ObjectProperty.homMk_hom,
      eqToHom_trans_assoc, eqToHom_refl, eqToHom_map, eqToHom_trans,
      Category.id_comp]
    -- Regroup the composites so module-pullback naturality applies inside the transports.
    have h := (Scheme.Modules.pullbackComp f g).hom.naturality φ.hom
    simp only [Functor.comp_map] at h
    calc
      _ = eqToHom (pullbackComp_obj_obj f g E) ≫
          ((Scheme.Modules.pullback f).map ((Scheme.Modules.pullback g).map φ.hom) ≫
            (Scheme.Modules.pullbackComp f g).hom.app F.obj) ≫
          eqToHom (pullback_obj_obj (f ≫ g) F).symm := by simp only [Category.assoc]
      _ = _ := by rw [h]; simp only [Category.assoc])

/-- On underlying modules, the composition comparison is Mathlib's pullback composition
comparison. -/
@[simp]
theorem pullbackComp_app_hom_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : FiniteLocallyFreeSheaf Z) :
    ((pullbackComp f g).hom.app E).hom =
      eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) ≫
        (Scheme.Modules.pullbackComp f g).hom.app E.obj ≫
        eqToHom (pullback_obj_obj (f ≫ g) E).symm := by
  simp only [pullbackComp, NatIso.ofComponents_hom_app, ObjectProperty.isoMk_hom,
    Iso.trans_hom, eqToIso.hom, ObjectProperty.homMk_hom, Iso.app_hom]

/-- The inverse composition comparison on underlying modules is Mathlib's inverse comparison. -/
@[simp]
theorem pullbackComp_inv_app_hom (f : X ⟶ Y) (g : Y ⟶ Z)
    (E : FiniteLocallyFreeSheaf Z) :
    ((pullbackComp f g).inv.app E).hom =
      eqToHom (pullback_obj_obj (f ≫ g) E) ≫
        (Scheme.Modules.pullbackComp f g).inv.app E.obj ≫
        -- Reconstruct this equality because the comparison lemma above is private.
        eqToHom (show (Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).obj E.obj =
          ((pullback g ⋙ pullback f).obj E).obj by
            simp only [Functor.comp_obj, pullback_obj_obj]) := by
  simp only [pullbackComp, NatIso.ofComponents_inv_app, ObjectProperty.isoMk_inv,
    Iso.trans_inv, eqToIso.inv, ObjectProperty.homMk_hom, Iso.app_inv,
    Category.assoc]

/-- The comparison `t^* r^* ≅ l^* b^*` around a commutative square of schemes, obtained by
lifting `Scheme.Modules.pullbackCompIsoOfCommSq` to finite locally free sheaves. -/
def pullbackCompIsoOfCommSq {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) : pullback r ⋙ pullback t ≅ pullback b ⋙ pullback l :=
  pullbackComp t r ≪≫ eqToIso (congrArg (fun k ↦ pullback k) sq.w) ≪≫ (pullbackComp l b).symm

/-- On underlying modules the forward comparison around a square is the module comparison,
with the object transports for the two composite pullbacks. -/
@[simp]
lemma pullbackCompIsoOfCommSq_hom_app_hom {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) (E : FiniteLocallyFreeSheaf Z) :
    ((pullbackCompIsoOfCommSq sq).hom.app E).hom =
      eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.app E.obj ≫
        eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) := by
  simp [pullbackCompIsoOfCommSq, Scheme.Modules.pullbackCongr]

/-- On underlying modules the inverse comparison around a square is the inverse module
comparison, with the object transports for the two composite pullbacks. -/
@[simp]
lemma pullbackCompIsoOfCommSq_inv_app_hom {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) (E : FiniteLocallyFreeSheaf Z) :
    ((pullbackCompIsoOfCommSq sq).inv.app E).hom =
      eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq sq).inv.app E.obj ≫
        eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) := by
  simp [pullbackCompIsoOfCommSq, Scheme.Modules.pullbackCongr]

/-- The pullback of the structure sheaf, the unit `𝒪_Y` of finite locally free sheaves on `Y`, is
the structure sheaf `𝒪_X`: the identification `f^* 𝒪_Y ≅ 𝒪_X` of
`Scheme.Modules.pullbackObjUnitIso`, as finite locally free sheaves. -/
def pullbackUnitIso (f : X ⟶ Y) :
    (pullback f).obj (𝟙_ (FiniteLocallyFreeSheaf Y)) ≅ 𝟙_ (FiniteLocallyFreeSheaf X) :=
  ObjectProperty.isoMk _
    (eqToIso (pullback_obj_obj f _) ≪≫ Scheme.Modules.pullbackObjUnitIso f)

/-- On underlying modules, the unit comparison is `Scheme.Modules.pullbackObjUnitIso`. -/
@[simp]
theorem pullbackUnitIso_hom_hom (f : X ⟶ Y) :
    (pullbackUnitIso f).hom.hom =
      eqToHom (pullback_obj_obj f (𝟙_ _)) ≫ (Scheme.Modules.pullbackObjUnitIso f).hom := by
  simp only [pullbackUnitIso, ObjectProperty.isoMk_hom, Iso.trans_hom, eqToIso.hom,
    ObjectProperty.homMk_hom]

/-- On underlying modules, the inverse unit comparison is the inverse of
`Scheme.Modules.pullbackObjUnitIso`. -/
@[simp]
theorem pullbackUnitIso_inv_hom (f : X ⟶ Y) :
    (pullbackUnitIso f).inv.hom =
      (Scheme.Modules.pullbackObjUnitIso f).inv ≫ eqToHom (pullback_obj_obj f (𝟙_ _)).symm := by
  simp only [pullbackUnitIso, ObjectProperty.isoMk_inv, Iso.trans_inv, eqToIso.inv,
    ObjectProperty.homMk_hom]

/-- The comparison around vertically pasted squares is the composite of the two comparisons,
up to the pullback composition isomorphisms. -/
@[reassoc]
lemma _root_.CategoryTheory.CommSq.pullbackCompIsoOfCommSq_vert_comp_hom_app
    {Y Z W W' Z' : Scheme.{u}}
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} {l' : W ⟶ W'} {r' : Z ⟶ Z'}
    {b' : W' ⟶ Z'} (sq : CommSq t l r b) (sq' : CommSq b l' r' b')
    (M : FiniteLocallyFreeSheaf Z') :
    (pullback t).map ((pullbackComp r r').hom.app M) ≫
        (pullbackCompIsoOfCommSq (sq.vert_comp sq')).hom.app M =
      (pullbackCompIsoOfCommSq sq).hom.app ((pullback r').obj M) ≫
        (pullback l).map ((pullbackCompIsoOfCommSq sq').hom.app M) ≫
          (pullbackComp l l').hom.app ((pullback b').obj M) := by
  apply ObjectProperty.hom_ext
  have hn := (Scheme.Modules.pullbackCompIsoOfCommSq sq).hom.naturality
    (eqToHom (pullback_obj_obj r' M))
  have hm := (Scheme.Modules.pullbackComp l l').hom.naturality
    (eqToHom (pullback_obj_obj b' M).symm)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn hm
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullback_map_hom,
    pullbackComp_app_hom_hom, pullbackCompIsoOfCommSq_hom_app_hom, Category.assoc,
    Functor.map_comp, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [Scheme.Modules.pullbackCompIsoOfCommSq_vert_comp_hom_app_assoc sq sq' M.obj]
  simp only [eqToHom_map] at hn hm
  rw [← reassoc_of% hn, reassoc_of% hm]
  simp only [eqToHom_trans_assoc, eqToHom_trans]

/-- The inverse comparisons for two pasted squares transport a composite pullback. -/
lemma _root_.CategoryTheory.CommSq.pullbackCompIsoOfCommSq_vert_comp_inv_app
    {Y Z W W' Z' : Scheme.{u}}
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z} {l' : W ⟶ W'} {r' : Z ⟶ Z'}
    {b' : W' ⟶ Z'} (sq : CommSq t l r b) (sq' : CommSq b l' r' b')
    (M : FiniteLocallyFreeSheaf Z') :
    (pullback l).map ((pullbackCompIsoOfCommSq sq').inv.app M) ≫
        (pullbackCompIsoOfCommSq sq).inv.app ((pullback r').obj M) ≫
          (pullback t).map ((pullbackComp r r').hom.app M) =
      (pullbackComp l l').hom.app ((pullback b').obj M) ≫
        (pullbackCompIsoOfCommSq (sq.vert_comp sq')).inv.app M := by
  rw [← cancel_mono ((pullbackCompIsoOfCommSq (sq.vert_comp sq')).hom.app M)]
  simp only [Category.assoc, sq.pullbackCompIsoOfCommSq_vert_comp_hom_app sq',
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, ← Functor.map_comp_assoc]
  simp

lemma _root_.CategoryTheory.CommSq.pullbackCompIsoOfCommSq_inv_app_eq_flip {Y Z W : Scheme.{u}}
    {t : X ⟶ Y} {l : X ⟶ W} {r : Y ⟶ Z} {b : W ⟶ Z}
    (sq : CommSq t l r b) (M : FiniteLocallyFreeSheaf Z) :
    (pullbackCompIsoOfCommSq sq).inv.app M = (pullbackCompIsoOfCommSq sq.flip).hom.app M := by
  apply ObjectProperty.hom_ext
  rw [pullbackCompIsoOfCommSq_hom_app_hom, pullbackCompIsoOfCommSq_inv_app_hom,
    Scheme.Modules.pullbackCompIsoOfCommSq_inv_app_eq_flip]

/-- The identity square acts by the two identity pullback comparisons. -/
lemma _root_.AlgebraicGeometry.Scheme.Hom.pullbackCompIsoOfCommSq_id_inv_app (σ : X ⟶ Y)
    (hcomm : 𝟙 X ≫ σ = σ ≫ 𝟙 Y) (M : FiniteLocallyFreeSheaf Y) :
    (pullbackCompIsoOfCommSq ⟨hcomm.symm⟩).inv.app M =
      (pullbackId X).hom.app ((pullback σ).obj M) ≫
        (pullback σ).map ((pullbackId Y).inv.app M) := by
  apply ObjectProperty.hom_ext
  simp only [pullbackCompIsoOfCommSq_inv_app_hom, ObjectProperty.FullSubcategory.comp_hom,
    pullback_map_hom, pullbackId_app_hom_hom, pullbackId_inv_app_hom,
    Scheme.Modules.pullbackCompIsoOfCommSq_id_inv_app σ hcomm, Functor.map_comp, eqToHom_map,
    Category.assoc, eqToHom_trans]
  have hn := (Scheme.Modules.pullbackId X).hom.naturality (eqToHom (pullback_obj_obj σ M))
  simp only [Functor.id_map, eqToHom_map] at hn
  rw [← reassoc_of% hn, eqToHom_trans_assoc]

end FiniteLocallyFreeSheaf

end

end AlgebraicGeometry

end TauCeti
