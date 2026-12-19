/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.CategoryTheory.Monoidal.Subcategory

/-!
# Functorial pullback of finite locally free sheaves

Pulling back a finite locally free sheaf along the identity is naturally isomorphic to the
original sheaf. Pullback along a composite is naturally isomorphic to successive pullback. The
pullback of the structure sheaf is the structure sheaf, and pullback is strong symmetric monoidal
with comparison maps lifted from module pullback. These comparisons are the restrictions of the
corresponding comparisons for all modules on a scheme.
Comparison around a commutative square gives the data needed for base-change naturality
of the vector-bundle equivalence.

The construction follows the full-subcategory comparisons for invertible sheaves in
`TauCeti/AlgebraicGeometry/LineBundle/Functoriality.lean`; finite local freeness replaces
invertibility throughout.
-/

public section

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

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

section Monoidal

variable (f : X ⟶ Y)

/-- Pullback of finite locally free sheaves along any scheme morphism is strong symmetric
monoidal, lifted from `Scheme.Modules.pullbackBraided`. -/
instance pullbackBraided : (pullback f).Braided := by
  let F : FiniteLocallyFreeSheaf Y ⥤ X.Modules :=
    (Scheme.Modules.isFiniteLocallyFree Y).ι ⋙ Scheme.Modules.pullback f
  let H := (Scheme.Modules.isFiniteLocallyFree X).lift F
    (fun E ↦ Scheme.Modules.isFiniteLocallyFree_pullback f E.property)
  letI : H.Braided := ObjectProperty.braidedLift _ F _
  let i : H ≅ pullback f :=
    NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _ (eqToIso (pullback_obj_obj f E).symm))
      fun {E F'} φ ↦ by
        apply ObjectProperty.hom_ext
        -- Compare lifted and canonical pullback maps across the full-subcategory wrapper.
        change (Scheme.Modules.pullback f).map φ.hom ≫ eqToHom (pullback_obj_obj f F').symm =
          eqToHom (pullback_obj_obj f E).symm ≫ ((pullback f).map φ).hom
        rw [pullback_map_hom]
        simp
  letI : (pullback f).Monoidal := Functor.Monoidal.transport i
  letI : NatTrans.IsMonoidal i.hom := Functor.Monoidal.natTransIsMonoidal_of_transport i
  exact { toMonoidal := inferInstance
          braided := (Functor.LaxBraided.ofNatIso i).braided }

/-- The inverse tensor comparison of pullback of finite locally free sheaves is the module
comparison, transported along `pullback_obj_obj`. -/
@[simp]
theorem pullback_δ_hom (E F : FiniteLocallyFreeSheaf Y) :
    (δ (pullback f) E F).hom =
      eqToHom (pullback_obj_obj f (E ⊗ F)) ≫
        δ (Scheme.Modules.pullback f) E.obj F.obj ≫
        (eqToHom (pullback_obj_obj f E).symm ⊗ₘ eqToHom (pullback_obj_obj f F).symm) := by
  -- Transport along the isomorphism in `pullbackBraided` without unfolding `pullback`.
  change (eqToHom (pullback_obj_obj f (E ⊗ F)) ≫
    δ ((Scheme.Modules.isFiniteLocallyFree Y).ι ⋙ Scheme.Modules.pullback f) E F) ≫ _ = _
  have hδ : δ ((Scheme.Modules.isFiniteLocallyFree Y).ι ⋙ Scheme.Modules.pullback f) E F =
      δ (Scheme.Modules.pullback f) E.obj F.obj :=
    (congrArg (· ≫ δ (Scheme.Modules.pullback f) E.obj F.obj)
      ((Scheme.Modules.pullback f).map_id (E.obj ⊗ F.obj))).trans (Category.id_comp _)
  rw [Category.assoc, hδ]
  simp [ObjectProperty.isoMk_hom, eqToIso.hom]

/-- The inverse unit comparison of pullback of finite locally free sheaves is
`Scheme.Modules.pullbackObjUnitIso`. -/
@[simp]
theorem pullback_η_hom :
    (η (pullback f)).hom =
      eqToHom (pullback_obj_obj f (𝟙_ _)) ≫ (Scheme.Modules.pullbackObjUnitIso f).hom := by
  -- Transport along the isomorphism in `pullbackBraided` without unfolding `pullback`.
  change eqToHom (pullback_obj_obj f (𝟙_ _)) ≫
    η ((Scheme.Modules.isFiniteLocallyFree Y).ι ⋙ Scheme.Modules.pullback f) = _
  have hη : η ((Scheme.Modules.isFiniteLocallyFree Y).ι ⋙ Scheme.Modules.pullback f) =
      (Scheme.Modules.pullbackObjUnitIso f).hom :=
    (congrArg (· ≫ η (Scheme.Modules.pullback f))
      ((Scheme.Modules.pullback f).map_id (𝟙_ Y.Modules))).trans
        ((Category.id_comp _).trans (Scheme.Modules.pullback_η f))
  rw [hη]

/-- The tensor comparison of pullback of finite locally free sheaves inverts the module
comparison, transported along `pullback_obj_obj`. -/
@[simp]
theorem pullback_μ_hom (E F : FiniteLocallyFreeSheaf Y) :
    (μ (pullback f) E F).hom =
      (eqToHom (pullback_obj_obj f E) ⊗ₘ eqToHom (pullback_obj_obj f F)) ≫
        μ (Scheme.Modules.pullback f) E.obj F.obj ≫
        eqToHom (pullback_obj_obj f (E ⊗ F)).symm := by
  have h : (μ (pullback f) E F).hom ≫ (δ (pullback f) E F).hom = 𝟙 _ :=
    congrArg (fun m ↦ m.hom) (Functor.Monoidal.μ_δ (pullback f) E F)
  apply (cancel_mono (δ (pullback f) E F).hom).1
  refine h.trans ?_
  rw [pullback_δ_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Functor.Monoidal.μ_δ_assoc]
  rw [tensorHom_comp_tensorHom]
  simp only [eqToHom_trans, eqToHom_refl]
  -- `𝟙 (M ⊗ N) = 𝟙 M ⊗ₘ 𝟙 N`.
  exact (id_tensorHom_id _ _).symm

/-- The unit comparison of pullback of finite locally free sheaves inverts
`Scheme.Modules.pullbackObjUnitIso`. -/
@[simp]
theorem pullback_ε_hom :
    (ε (pullback f)).hom =
      (Scheme.Modules.pullbackObjUnitIso f).inv ≫ eqToHom (pullback_obj_obj f (𝟙_ _)).symm := by
  have h : (ε (pullback f)).hom ≫ (η (pullback f)).hom = 𝟙 _ :=
    congrArg (fun m ↦ m.hom) (Functor.Monoidal.ε_η (pullback f))
  apply (cancel_mono (η (pullback f)).hom).1
  refine h.trans ?_
  rw [pullback_η_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id]

instance isMonoidal_pullbackCompιIso_hom {X' Y' : Scheme.{u}} (f : X' ⟶ Y') :
    NatTrans.IsMonoidal (pullbackCompιIso f).hom where
  unit := by
    simp only [Functor.LaxMonoidal.comp_ε, ObjectProperty.ι_ε, ObjectProperty.ι_map,
      Category.id_comp, pullbackCompιIso_hom_app, pullback_ε_hom, Scheme.Modules.pullback_ε,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  tensor E F := by
    simp only [Functor.LaxMonoidal.comp_μ, ObjectProperty.ι_μ, ObjectProperty.ι_map,
      ObjectProperty.ι_obj, pullbackCompιIso_hom_app, pullback_μ_hom,
      Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact Category.id_comp _

end Monoidal

end FiniteLocallyFreeSheaf

end

end AlgebraicGeometry

end TauCeti
