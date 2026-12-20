/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality

/-!
# Pullback transport and equivalences for finite locally free sheaves

This file builds on `TauCeti/AlgebraicGeometry/VectorBundle/Functoriality.lean` to provide:
* `pullbackCompIsoId`: the cancellation isomorphism `pullback g ⋙ pullback f ≅ 𝟭 _` for a section
  `f ≫ g = 𝟙 X`;
* `pullbackEquivOfIso` and `pullback_isEquivalence_of_isIso`: pulling back along a scheme
  isomorphism is an equivalence of categories of finite locally free sheaves;
* `pullbackTransport` and `pullbackTransportIso`: transport of morphisms and isomorphisms
  between pullbacks `a^* E ⟶ b^* F` along a morphism `f : U' ⟶ U` with `f ≫ a = a'` and
  `f ≫ b = b'`.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}}

/-- For a section `f` of `g` (`f ≫ g = 𝟙 X`), pulling back along `g` and then `f` is naturally
isomorphic to the identity functor on finite locally free sheaves. -/
def pullbackCompIsoId {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X) :
    pullback g ⋙ pullback f ≅ 𝟭 (FiniteLocallyFreeSheaf X) :=
  pullbackComp f g ≪≫ eqToIso (congrArg (fun k ↦ pullback k) h) ≪≫ pullbackId X

/-- On underlying modules, `pullbackCompIsoId` agrees with `Scheme.Modules.pullbackCompIsoId`
up to the object transport for the composite pullback. -/
@[simp]
theorem pullbackCompIsoId_hom_app_hom {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (E : FiniteLocallyFreeSheaf X) :
    ((pullbackCompIsoId h).hom.app E).hom =
      eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) ≫
        (Scheme.Modules.pullbackCompIsoId h).hom.app E.obj := by
  simp [pullbackCompIsoId, Scheme.Modules.pullbackCongr]

/-- On underlying modules, the inverse of `pullbackCompIsoId` agrees with the inverse of
`Scheme.Modules.pullbackCompIsoId` up to the object transport for the composite pullback. -/
@[simp]
theorem pullbackCompIsoId_inv_app_hom {f : X ⟶ Y} {g : Y ⟶ X} (h : f ≫ g = 𝟙 X)
    (E : FiniteLocallyFreeSheaf X) :
    ((pullbackCompIsoId h).inv.app E).hom =
      (Scheme.Modules.pullbackCompIsoId h).inv.app E.obj ≫
        eqToHom (by simp only [Functor.comp_obj, pullback_obj_obj]) := by
  simp [pullbackCompIsoId, Scheme.Modules.pullbackCongr]

/-- Pulling back along a scheme isomorphism induces an equivalence of categories of finite locally
free sheaves. -/
def pullbackEquivOfIso (e : X ≅ Y) : FiniteLocallyFreeSheaf Y ≌ FiniteLocallyFreeSheaf X :=
  CategoryTheory.Equivalence.mk (pullback e.hom) (pullback e.inv)
    (pullbackCompIsoId e.inv_hom_id).symm (pullbackCompIsoId e.hom_inv_id)

@[simp]
lemma pullbackEquivOfIso_functor (e : X ≅ Y) :
    (pullbackEquivOfIso e).functor = pullback e.hom := (rfl)

@[simp]
lemma pullbackEquivOfIso_inverse (e : X ≅ Y) :
    (pullbackEquivOfIso e).inverse = pullback e.inv := (rfl)

instance pullback_isEquivalence_of_isIso (f : X ⟶ Y) [IsIso f] : (pullback f).IsEquivalence := by
  have := (pullbackEquivOfIso (asIso f)).isEquivalence_functor
  simpa only [pullbackEquivOfIso_functor, asIso_hom] using this

section Transport

variable {U U' U'' : Scheme.{u}}

/-- Transport a morphism `a^* E ⟶ b^* F` along a morphism `f : U' ⟶ U` with `f ≫ a = a'` and
`f ≫ b = b'`, using the pullback composition comparison. -/
def pullbackTransport {a b : U ⟶ X} {a' b' : U' ⟶ X}
    (f : U' ⟶ U) (ha : f ≫ a = a') (hb : f ≫ b = b') {E F : FiniteLocallyFreeSheaf X}
    (φ : (pullback a).obj E ⟶ (pullback b).obj F) :
    (pullback a').obj E ⟶ (pullback b').obj F :=
  (eqToIso (congrArg pullback ha)).inv.app E ≫
    (pullbackComp f a).inv.app E ≫
    (pullback f).map φ ≫
    (pullbackComp f b).hom.app F ≫
    (eqToIso (congrArg pullback hb)).hom.app F

/-- On underlying modules, `pullbackTransport` is conjugated by `Scheme.Modules.pullbackCongr`
and `Scheme.Modules.pullbackComp`. -/
theorem pullbackTransport_hom {a b : U ⟶ X} {a' b' : U' ⟶ X}
    (f : U' ⟶ U) (ha : f ≫ a = a') (hb : f ≫ b = b') {E F : FiniteLocallyFreeSheaf X}
    (φ : (pullback a).obj E ⟶ (pullback b).obj F) :
    (pullbackTransport f ha hb φ).hom =
      eqToHom (pullback_obj_obj a' E) ≫
        (Scheme.Modules.pullbackCongr ha).inv.app E.obj ≫
        (Scheme.Modules.pullbackComp f a).inv.app E.obj ≫
        (Scheme.Modules.pullback f).map
          (eqToHom (pullback_obj_obj a E).symm ≫ φ.hom ≫ eqToHom (pullback_obj_obj b F)) ≫
        (Scheme.Modules.pullbackComp f b).hom.app F.obj ≫
        (Scheme.Modules.pullbackCongr hb).hom.app F.obj ≫
        eqToHom (pullback_obj_obj b' F).symm := by
  subst ha hb
  simp [pullbackTransport, pullbackComp_inv_app_hom, pullbackComp_app_hom_hom, pullback_map_hom,
    Scheme.Modules.pullbackCongr, Functor.map_comp, eqToHom_map, Category.assoc]

/-- Transporting an identity morphism produces the identity morphism. -/
@[simp]
lemma pullbackTransport_id_hom {a : U ⟶ X} {a' : U' ⟶ X}
    (f : U' ⟶ U) (ha : f ≫ a = a') (E : FiniteLocallyFreeSheaf X) :
    pullbackTransport f ha ha (𝟙 ((pullback a).obj E)) = 𝟙 ((pullback a').obj E) := by
  simp [pullbackTransport]

/-- Transport preserves composition of morphisms. -/
@[simp]
lemma pullbackTransport_comp_hom {a b c : U ⟶ X} {a' b' c' : U' ⟶ X}
    (f : U' ⟶ U) (ha : f ≫ a = a') (hb : f ≫ b = b') (hc : f ≫ c = c')
    {E F G : FiniteLocallyFreeSheaf X}
    (φ : (pullback a).obj E ⟶ (pullback b).obj F)
    (ψ : (pullback b).obj F ⟶ (pullback c).obj G) :
    pullbackTransport f ha hb φ ≫ pullbackTransport f hb hc ψ =
      pullbackTransport f ha hc (φ ≫ ψ) := by
  simp [pullbackTransport, Category.assoc]

/-- Transport depends only on the underlying morphism `f`, not on its presentation or the
equality proofs. -/
lemma pullbackTransport_congr {a b : U ⟶ X} {a' b' : U' ⟶ X}
    {f₁ f₂ : U' ⟶ U} (hf : f₁ = f₂)
    (ha₁ : f₁ ≫ a = a') (hb₁ : f₁ ≫ b = b') (ha₂ : f₂ ≫ a = a') (hb₂ : f₂ ≫ b = b')
    {E F : FiniteLocallyFreeSheaf X} (φ : (pullback a).obj E ⟶ (pullback b).obj F) :
    pullbackTransport f₁ ha₁ hb₁ φ = pullbackTransport f₂ ha₂ hb₂ φ := by
  subst hf
  rfl

/-- Transporting along the identity morphism leaves a morphism unchanged. -/
@[simp]
lemma pullbackTransport_id_map {a b : U ⟶ X} {E F : FiniteLocallyFreeSheaf X}
    (φ : (pullback a).obj E ⟶ (pullback b).obj F) :
    pullbackTransport (𝟙 U) (Category.id_comp a) (Category.id_comp b) φ = φ := by
  apply ObjectProperty.hom_ext
  rw [pullbackTransport_hom]
  set φ₀ : (Scheme.Modules.pullback a).obj E.obj ⟶ (Scheme.Modules.pullback b).obj F.obj :=
    eqToHom (pullback_obj_obj a E).symm ≫ φ.hom ≫ eqToHom (pullback_obj_obj b F)
  have h1 : (Scheme.Modules.pullbackComp (𝟙 U) a).inv.app E.obj ≫
      (Scheme.Modules.pullbackId U).hom.app ((Scheme.Modules.pullback a).obj E.obj) =
      (Scheme.Modules.pullbackCongr (Category.id_comp a)).hom.app E.obj := by
    simpa [Scheme.Modules.pullbackCongr] using
      Scheme.Modules.pseudofunctor_right_unitality_app a E.obj
  have h2 : (Scheme.Modules.pullbackComp (𝟙 U) b).hom.app F.obj ≫
      (Scheme.Modules.pullbackCongr (Category.id_comp b)).hom.app F.obj =
      (Scheme.Modules.pullbackId U).hom.app ((Scheme.Modules.pullback b).obj F.obj) := by
    have h2' := Scheme.Modules.pseudofunctor_right_unitality_app b F.obj
    apply (cancel_epi ((Scheme.Modules.pullbackComp (𝟙 U) b).inv.app F.obj)).1
    simpa [Scheme.Modules.pullbackCongr] using h2'.symm
  have hnat := (Scheme.Modules.pullbackId U).hom.naturality φ₀
  dsimp only [Functor.id_map] at hnat
  have hmid : (Scheme.Modules.pullbackComp (𝟙 U) a).inv.app E.obj ≫
      (Scheme.Modules.pullback (𝟙 U)).map φ₀ ≫
      (Scheme.Modules.pullbackComp (𝟙 U) b).hom.app F.obj ≫
      (Scheme.Modules.pullbackCongr (Category.id_comp b)).hom.app F.obj =
      (Scheme.Modules.pullbackCongr (Category.id_comp a)).hom.app E.obj ≫ φ₀ := by
    rw [h2, hnat, reassoc_of% h1]
  rw [reassoc_of% hmid, Iso.inv_hom_id_app_assoc]
  simp only [φ₀, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp, Category.comp_id]

/-- Transport along a composite equals successive transport. -/
lemma pullbackTransport_comp_map {a b : U ⟶ X} {a' b' : U' ⟶ X} {a'' b'' : U'' ⟶ X}
    (g : U'' ⟶ U') (f : U' ⟶ U)
    (ha : f ≫ a = a') (hb : f ≫ b = b') (ha' : g ≫ a' = a'') (hb' : g ≫ b' = b'')
    {E F : FiniteLocallyFreeSheaf X} (φ : (pullback a).obj E ⟶ (pullback b).obj F) :
    pullbackTransport g ha' hb' (pullbackTransport f ha hb φ) =
      pullbackTransport (g ≫ f) (by rw [Category.assoc, ha, ha'])
        (by rw [Category.assoc, hb, hb']) φ := by
  subst ha hb ha' hb'
  apply ObjectProperty.hom_ext
  rw [pullbackTransport_hom, pullbackTransport_hom, pullbackTransport_hom]
  set φ₀ : (Scheme.Modules.pullback a).obj E.obj ⟶ (Scheme.Modules.pullback b).obj F.obj :=
    eqToHom (pullback_obj_obj a E).symm ≫ φ.hom ≫ eqToHom (pullback_obj_obj b F)
  have hnat := (Scheme.Modules.pullbackComp g f).hom.naturality φ₀
  dsimp only [Functor.comp_map] at hnat
  simp only [Scheme.Modules.pullbackCongr, eqToIso.inv, eqToIso.hom, eqToHom_app,
    Functor.map_comp, NatTrans.id_app, CategoryTheory.Functor.map_id,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_trans]
  have hL := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
    g f a E.obj
  have hR := Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app
    g f b F.obj
  rw [reassoc_of% hL, reassoc_of% hR, reassoc_of% hnat, Iso.inv_hom_id_app_assoc]
  simp [eqToHom_trans_assoc]

/-- Transport an isomorphism `a^* E ≅ b^* F` along `f : U' ⟶ U` with `f ≫ a = a'` and
`f ≫ b = b'`. -/
def pullbackTransportIso {a b : U ⟶ X} {a' b' : U' ⟶ X}
    (f : U' ⟶ U) (ha : f ≫ a = a') (hb : f ≫ b = b') {E F : FiniteLocallyFreeSheaf X}
    (φ : (pullback a).obj E ≅ (pullback b).obj F) :
    (pullback a').obj E ≅ (pullback b').obj F where
  hom := pullbackTransport f ha hb φ.hom
  inv := pullbackTransport f hb ha φ.inv
  hom_inv_id := by rw [pullbackTransport_comp_hom, φ.hom_inv_id, pullbackTransport_id_hom]
  inv_hom_id := by rw [pullbackTransport_comp_hom, φ.inv_hom_id, pullbackTransport_id_hom]

@[simp]
lemma pullbackTransportIso_hom {a b : U ⟶ X} {a' b' : U' ⟶ X}
    (f : U' ⟶ U) (ha : f ≫ a = a') (hb : f ≫ b = b') {E F : FiniteLocallyFreeSheaf X}
    (φ : (pullback a).obj E ≅ (pullback b).obj F) :
    (pullbackTransportIso f ha hb φ).hom = pullbackTransport f ha hb φ.hom := (rfl)

@[simp]
lemma pullbackTransportIso_inv {a b : U ⟶ X} {a' b' : U' ⟶ X}
    (f : U' ⟶ U) (ha : f ≫ a = a') (hb : f ≫ b = b') {E F : FiniteLocallyFreeSheaf X}
    (φ : (pullback a).obj E ≅ (pullback b).obj F) :
    (pullbackTransportIso f ha hb φ).inv = pullbackTransport f hb ha φ.inv := (rfl)

end Transport

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
