/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

/-!
# Pullback transport for finite locally free sheaves

`pullbackTransport` and `pullbackTransportIso` transport morphisms and isomorphisms
  between pullbacks `a^* E ⟶ b^* F` along a morphism `f : U' ⟶ U` with `f ≫ a = a'` and
  `f ≫ b = b'`. Composition of transports controls successive restrictions and reversal.
-/

public section

open CategoryTheory

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable {X Y : Scheme.{u}}

section Transport

variable {U U' U'' Z : Scheme.{u}}

/-- Transport a morphism `a^* E ⟶ b^* F` along a morphism `f : U' ⟶ U` with `f ≫ a = a'` and
`f ≫ b = b'`, using the pullback composition comparison. -/
def pullbackTransport {a : U ⟶ X} {b : U ⟶ Y}
    {a' : U' ⟶ X} {b' : U' ⟶ Y}
    (f : U' ⟶ U) (ha : f ≫ a = a') (hb : f ≫ b = b')
    {E : FiniteLocallyFreeSheaf X} {F : FiniteLocallyFreeSheaf Y}
    (φ : (pullback a).obj E ⟶ (pullback b).obj F) :
    (pullback a').obj E ⟶ (pullback b').obj F :=
  ObjectProperty.homMk (eqToHom (pullback_obj_obj a' E) ≫
    Descent.modulesPullHom
      (eqToHom (pullback_obj_obj a E).symm ≫ φ.hom ≫ eqToHom (pullback_obj_obj b F))
      f a' b' ha hb ≫ eqToHom (pullback_obj_obj b' F).symm)

/-- On underlying modules, `pullbackTransport` is conjugated by `Scheme.Modules.pullbackCongr`
and `Scheme.Modules.pullbackComp`. -/
theorem pullbackTransport_hom {a : U ⟶ X} {b : U ⟶ Y}
    {a' : U' ⟶ X} {b' : U' ⟶ Y}
    (f : U' ⟶ U) (ha : f ≫ a = a') (hb : f ≫ b = b')
    {E : FiniteLocallyFreeSheaf X} {F : FiniteLocallyFreeSheaf Y}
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
  simp only [pullbackTransport, ObjectProperty.homMk_hom, Descent.modulesPullHom_eq_pullHom,
    Descent.modulesPseudofunctor_pullHom, Category.assoc]

open Pseudofunctor.LocallyDiscreteOpToCat

/-- Transporting an identity morphism produces the identity morphism. -/
@[simp]
lemma pullbackTransport_id {a : U ⟶ X} {a' : U' ⟶ X}
    (f : U' ⟶ U) (ha : f ≫ a = a') (E : FiniteLocallyFreeSheaf X) :
    pullbackTransport f ha ha (𝟙 ((pullback a).obj E)) = 𝟙 ((pullback a').obj E) := by
  apply ObjectProperty.hom_ext
  have e : Descent.modulesPullHom (𝟙 ((Scheme.Modules.pullback a).obj E.obj))
      f a' a' ha ha = 𝟙 _ := by
    rw [Descent.modulesPullHom_eq_pullHom]
    exact Pseudofunctor.pullHom_id_self (F := Descent.modulesPseudofunctor) (M := E.obj)
      a f a' ha
  simp [pullbackTransport, e]

/-- Transport preserves composition of morphisms. -/
@[simp]
lemma pullbackTransport_comp {a : U ⟶ X} {b : U ⟶ Y} {c : U ⟶ Z}
    {a' : U' ⟶ X} {b' : U' ⟶ Y} {c' : U' ⟶ Z}
    (f : U' ⟶ U) (ha : f ≫ a = a') (hb : f ≫ b = b') (hc : f ≫ c = c')
    {E : FiniteLocallyFreeSheaf X} {F : FiniteLocallyFreeSheaf Y} {G : FiniteLocallyFreeSheaf Z}
    (φ : (pullback a).obj E ⟶ (pullback b).obj F)
    (ψ : (pullback b).obj F ⟶ (pullback c).obj G) :
    pullbackTransport f ha hb φ ≫ pullbackTransport f hb hc ψ =
      pullbackTransport f ha hc (φ ≫ ψ) := by
  apply ObjectProperty.hom_ext
  let φ₀ := eqToHom (pullback_obj_obj a E).symm ≫ φ.hom ≫ eqToHom (pullback_obj_obj b F)
  let ψ₀ := eqToHom (pullback_obj_obj b F).symm ≫ ψ.hom ≫ eqToHom (pullback_obj_obj c G)
  have e : Descent.modulesPullHom (φ₀ ≫ ψ₀) f a' c' ha hc =
      Descent.modulesPullHom φ₀ f a' b' ha hb ≫ Descent.modulesPullHom ψ₀ f b' c' hb hc := by
    rw [Descent.modulesPullHom_eq_pullHom, Descent.modulesPullHom_eq_pullHom,
      Descent.modulesPullHom_eq_pullHom]
    exact Pseudofunctor.pullHom_comp (F := Descent.modulesPseudofunctor)
        (M₁ := E.obj) (M₂ := F.obj) (M₃ := G.obj) φ₀ ψ₀ f a' b' c' ha hb hc
  simp [φ₀, ψ₀, Category.assoc] at e
  simp [pullbackTransport, Category.assoc, e]

/-- Transport depends only on the underlying morphism `f`, not on its presentation or the
equality proofs. -/
lemma pullbackTransport_congr {a : U ⟶ X} {b : U ⟶ Y}
    {a' : U' ⟶ X} {b' : U' ⟶ Y}
    {f₁ f₂ : U' ⟶ U} (hf : f₁ = f₂)
    (ha₁ : f₁ ≫ a = a') (hb₁ : f₁ ≫ b = b') (ha₂ : f₂ ≫ a = a') (hb₂ : f₂ ≫ b = b')
    {E : FiniteLocallyFreeSheaf X} {F : FiniteLocallyFreeSheaf Y}
    (φ : (pullback a).obj E ⟶ (pullback b).obj F) :
    pullbackTransport f₁ ha₁ hb₁ φ = pullbackTransport f₂ ha₂ hb₂ φ := by
  subst hf
  rfl

/-- Transporting along the identity morphism leaves a morphism unchanged. -/
@[simp]
lemma pullbackTransport_id_map {a : U ⟶ X} {b : U ⟶ Y}
    {E : FiniteLocallyFreeSheaf X} {F : FiniteLocallyFreeSheaf Y}
    (φ : (pullback a).obj E ⟶ (pullback b).obj F) :
    pullbackTransport (𝟙 U) (Category.id_comp a) (Category.id_comp b) φ = φ := by
  apply ObjectProperty.hom_ext
  let φ₀ := eqToHom (pullback_obj_obj a E).symm ≫ φ.hom ≫ eqToHom (pullback_obj_obj b F)
  have e := pullHom_id (F := Descent.modulesPseudofunctor) (f₁ := a) (f₂ := b)
    (M₁ := E.obj) (M₂ := F.obj) φ₀
  simp only [pullbackTransport, ObjectProperty.homMk_hom, Descent.modulesPullHom_eq_pullHom]
  rw [e]
  simp [φ₀]

/-- Transport along a composite equals successive transport. -/
@[simp]
lemma pullbackTransport_comp_map {a : U ⟶ X} {b : U ⟶ Y}
    {a' : U' ⟶ X} {b' : U' ⟶ Y}
    {a'' : U'' ⟶ X} {b'' : U'' ⟶ Y}
    (g : U'' ⟶ U') (f : U' ⟶ U)
    (ha : f ≫ a = a') (hb : f ≫ b = b') (ha' : g ≫ a' = a'') (hb' : g ≫ b' = b'')
    {E : FiniteLocallyFreeSheaf X} {F : FiniteLocallyFreeSheaf Y}
    (φ : (pullback a).obj E ⟶ (pullback b).obj F) :
    pullbackTransport g ha' hb' (pullbackTransport f ha hb φ) =
      pullbackTransport (g ≫ f) (by rw [Category.assoc, ha, ha'])
        (by rw [Category.assoc, hb, hb']) φ := by
  apply ObjectProperty.hom_ext
  let φ₀ := eqToHom (pullback_obj_obj a E).symm ≫ φ.hom ≫ eqToHom (pullback_obj_obj b F)
  have e : Descent.modulesPullHom (Descent.modulesPullHom φ₀ f a' b' ha hb)
      g a'' b'' ha' hb' = Descent.modulesPullHom φ₀ (g ≫ f) a'' b''
        (by rw [Category.assoc, ha, ha']) (by rw [Category.assoc, hb, hb']) := by
    rw [Descent.modulesPullHom_eq_pullHom, Descent.modulesPullHom_eq_pullHom,
      Descent.modulesPullHom_eq_pullHom]
    exact pullHom_pullHom (F := Descent.modulesPseudofunctor)
      (M₁ := E.obj) (M₂ := F.obj) φ₀ f a' b' g a'' b'' ha hb ha' hb'
  simp only [pullbackTransport, ObjectProperty.homMk_hom, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [e]

/-- Transport an isomorphism `a^* E ≅ b^* F` along `f : U' ⟶ U` with `f ≫ a = a'` and
`f ≫ b = b'`. -/
def pullbackTransportIso {a : U ⟶ X} {b : U ⟶ Y}
    {a' : U' ⟶ X} {b' : U' ⟶ Y}
    (f : U' ⟶ U) (ha : f ≫ a = a') (hb : f ≫ b = b')
    {E : FiniteLocallyFreeSheaf X} {F : FiniteLocallyFreeSheaf Y}
    (φ : (pullback a).obj E ≅ (pullback b).obj F) :
    (pullback a').obj E ≅ (pullback b').obj F where
  hom := pullbackTransport f ha hb φ.hom
  inv := pullbackTransport f hb ha φ.inv
  hom_inv_id := by rw [pullbackTransport_comp, φ.hom_inv_id, pullbackTransport_id]
  inv_hom_id := by rw [pullbackTransport_comp, φ.inv_hom_id, pullbackTransport_id]

@[simp]
lemma pullbackTransportIso_hom {a : U ⟶ X} {b : U ⟶ Y}
    {a' : U' ⟶ X} {b' : U' ⟶ Y}
    (f : U' ⟶ U) (ha : f ≫ a = a') (hb : f ≫ b = b')
    {E : FiniteLocallyFreeSheaf X} {F : FiniteLocallyFreeSheaf Y}
    (φ : (pullback a).obj E ≅ (pullback b).obj F) :
    (pullbackTransportIso f ha hb φ).hom = pullbackTransport f ha hb φ.hom := (rfl)

@[simp]
lemma pullbackTransportIso_inv {a : U ⟶ X} {b : U ⟶ Y}
    {a' : U' ⟶ X} {b' : U' ⟶ Y}
    (f : U' ⟶ U) (ha : f ≫ a = a') (hb : f ≫ b = b')
    {E : FiniteLocallyFreeSheaf X} {F : FiniteLocallyFreeSheaf Y}
    (φ : (pullback a).obj E ≅ (pullback b).obj F) :
    (pullbackTransportIso f ha hb φ).inv = pullbackTransport f hb ha φ.inv := (rfl)

end Transport

end

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
