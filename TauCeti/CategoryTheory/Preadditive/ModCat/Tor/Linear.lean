/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Linear
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.Abelian.LeftDerived.Balance
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Projective

/-!
# Scalar-linear Tor over a linear preadditive category

For an essentially small `R`-linear preadditive category `C`, `TauCeti.ModCat.linearTor R n`
is the degree-`n` left derived functor of the scalar-linear coend tensor product
`TauCeti.ModCat.linearTensor R`, taking values in `ModuleCat R`.

Forgetting the `R`-module structure recovers `TauCeti.ModCat.tor n` naturally in both module
variables (`TauCeti.ModCat.linearTorForgetIso`). As for `ModCat.tor`, deriving in the right
module instead yields a naturally isomorphic bifunctor
(`TauCeti.ModCat.linearTorIsoLinearTorRightFlip`), so `linearTor` can be computed from any
projective resolution of the right module (`TauCeti.ModCat.linearTorIsoHomologyRight`).

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §§6, 10–11.
* C. A. Weibel, *An Introduction to Homological Algebra*, Theorem 2.7.2 (balance of `Tor`).
-/

public section

noncomputable section

open CategoryTheory Category Limits

universe u v w

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]
variable (R : Type*) [Ring R] [Linear R C]

private lemma exact_of_map_forget₂ {S : ShortComplex (ModuleCat.{w} R)}
    (h : (S.map (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})).Exact) : S.Exact := by
  rw [ShortComplex.moduleCat_exact_iff]
  rw [ShortComplex.ab_exact_iff] at h
  exact h

/-- Tensoring over an `R`-linear category with a projective right module preserves homology. -/
instance preservesHomology_linearTensor_obj_of_projective (G : ModCat.{w} Cᵒᵖ) [Projective G] :
    ((linearTensor (C := C) R).obj G).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  apply exact_of_map_forget₂ R
  have he : ((linearTensor (C := C) R).obj G) ⋙
      forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w} ≅ tensor.obj G :=
    (linearTensorForgetIso R).app G
  exact ShortComplex.exact_of_iso (S.mapNatIso he).symm (hS.map (tensor.obj G))

/-- Tensoring over an `R`-linear category with a projective left module preserves homology. -/
instance preservesHomology_linearTensor_flip_obj_of_projective (F : ModCat.{w} C) [Projective F] :
    ((linearTensor (C := C) R).flip.obj F).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  apply exact_of_map_forget₂ R
  have he : ((linearTensor (C := C) R).flip.obj F) ⋙
      forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w} ≅ tensor.flip.obj F :=
    NatIso.ofComponents (fun G ↦ ((linearTensorForgetIso R).app G).app F)
      (fun {G G'} g ↦ by
        have h := NatTrans.congr_app ((linearTensorForgetIso R).hom.naturality g) F
        simpa using h)
  exact ShortComplex.exact_of_iso (S.mapNatIso he).symm (hS.map (tensor.flip.obj F))

private def leftDerivedLeft {A₁ A₂ D : Type*} [Category* A₁] [Category* A₂] [Category* D]
    [Abelian A₂] [Abelian D] [EnoughProjectives A₂]
    (B : A₁ ⥤ A₂ ⥤ D) [∀ X, (B.obj X).Additive] (n : ℕ) : A₁ ⥤ A₂ ⥤ D where
  obj X := (B.obj X).leftDerived n
  map f := NatTrans.leftDerived (B.map f) n

private instance {A₁ A₂ D : Type*} [Category* A₁] [Category* A₂] [Category* D]
    [Abelian A₁] [Abelian A₂] [Abelian D] [EnoughProjectives A₂]
    (B : A₁ ⥤ A₂ ⥤ D) [B.Additive] [∀ X, (B.obj X).Additive] (n : ℕ) :
    (leftDerivedLeft B n).Additive where
  map_add {X Y} f g := by
    apply NatTrans.ext
    funext Z
    exact NatTrans.congr_app
      (by rw [Functor.map_add, NatTrans.leftDerived_add] :
        NatTrans.leftDerived (B.map (f + g)) n =
          NatTrans.leftDerived (B.map f) n + NatTrans.leftDerived (B.map g) n) Z

private def leftDerivedBalanceNatIso {A₁ A₂ D : Type*} [Category* A₁] [Category* A₂] [Category* D]
    [Abelian A₁] [Abelian A₂] [Abelian D] [EnoughProjectives A₁] [EnoughProjectives A₂]
    (B : A₁ ⥤ A₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ Y, (B.flip.obj Y).Additive]
    (h₁ : ∀ Y [Projective Y], (B.flip.obj Y).PreservesHomology)
    (h₂ : ∀ X [Projective X], (B.obj X).PreservesHomology) (n : ℕ) :
    leftDerivedLeft B n ≅ (leftDerivedLeft B.flip n).flip := by
  let e (X : A₁) (Y : A₂) :
      ((leftDerivedLeft B n).obj X).obj Y ≅ ((leftDerivedLeft B.flip n).obj Y).obj X :=
    ProjectiveResolution.leftDerivedBalanceIso B
      (projectiveResolution X) (projectiveResolution Y) n h₁ h₂
  refine NatIso.ofComponents (fun X ↦ NatIso.ofComponents (e X) ?_) ?_
  · intro Y Y' g
    have h := ProjectiveResolution.leftDerivedBalanceIso_hom_naturality B
      (projectiveResolution X) (projectiveResolution Y) n h₁ h₂
      (projectiveResolution X) (projectiveResolution Y') (𝟙 X) g
    rw [B.map_id, NatTrans.leftDerived_id, NatTrans.id_app, id_comp,
      ((B.flip.obj Y').leftDerived n).map_id, comp_id] at h
    exact h
  · intro X X' f
    apply NatTrans.ext
    funext Y
    have h := ProjectiveResolution.leftDerivedBalanceIso_hom_naturality B
      (projectiveResolution X) (projectiveResolution Y) n h₁ h₂
      (projectiveResolution X') (projectiveResolution Y) f (𝟙 Y)
    rw [((B.obj X').leftDerived n).map_id, id_comp, B.flip.map_id, NatTrans.leftDerived_id,
      NatTrans.id_app, id_comp] at h
    exact h

private def isoHomologyRightOfBalance {A₁ A₂ D : Type*}
    [Category* A₁] [Category* A₂] [Category* D]
    [Abelian A₁] [Abelian D] [EnoughProjectives A₁]
    (B : A₁ ⥤ A₂ ⥤ D) [∀ Y, (B.flip.obj Y).Additive]
    {L : A₁ ⥤ A₂ ⥤ D} {n : ℕ} (e : L ≅ (leftDerivedLeft B.flip n).flip)
    {X : A₁} (P : ProjectiveResolution X) (Y : A₂) :
    (L.obj X).obj Y ≅
      (((B.flip.obj Y).mapHomologicalComplex (.down ℕ)).obj P.complex).homology n :=
  (e.app X).app Y ≪≫ P.isoLeftDerivedObj (B.flip.obj Y) n

private lemma isoHomologyRightOfBalance_hom_naturality_left {A₁ A₂ D : Type*}
    [Category* A₁] [Category* A₂] [Category* D]
    [Abelian A₁] [Abelian D] [EnoughProjectives A₁]
    (B : A₁ ⥤ A₂ ⥤ D) [∀ Y, (B.flip.obj Y).Additive]
    {L : A₁ ⥤ A₂ ⥤ D} {n : ℕ} (e : L ≅ (leftDerivedLeft B.flip n).flip)
    {X : A₁} (P : ProjectiveResolution X) {Y Y' : A₂} (f : Y ⟶ Y') :
    (L.obj X).map f ≫ (isoHomologyRightOfBalance B e P Y').hom =
      (isoHomologyRightOfBalance B e P Y).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (B.flip.map f) _).app P.complex) n := by
  let eX := (e.app X).hom
  let i := P.isoLeftDerivedObj (B.flip.obj Y) n
  let i' := P.isoLeftDerivedObj (B.flip.obj Y') n
  calc
    _ = (L.obj X).map f ≫ eX.app Y' ≫ i'.hom := rfl
    _ = eX.app Y ≫ ((leftDerivedLeft B.flip n).flip.obj X).map f ≫ i'.hom :=
      eX.naturality_assoc f i'.hom
    _ = eX.app Y ≫ i.hom ≫ _ :=
      congrArg (eX.app Y ≫ ·) (P.leftDerived_app_comp_isoLeftDerivedObj_hom (B.flip.map f) n)
    _ = _ := (assoc _ _ _).symm

private lemma isoHomologyRightOfBalance_hom_naturality_right {A₁ A₂ D : Type*}
    [Category* A₁] [Category* A₂] [Category* D]
    [Abelian A₁] [Abelian D] [EnoughProjectives A₁]
    (B : A₁ ⥤ A₂ ⥤ D) [∀ Y, (B.flip.obj Y).Additive]
    {L : A₁ ⥤ A₂ ⥤ D} {n : ℕ} (e : L ≅ (leftDerivedLeft B.flip n).flip)
    {X X' : A₁} (g : X ⟶ X') (P : ProjectiveResolution X) (P' : ProjectiveResolution X')
    (φ : P.complex ⟶ P'.complex) (hφ : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g) (Y : A₂) :
    (L.map g).app Y ≫ (isoHomologyRightOfBalance B e P' Y).hom =
      (isoHomologyRightOfBalance B e P Y).hom ≫ HomologicalComplex.homologyMap
        (((B.flip.obj Y).mapHomologicalComplex _).map φ) n := by
  let i := P.isoLeftDerivedObj (B.flip.obj Y) n
  let i' := P'.isoLeftDerivedObj (B.flip.obj Y) n
  have h := NatTrans.congr_app (e.hom.naturality g) Y
  simp only [NatTrans.comp_app] at h
  calc
    _ = (L.map g).app Y ≫ (e.hom.app X').app Y ≫ i'.hom := rfl
    _ = (e.hom.app X).app Y ≫ ((leftDerivedLeft B.flip n).flip.map g).app Y ≫ i'.hom :=
      (reassoc_of% h) i'.hom
    _ = (e.hom.app X).app Y ≫ i.hom ≫ _ :=
      congrArg ((e.hom.app X).app Y ≫ ·)
        (ProjectiveResolution.isoLeftDerivedObj_hom_naturality g P P' φ hφ (B.flip.obj Y) n)
    _ = _ := (assoc _ _ _).symm

/-- The `R`-linear Tor bifunctor `Mod Cᵒᵖ ⥤ Mod C ⥤ ModuleCat R`, obtained by deriving the
scalar-linear coend tensor product in the left module. Its slices reduce to the corresponding left
derived functors, so their morphisms can be used directly with the projective resolution API. -/
@[expose]
def linearTor (n : ℕ) : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R where
  obj G := ((linearTensor R).obj G).leftDerived n
  map g := NatTrans.leftDerived ((linearTensor R).map g) n

/-- On a fixed right module, `linearTor` is the left derived functor of `linearTensor.obj G`. -/
@[simp]
theorem linearTor_obj (n : ℕ) (G : ModCat.{w} Cᵒᵖ) :
    (linearTor (C := C) R n).obj G = ((linearTensor R).obj G).leftDerived n :=
  (rfl)

/-- A map of right modules acts on `linearTor` by the left derived natural transformation. -/
@[simp]
theorem linearTor_map (n : ℕ) {G G' : ModCat.{w} Cᵒᵖ} (g : G ⟶ G') :
    (linearTor (C := C) R n).map g = NatTrans.leftDerived ((linearTensor R).map g) n :=
  (rfl)

/-- For a fixed right module, `linearTor` is additive in the left module. -/
instance (n : ℕ) (G : ModCat.{w} Cᵒᵖ) : ((linearTor (C := C) R n).obj G).Additive :=
  inferInstanceAs (((linearTensor R).obj G).leftDerived n).Additive

/-- `linearTor` is additive in the right module. -/
instance (n : ℕ) : (linearTor (C := C) R n).Additive :=
  inferInstanceAs (leftDerivedLeft (linearTensor (C := C) R) n).Additive

private lemma map_homologyMap_comp_mapHomologyIso_inv {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] (F : A ⥤ B) [F.Additive] [F.PreservesHomology]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex A c} (φ : K ⟶ L) (n : ι) :
    F.map (HomologicalComplex.homologyMap φ n) ≫ ((L.sc n).mapHomologyIso F).inv =
      ((K.sc n).mapHomologyIso F).inv ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex c).map φ) n :=
  ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor A c n).map φ) F

private def leftDerivedCompObjIso {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D] [EnoughProjectives A]
    {F : A ⥤ B} {G : A ⥤ D} {U : B ⥤ D} [F.Additive] [G.Additive] [U.Additive]
    [U.PreservesHomology] (e : F ⋙ U ≅ G) (n : ℕ) (X : A) :
    U.obj ((F.leftDerived n).obj X) ≅ (G.leftDerived n).obj X :=
  let P := projectiveResolution X
  U.mapIso (P.isoLeftDerivedObj F n) ≪≫
    ((((F.mapHomologicalComplex (.down ℕ)).obj P.complex).sc n).mapHomologyIso U).symm ≪≫
    HomologicalComplex.homologyMapIso
      ((Functor.mapHomologicalComplexCompIso e (.down ℕ)).app P.complex) n ≪≫
    (P.isoLeftDerivedObj G n).symm

private def leftDerivedCompIso {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D] [EnoughProjectives A]
    {F : A ⥤ B} {G : A ⥤ D} {U : B ⥤ D} [F.Additive] [G.Additive] [U.Additive]
    [U.PreservesHomology] (e : F ⋙ U ≅ G) (n : ℕ) :
    F.leftDerived n ⋙ U ≅ G.leftDerived n :=
  NatIso.ofComponents (leftDerivedCompObjIso e n) fun {X X'} f ↦ by
    let P := projectiveResolution X
    let P' := projectiveResolution X'
    let φ := ProjectiveResolution.lift f P P'
    have hφ : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ f := ProjectiveResolution.lift_commutes_zero f P P'
    let α := Functor.mapHomologicalComplexCompIso e (.down ℕ)
    have h1 := map_homologyMap_comp_mapHomologyIso_inv U ((F.mapHomologicalComplex _).map φ) n
    have h3 : HomologicalComplex.homologyMap
        ((U.mapHomologicalComplex _).map ((F.mapHomologicalComplex _).map φ)) n ≫
          HomologicalComplex.homologyMap ((α.app P'.complex).hom) n =
        HomologicalComplex.homologyMap ((α.app P.complex).hom) n ≫
          HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map φ) n := by
      rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
      exact congrArg (HomologicalComplex.homologyMap · n) (α.hom.naturality φ)
    have h4 : HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map φ) n ≫
          (P'.isoLeftDerivedObj G n).inv =
        (P.isoLeftDerivedObj G n).inv ≫ (G.leftDerived n).map f := by
      rw [← cancel_epi (P.isoLeftDerivedObj G n).hom, Iso.hom_inv_id_assoc,
        ← cancel_mono (P'.isoLeftDerivedObj G n).hom, assoc, assoc, Iso.inv_hom_id, comp_id]
      exact (ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P P' φ hφ G n).symm
    dsimp only [leftDerivedCompObjIso, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom,
      Iso.symm_hom]
    rw [← assoc, ← U.map_comp,
      ProjectiveResolution.isoLeftDerivedObj_hom_naturality f P P' φ hφ F n,
      Functor.comp_map, HomologicalComplex.homologyFunctor_map,
      U.map_comp, assoc, reassoc_of% h1, HomologicalComplex.homologyMapIso_hom,
      HomologicalComplex.homologyMapIso_hom, reassoc_of% h3, h4, assoc, assoc, assoc]

private lemma leftDerivedCompIso_naturality {A B D : Type*} [Category* A] [Category* B]
    [Category* D] [Abelian A] [Abelian B] [Abelian D] [EnoughProjectives A]
    {F₁ F₂ : A ⥤ B} {G₁ G₂ : A ⥤ D} {U : B ⥤ D} [F₁.Additive] [F₂.Additive]
    [G₁.Additive] [G₂.Additive] [U.Additive] [U.PreservesHomology]
    (e₁ : F₁ ⋙ U ≅ G₁) (e₂ : F₂ ⋙ U ≅ G₂) (τ : F₁ ⟶ F₂) (σ : G₁ ⟶ G₂)
    (h : Functor.whiskerRight τ U ≫ e₂.hom = e₁.hom ≫ σ) (n : ℕ) (X : A) :
    U.map ((NatTrans.leftDerived τ n).app X) ≫ (leftDerivedCompIso e₂ n).hom.app X =
      (leftDerivedCompIso e₁ n).hom.app X ≫ (NatTrans.leftDerived σ n).app X := by
  let P := projectiveResolution X
  let α₁ := Functor.mapHomologicalComplexCompIso e₁ (.down ℕ)
  let α₂ := Functor.mapHomologicalComplexCompIso e₂ (.down ℕ)
  have h1 := map_homologyMap_comp_mapHomologyIso_inv U
    ((NatTrans.mapHomologicalComplex τ _).app P.complex) n
  have hnat : (U.mapHomologicalComplex _).map ((NatTrans.mapHomologicalComplex τ _).app P.complex) ≫
        (α₂.app P.complex).hom =
      (α₁.app P.complex).hom ≫ (NatTrans.mapHomologicalComplex σ _).app P.complex := by
    ext i
    simpa [α₁, α₂] using NatTrans.congr_app h (P.complex.X i)
  have h3 : HomologicalComplex.homologyMap
      ((U.mapHomologicalComplex _).map ((NatTrans.mapHomologicalComplex τ _).app P.complex)) n ≫
        HomologicalComplex.homologyMap ((α₂.app P.complex).hom) n =
      HomologicalComplex.homologyMap ((α₁.app P.complex).hom) n ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex σ _).app P.complex) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hnat]
  have h4 : HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex σ _).app P.complex) n ≫
        (P.isoLeftDerivedObj G₂ n).inv =
      (P.isoLeftDerivedObj G₁ n).inv ≫ (NatTrans.leftDerived σ n).app X := by
    rw [← cancel_epi (P.isoLeftDerivedObj G₁ n).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono (P.isoLeftDerivedObj G₂ n).hom, assoc, assoc, Iso.inv_hom_id, comp_id]
    exact (P.leftDerived_app_comp_isoLeftDerivedObj_hom σ n).symm
  dsimp only [leftDerivedCompIso, leftDerivedCompObjIso, NatIso.ofComponents_hom_app,
    Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← assoc, ← U.map_comp, P.leftDerived_app_comp_isoLeftDerivedObj_hom τ n,
    U.map_comp, assoc, reassoc_of% h1, HomologicalComplex.homologyMapIso_hom,
    HomologicalComplex.homologyMapIso_hom, reassoc_of% h3, h4, assoc, assoc, assoc]

/-- Forgetting the scalar action on `linearTor` recovers `ModCat.tor` naturally in both modules. -/
def linearTorForgetIso (n : ℕ) :
    linearTor (C := C) R n ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) ≅
      tor (C := C) n :=
  NatIso.ofComponents (fun G ↦ leftDerivedCompIso ((linearTensorForgetIso R).app G) n)
    fun {G G'} g ↦ by
      apply NatTrans.ext
      funext F
      simp only [Functor.comp_map, NatTrans.comp_app, linearTor_map, tor_map]
      exact leftDerivedCompIso_naturality ((linearTensorForgetIso R).app G)
        ((linearTensorForgetIso R).app G') ((linearTensor R).map g) (tensor.map g)
        ((linearTensorForgetIso R).hom.naturality g) n F

/-- The scalar-linear tensor product derived in the right module. Its slices reduce to the
corresponding left derived functors, so their morphisms can be used directly with the projective
resolution API. -/
@[expose]
def linearTorRight (n : ℕ) : ModCat.{w} C ⥤ ModCat.{w} Cᵒᵖ ⥤ ModuleCat.{w} R where
  obj F := ((linearTensor R).flip.obj F).leftDerived n
  map f := NatTrans.leftDerived ((linearTensor R).flip.map f) n

@[simp]
theorem linearTorRight_obj (n : ℕ) (F : ModCat.{w} C) :
    (linearTorRight (C := C) R n).obj F = ((linearTensor R).flip.obj F).leftDerived n :=
  (rfl)

@[simp]
theorem linearTorRight_map (n : ℕ) {F F' : ModCat.{w} C} (f : F ⟶ F') :
    (linearTorRight (C := C) R n).map f = NatTrans.leftDerived ((linearTensor R).flip.map f) n :=
  (rfl)

/-- For a fixed left module, the right-derived `linearTor` functor is additive in the right
module. -/
instance (n : ℕ) (F : ModCat.{w} C) : ((linearTorRight (C := C) R n).obj F).Additive :=
  inferInstanceAs (((linearTensor R).flip.obj F).leftDerived n).Additive

/-- The right-derived `linearTor` bifunctor is additive in the left module. -/
instance (n : ℕ) : (linearTorRight (C := C) R n).Additive := by
  have := (linearTensor (C := C) R).flip.additive_of_flip_obj
  exact inferInstanceAs (leftDerivedLeft (linearTensor (C := C) R).flip n).Additive

private theorem linearTor_eq_leftDerivedLeft (n : ℕ) :
    linearTor (C := C) R n = leftDerivedLeft (linearTensor (C := C) R) n :=
  rfl

private theorem linearTorRight_eq_leftDerivedLeft (n : ℕ) :
    linearTorRight (C := C) R n = leftDerivedLeft (linearTensor (C := C) R).flip n :=
  rfl

private def linearTorBalanceLeftDerivedIso (n : ℕ) :
    linearTor (C := C) R n ≅ (leftDerivedLeft (linearTensor (C := C) R).flip n).flip :=
  eqToIso (linearTor_eq_leftDerivedLeft R n) ≪≫
    leftDerivedBalanceNatIso (linearTensor (C := C) R)
      (fun F _ ↦ preservesHomology_linearTensor_flip_obj_of_projective R F)
      (fun G _ ↦ preservesHomology_linearTensor_obj_of_projective R G) n

/-- The two partial derived functors of `linearTensor` agree naturally in both modules. -/
def linearTorIsoLinearTorRightFlip (n : ℕ) :
    linearTor (C := C) R n ≅ (linearTorRight (C := C) R n).flip :=
  linearTorBalanceLeftDerivedIso R n ≪≫
    eqToIso (congrArg Functor.flip (linearTorRight_eq_leftDerivedLeft R n).symm)

/-- Compute `linearTor` using any projective resolution of the right module. -/
def linearTorIsoHomologyRight {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G) (F : ModCat.{w} C)
    (n : ℕ) :
    ((linearTor (C := C) R n).obj G).obj F ≅
      ((((linearTensor (C := C) R).flip.obj F).mapHomologicalComplex
        (.down ℕ)).obj P.complex).homology n :=
  isoHomologyRightOfBalance (linearTensor (C := C) R) (linearTorBalanceLeftDerivedIso R n) P F

/-- A morphism of left modules acts on the right-resolution computation of `linearTor` by the
induced map on homology of the tensor complexes. -/
@[reassoc]
theorem linearTorIsoHomologyRight_hom_naturality_left {G : ModCat.{w} Cᵒᵖ}
    (P : ProjectiveResolution G) {F F' : ModCat.{w} C} (f : F ⟶ F') (n : ℕ) :
    ((linearTor (C := C) R n).obj G).map f ≫ (linearTorIsoHomologyRight R P F' n).hom =
      (linearTorIsoHomologyRight R P F n).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex ((linearTensor (C := C) R).flip.map f) (.down ℕ)).app
          P.complex) n :=
  isoHomologyRightOfBalance_hom_naturality_left (linearTensor (C := C) R)
    (linearTorBalanceLeftDerivedIso R n) P f

/-- A morphism of right modules acts on the right-resolution computation of `linearTor` by the
induced map on homology for any lift to a map of projective resolutions. -/
@[reassoc]
theorem linearTorIsoHomologyRight_hom_naturality_right {G G' : ModCat.{w} Cᵒᵖ} (g : G ⟶ G')
    (P : ProjectiveResolution G) (P' : ProjectiveResolution G') (φ : P.complex ⟶ P'.complex)
    (hφ : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g) (F : ModCat.{w} C) (n : ℕ) :
    ((linearTor (C := C) R n).map g).app F ≫ (linearTorIsoHomologyRight R P' F n).hom =
      (linearTorIsoHomologyRight R P F n).hom ≫ HomologicalComplex.homologyMap
        ((((linearTensor (C := C) R).flip.obj F).mapHomologicalComplex (.down ℕ)).map φ) n :=
  isoHomologyRightOfBalance_hom_naturality_right (linearTensor (C := C) R)
    (linearTorBalanceLeftDerivedIso R n) g P P' φ hφ F

end TauCeti.ModCat
