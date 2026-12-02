/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Linear.Yoneda
public import TauCeti.CategoryTheory.Preadditive.ModCat.Dual
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Linear

import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.Abelian.Projective.Ext
import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Dual

/-!
# Bifunctorial Tor–Ext duality for modules over a linear category

For an essentially small `R`-linear preadditive category `C` (with `R` commutative) and an
injective `R`-module `E`, applying `Hom_R(-, E)` to `TauCeti.ModCat.linearTor R n` yields a
bifunctor naturally isomorphic to `Extⁿ(-, (-)^E)` where `(-)^E = TauCeti.ModCat.dual R E` is
the pointwise scalar dual (`TauCeti.ModCat.torExtDualityNatIso`).

The construction computes `linearTor` from a projective resolution `P` of the right module `G`
via `TauCeti.ModCat.linearTorIsoHomologyRight`, commutes the exact functor `Hom_R(-, E)` with
homology, identifies `Hom_R(P ⊗_C F, E)` with `Hom(P, F^E)` via the `R`-linear tensor–dual
adjunction (`TauCeti.ModCat.linearTensorDualHomEquiv`), and evaluates `Ext` from the resulting
cochain complex using `CategoryTheory.ProjectiveResolution.homologyLinearYonedaEquiv`.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press (1956),
  Ch. VI, §5, Proposition 5.1, p. 120.
* J. Lambek, *A module is flat if and only if its character module is injective*,
  Canad. Math. Bull. 7 (1964), 237–243, p. 241.
-/

public section

noncomputable section

open CategoryTheory Category Limits Opposite
open scoped TauCeti.ModCat

universe u v w

namespace TauCeti.ModCat

section AbstractComplexOp

private lemma map_homologyMap_comp_mapHomologyIso_inv' {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] (H : A ⥤ B) [H.Additive] [H.PreservesHomology]
    {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex A c} (φ : K ⟶ L) (n : ι) :
    H.map (HomologicalComplex.homologyMap φ n) ≫ ((L.sc n).mapHomologyIso H).inv =
      ((K.sc n).mapHomologyIso H).inv ≫
        HomologicalComplex.homologyMap ((H.mapHomologicalComplex c).map φ) n :=
  ShortComplex.mapHomologyIso_inv_naturality
    ((HomologicalComplex.shortComplexFunctor A c n).map φ) H

private def opMapHomologicalComplexIso {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Preadditive A] [Preadditive B] [Preadditive D]
    {M : A ⥤ B} {H : Bᵒᵖ ⥤ D} {L : Aᵒᵖ ⥤ D}
    [M.PreservesZeroMorphisms] [H.PreservesZeroMorphisms] [L.PreservesZeroMorphisms]
    (e : M.op ⋙ H ≅ L) {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex A c) :
    (H.mapHomologicalComplex c.symm).obj ((M.mapHomologicalComplex c).obj K).op ≅
      (L.mapHomologicalComplex c.symm).obj K.op :=
  HomologicalComplex.Hom.isoOfComponents (fun i ↦ e.app (op (K.X i))) fun i j _ ↦ by
    simpa only [Functor.mapHomologicalComplex_obj_d, HomologicalComplex.op_d, Functor.comp_map,
      Functor.op_map, Quiver.Hom.unop_op, Iso.app_hom] using (e.hom.naturality (K.d j i).op).symm

private def opHomologyCompIso {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D]
    {M : A ⥤ B} {H : Bᵒᵖ ⥤ D} {L : Aᵒᵖ ⥤ D}
    [M.PreservesZeroMorphisms] [H.Additive] [H.PreservesHomology] [L.PreservesZeroMorphisms]
    (e : M.op ⋙ H ≅ L) {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex A c) (n : ι) :
    H.obj (op (((M.mapHomologicalComplex c).obj K).homology n)) ≅
      ((L.mapHomologicalComplex c.symm).obj K.op).homology n :=
  let KM := (M.mapHomologicalComplex c).obj K
  H.mapIso (KM.homologyOp n).symm ≪≫
    ((KM.op.sc n).mapHomologyIso H).symm ≪≫
    HomologicalComplex.homologyMapIso (opMapHomologicalComplexIso e K) n

private lemma opHomologyCompIso_naturality_complex {A B D : Type*} [Category* A] [Category* B]
    [Category* D] [Abelian A] [Abelian B] [Abelian D]
    {M : A ⥤ B} {H : Bᵒᵖ ⥤ D} {L : Aᵒᵖ ⥤ D}
    [M.PreservesZeroMorphisms] [H.Additive] [H.PreservesHomology] [L.PreservesZeroMorphisms]
    (e : M.op ⋙ H ≅ L) {ι : Type*} {c : ComplexShape ι}
    {K K' : HomologicalComplex A c} (φ : K' ⟶ K) (n : ι) :
    H.map (HomologicalComplex.homologyMap ((M.mapHomologicalComplex c).map φ) n).op ≫
        (opHomologyCompIso e K' n).hom =
      (opHomologyCompIso e K n).hom ≫
        HomologicalComplex.homologyMap
          ((L.mapHomologicalComplex c.symm).map
            ((HomologicalComplex.opFunctor A c).map φ.op)) n := by
  let KM := (M.mapHomologicalComplex c).obj K
  let KM' := (M.mapHomologicalComplex c).obj K'
  let ψM := (M.mapHomologicalComplex c).map φ
  have h0 : (HomologicalComplex.homologyMap ψM n).op ≫ (KM'.homologyOp n).inv =
      (KM.homologyOp n).inv ≫
        HomologicalComplex.homologyMap ((HomologicalComplex.opFunctor B c).map ψM.op) n := by
    rw [← cancel_epi (KM.homologyOp n).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono (KM'.homologyOp n).hom, assoc, assoc, Iso.inv_hom_id, comp_id]
    exact (HomologicalComplex.homologyOp_hom_naturality ψM n).symm
  have h1 := map_homologyMap_comp_mapHomologyIso_inv' H
    ((HomologicalComplex.opFunctor B c).map ψM.op) n
  dsimp only [HomologicalComplex.opFunctor_obj] at h1
  have h2c : (H.mapHomologicalComplex c.symm).map ((HomologicalComplex.opFunctor B c).map ψM.op) ≫
        (opMapHomologicalComplexIso e K').hom =
      (opMapHomologicalComplexIso e K).hom ≫
        (L.mapHomologicalComplex c.symm).map ((HomologicalComplex.opFunctor A c).map φ.op) := by
    ext i
    simpa only [opMapHomologicalComplexIso, ψM, HomologicalComplex.comp_f,
      HomologicalComplex.Hom.isoOfComponents_hom_f, Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.opFunctor_map_f, Functor.comp_map, Functor.op_map, Quiver.Hom.unop_op,
      Iso.app_hom] using e.hom.naturality (φ.f i).op
  have h2 : HomologicalComplex.homologyMap
      ((H.mapHomologicalComplex c.symm).map ((HomologicalComplex.opFunctor B c).map ψM.op)) n ≫
        HomologicalComplex.homologyMap (opMapHomologicalComplexIso e K').hom n =
      HomologicalComplex.homologyMap (opMapHomologicalComplexIso e K).hom n ≫
        HomologicalComplex.homologyMap
          ((L.mapHomologicalComplex c.symm).map
            ((HomologicalComplex.opFunctor A c).map φ.op)) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, h2c]
  dsimp only [opHomologyCompIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← assoc, ← H.map_comp, h0, H.map_comp, assoc, reassoc_of% h1,
    HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMapIso_hom, h2, assoc, assoc]

private lemma opHomologyCompIso_naturality_functor {A B D : Type*} [Category* A] [Category* B]
    [Category* D] [Abelian A] [Abelian B] [Abelian D]
    {M₁ M₂ : A ⥤ B} {H : Bᵒᵖ ⥤ D} {L₁ L₂ : Aᵒᵖ ⥤ D}
    [M₁.PreservesZeroMorphisms] [M₂.PreservesZeroMorphisms] [H.Additive] [H.PreservesHomology]
    [L₁.PreservesZeroMorphisms] [L₂.PreservesZeroMorphisms]
    (e₁ : M₁.op ⋙ H ≅ L₁) (e₂ : M₂.op ⋙ H ≅ L₂) (τ : M₁ ⟶ M₂) (σ : L₂ ⟶ L₁)
    (h : Functor.whiskerRight (NatTrans.op τ) H ≫ e₁.hom = e₂.hom ≫ σ)
    {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex A c) (n : ι) :
    H.map (HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ c).app K) n).op ≫
        (opHomologyCompIso e₁ K n).hom =
      (opHomologyCompIso e₂ K n).hom ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex σ c.symm).app K.op) n := by
  let KM₁ := (M₁.mapHomologicalComplex c).obj K
  let KM₂ := (M₂.mapHomologicalComplex c).obj K
  let ψ := (NatTrans.mapHomologicalComplex τ c).app K
  have h0 : (HomologicalComplex.homologyMap ψ n).op ≫ (KM₁.homologyOp n).inv =
      (KM₂.homologyOp n).inv ≫
        HomologicalComplex.homologyMap ((HomologicalComplex.opFunctor B c).map ψ.op) n := by
    rw [← cancel_epi (KM₂.homologyOp n).hom, Iso.hom_inv_id_assoc,
      ← cancel_mono (KM₁.homologyOp n).hom, assoc, assoc, Iso.inv_hom_id, comp_id]
    exact (HomologicalComplex.homologyOp_hom_naturality ψ n).symm
  have h1 := map_homologyMap_comp_mapHomologyIso_inv' H
    ((HomologicalComplex.opFunctor B c).map ψ.op) n
  dsimp only [HomologicalComplex.opFunctor_obj] at h1
  have h2c : (H.mapHomologicalComplex c.symm).map ((HomologicalComplex.opFunctor B c).map ψ.op) ≫
        (opMapHomologicalComplexIso e₁ K).hom =
      (opMapHomologicalComplexIso e₂ K).hom ≫
        (NatTrans.mapHomologicalComplex σ c.symm).app K.op := by
    ext i
    simpa only [opMapHomologicalComplexIso, ψ, HomologicalComplex.comp_f,
      HomologicalComplex.Hom.isoOfComponents_hom_f, Functor.mapHomologicalComplex_map_f,
      HomologicalComplex.opFunctor_map_f, Quiver.Hom.unop_op,
      NatTrans.mapHomologicalComplex_app_f, HomologicalComplex.op_X,
      NatTrans.comp_app, Functor.whiskerRight_app, NatTrans.op_app, Iso.app_hom]
      using NatTrans.congr_app h (op (K.X i))
  have h2 : HomologicalComplex.homologyMap
      ((H.mapHomologicalComplex c.symm).map ((HomologicalComplex.opFunctor B c).map ψ.op)) n ≫
        HomologicalComplex.homologyMap (opMapHomologicalComplexIso e₁ K).hom n =
      HomologicalComplex.homologyMap (opMapHomologicalComplexIso e₂ K).hom n ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex σ c.symm).app K.op) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, h2c]
  dsimp only [opHomologyCompIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  rw [← assoc, ← H.map_comp, h0, H.map_comp, assoc, reassoc_of% h1,
    HomologicalComplex.homologyMapIso_hom, HomologicalComplex.homologyMapIso_hom, h2, assoc, assoc]

private instance preservesHomology_linearYoneda_comp_ulift {R : Type*} [CommRing R]
    (E : ModuleCat.{w} R) [Injective E] :
    ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙
      ModuleCat.uliftFunctor.{u, w} R).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hS ↦
    (hS.map ((linearYoneda R (ModuleCat.{w} R)).obj E)).map (ModuleCat.uliftFunctor.{u, w} R)

private def abstractDualityEquiv {R : Type*} [CommRing R] (E : ModuleCat.{w} R) [Injective E]
    {A : Type*} [Category.{max u w} A] [Abelian A] [Linear R A] [HasExt.{w} A]
    {G Y : A} (P : ProjectiveResolution G) (M : A ⥤ ModuleCat.{w} R) [M.Additive]
    (T_obj : ModuleCat.{w} R) (n : ℕ)
    (isoTor : T_obj ≅ ((M.mapHomologicalComplex (.down ℕ)).obj P.complex).homology n)
    (e : M.op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R A).obj Y) :
    (T_obj ⟶ E) ≃ₗ[R] Abelian.Ext.{w} G Y n :=
  let H := (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R
  let i1 : ULift.{u} (T_obj ⟶ E) ≃ₗ[R] (T_obj ⟶ E) := ULift.moduleEquiv
  let i2 := (H.mapIso isoTor.op).symm
  let i3 := opHomologyCompIso e P.complex n
  let i4 := P.homologyLinearYonedaEquiv (k := R) (Y := Y) n
  i1.symm ≪≫ₗ (i2 ≪≫ i3).toLinearEquiv ≪≫ₗ i4

private lemma abstractDualityEquiv_naturality_left {R : Type*} [CommRing R] (E : ModuleCat.{w} R)
    [Injective E] {A : Type*} [Category.{max u w} A] [Abelian A] [Linear R A] [HasExt.{w} A]
    {G Y₁ Y₂ : A} (P : ProjectiveResolution G)
    {M₁ M₂ : A ⥤ ModuleCat.{w} R} [M₁.Additive] [M₂.Additive]
    {T₁ T₂ : ModuleCat.{w} R} (n : ℕ)
    (iso₁ : T₁ ≅ ((M₁.mapHomologicalComplex (.down ℕ)).obj P.complex).homology n)
    (iso₂ : T₂ ≅ ((M₂.mapHomologicalComplex (.down ℕ)).obj P.complex).homology n)
    (e₁ : M₁.op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R A).obj Y₁)
    (e₂ : M₂.op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R A).obj Y₂)
    (τ : M₁ ⟶ M₂) (t : T₁ ⟶ T₂) (d : Y₂ ⟶ Y₁)
    (ht : t ≫ iso₂.hom = iso₁.hom ≫
      HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ (.down ℕ)).app P.complex) n)
    (he : Functor.whiskerRight (NatTrans.op τ)
        ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R) ≫ e₁.hom =
      e₂.hom ≫ (linearYoneda R A).map d)
    (h : T₂ ⟶ E) :
    abstractDualityEquiv E P M₁ T₁ n iso₁ e₁ (t ≫ h) =
      (abstractDualityEquiv E P M₂ T₂ n iso₂ e₂ h).comp (Abelian.Ext.mk₀ d) (add_zero n) := by
  let H := (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R
  have htorInv : iso₁.inv ≫ t =
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex τ (.down ℕ)).app P.complex) n ≫ iso₂.inv := by
    rw [← cancel_epi iso₁.hom, Iso.hom_inv_id_assoc, ← cancel_mono iso₂.hom, assoc, assoc,
      Iso.inv_hom_id, comp_id]
    exact ht
  have htor : H.map t.op ≫ H.map iso₁.inv.op = H.map iso₂.inv.op ≫
      H.map (HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex τ (.down ℕ)).app P.complex) n).op := by
    rw [← H.map_comp, ← H.map_comp, ← op_comp, ← op_comp, htorInv]
  have hop := opHomologyCompIso_naturality_functor e₁ e₂ τ ((linearYoneda R A).map d) he
    P.complex n
  have hcomp :=
    (assoc (H.map t.op) (H.map iso₁.inv.op) (opHomologyCompIso e₁ P.complex n).hom).symm.trans <|
      (congrArg (· ≫ (opHomologyCompIso e₁ P.complex n).hom) htor).trans <|
        (assoc _ _ _).trans <|
          (congrArg (H.map iso₂.inv.op ≫ ·) hop).trans (assoc _ _ _).symm
  have happ := ConcreteCategory.congr_hom hcomp (ULift.up h)
  have hstep := congrArg (P.homologyLinearYonedaEquiv (k := R) (Y := Y₁) n) happ
  have h1 : abstractDualityEquiv E P M₁ T₁ n iso₁ e₁ (t ≫ h) =
      P.homologyLinearYonedaEquiv (k := R) (Y := Y₁) n
        ((H.map t.op ≫ H.map iso₁.inv.op ≫ (opHomologyCompIso e₁ P.complex n).hom)
          (ULift.up h)) := rfl
  have h2 : abstractDualityEquiv E P M₂ T₂ n iso₂ e₂ h =
      P.homologyLinearYonedaEquiv (k := R) (Y := Y₂) n
        ((H.map iso₂.inv.op ≫ (opHomologyCompIso e₂ P.complex n).hom) (ULift.up h)) := rfl
  rw [h1, h2]
  exact hstep.trans (P.homologyLinearYonedaEquiv_naturality_right d n _)

private lemma abstractDualityEquiv_naturality_right {R : Type*} [CommRing R] (E : ModuleCat.{w} R)
    [Injective E] {A : Type*} [Category.{max u w} A] [Abelian A] [Linear R A] [HasExt.{w} A]
    {G G' Y : A} (g : G' ⟶ G) (P' : ProjectiveResolution G') (P : ProjectiveResolution G)
    (M : A ⥤ ModuleCat.{w} R) [M.Additive] {T' T : ModuleCat.{w} R} (n : ℕ)
    (iso' : T' ≅ ((M.mapHomologicalComplex (.down ℕ)).obj P'.complex).homology n)
    (iso : T ≅ ((M.mapHomologicalComplex (.down ℕ)).obj P.complex).homology n)
    (e : M.op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R A).obj Y)
    (t : T' ⟶ T) (φ : P'.complex ⟶ P.complex) (hφ : φ.f 0 ≫ P.π.f 0 = P'.π.f 0 ≫ g)
    (ht : t ≫ iso.hom =
      iso'.hom ≫ HomologicalComplex.homologyMap ((M.mapHomologicalComplex (.down ℕ)).map φ) n)
    (h : T ⟶ E) :
    abstractDualityEquiv E P' M T' n iso' e (t ≫ h) =
      (Abelian.Ext.mk₀ g).comp (abstractDualityEquiv E P M T n iso e h) (zero_add n) := by
  let H := (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R
  have htorInv : iso'.inv ≫ t =
      HomologicalComplex.homologyMap ((M.mapHomologicalComplex (.down ℕ)).map φ) n ≫ iso.inv := by
    rw [← cancel_epi iso'.hom, Iso.hom_inv_id_assoc, ← cancel_mono iso.hom, assoc, assoc,
      Iso.inv_hom_id, comp_id]
    exact ht
  have htor : H.map t.op ≫ H.map iso'.inv.op = H.map iso.inv.op ≫
      H.map (HomologicalComplex.homologyMap ((M.mapHomologicalComplex (.down ℕ)).map φ) n).op := by
    rw [← H.map_comp, ← H.map_comp, ← op_comp, ← op_comp, htorInv]
  have hop := opHomologyCompIso_naturality_complex e φ n
  have hcomp :=
    (assoc (H.map t.op) (H.map iso'.inv.op) (opHomologyCompIso e P'.complex n).hom).symm.trans <|
      (congrArg (· ≫ (opHomologyCompIso e P'.complex n).hom) htor).trans <|
        (assoc _ _ _).trans <|
          (congrArg (H.map iso.inv.op ≫ ·) hop).trans (assoc _ _ _).symm
  have happ := ConcreteCategory.congr_hom hcomp (ULift.up h)
  have hstep := congrArg (P'.homologyLinearYonedaEquiv (k := R) (Y := Y) n) happ
  let φHom : ProjectiveResolution.Hom P' P g :=
    ⟨φ, by simpa only [ChainComplex.single₀_map_f_zero] using hφ⟩
  have h1 : abstractDualityEquiv E P' M T' n iso' e (t ≫ h) =
      P'.homologyLinearYonedaEquiv (k := R) (Y := Y) n
        ((H.map t.op ≫ H.map iso'.inv.op ≫ (opHomologyCompIso e P'.complex n).hom)
          (ULift.up h)) := rfl
  have h2 : abstractDualityEquiv E P M T n iso e h =
      P.homologyLinearYonedaEquiv (k := R) (Y := Y) n
        ((H.map iso.inv.op ≫ (opHomologyCompIso e P.complex n).hom) (ULift.up h)) := rfl
  rw [h1, h2]
  exact hstep.trans (P.homologyLinearYonedaEquiv_naturality P' φHom n _)

end AbstractComplexOp

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]
variable (R : Type*) [CommRing R] [Linear R C] (E : ModuleCat.{w} R)

private lemma dualToTensor_map_smul (F : ModCat.{w} C) (G : ModCat.{w} Cᵒᵖ) (r : R)
    (k : G ⟶ (dual (C := C) R E).obj (op F)) :
    (linearTensorDualHomEquiv R E (F := F) (G := G)).symm (r • k) =
      r • (linearTensorDualHomEquiv R E (F := F) (G := G)).symm k := by
  apply linearTensor_hom_ext R
  intro X x y
  let e := (dualValueIso R E F (op (op X))).hom
  let φ := e (k.hom.app (op (op X)) x)
  let y' : F.moduleObj R (op X) := y
  have hsmul : (r • k).hom.app (op (op X)) x =
      ((dual R E).obj (op F)).obj.map (r • 𝟙 (op (op X))) (k.hom.app (op (op X)) x) :=
    ConcreteCategory.congr_hom (AdditiveFunctor.sourceLinear_smul_hom_app R r k (op (op X))) x
  have hf : (r • 𝟙 (op (op X))).unop = r • 𝟙 (op X) := by simp [Linear.unop_smul]
  have hval : e ((r • k).hom.app (op (op X)) x) y' = r • φ y' := by
    calc
      _ = e (((dual R E).obj (op F)).obj.map (r • 𝟙 (op (op X)))
            (k.hom.app (op (op X)) x)) y' := congrArg (fun z ↦ e z y') hsmul
      _ = ((F.liftToModuleCat R).map (r • 𝟙 (op (op X))).unop ≫ φ) y' :=
        congrArg (fun g : F.moduleObj R (op X) ⟶ E ↦ g y') (dual_obj_map_apply R E F _ _)
      _ = φ ((F.liftToModuleCat R).map (r • 𝟙 (op (op X))).unop y') :=
        ModuleCat.comp_apply _ _ y'
      _ = φ (r • y') := by
        rw [hf]
        exact congrArg φ (AdditiveFunctor.moduleObj_smul R F (op X) r y').symm
      _ = _ := φ.hom.map_smul r y'
  calc
    _ = e ((r • k).hom.app (op (op X)) x) y' :=
      linearTensorDualHomEquiv_symm_tmul R E (r • k) X x y
    _ = r • φ y' := hval
    _ = r • (linearTensorDualHomEquiv R E).symm k (tmul X x y) := by
      rw [linearTensorDualHomEquiv_symm_tmul]
    _ = _ := rfl

private def dualToTensorLinear (F : ModCat.{w} C) (G : ModCat.{w} Cᵒᵖ) :
    (G ⟶ (dual (C := C) R E).obj (op F)) ≃ₗ[R]
      (((linearTensor (C := C) R).flip.obj F).obj G ⟶ E) where
  toEquiv := (linearTensorDualHomEquiv R E (F := F) (G := G)).symm
  map_add' k₁ k₂ := by
    apply linearTensor_hom_ext R
    intro X x y
    let e := (dualValueIso R E F (op (op X))).hom
    have hsum : e ((k₁ + k₂).hom.app (op (op X)) x) y =
        e (k₁.hom.app (op (op X)) x) y + e (k₂.hom.app (op (op X)) x) y := by
      have hk : (k₁ + k₂).hom.app (op (op X)) x =
          k₁.hom.app (op (op X)) x + k₂.hom.app (op (op X)) x := rfl
      rw [hk, map_add]
      rfl
    calc
      _ = e ((k₁ + k₂).hom.app (op (op X)) x) y :=
        linearTensorDualHomEquiv_symm_tmul R E (k₁ + k₂) X x y
      _ = e (k₁.hom.app (op (op X)) x) y + e (k₂.hom.app (op (op X)) x) y := hsum
      _ = (linearTensorDualHomEquiv R E).symm k₁ (tmul X x y) +
            (linearTensorDualHomEquiv R E).symm k₂ (tmul X x y) := by
        rw [linearTensorDualHomEquiv_symm_tmul, linearTensorDualHomEquiv_symm_tmul]
      _ = _ := rfl
  map_smul' r k := by
    rw [RingHom.id_apply]
    exact dualToTensor_map_smul R E F G r k

private lemma linearTensor_obj_map_tmul (G : ModCat.{w} Cᵒᵖ) {F F' : ModCat.{w} C} (f : F ⟶ F')
    (X : C) (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    ((linearTensor (C := C) R).obj G).map f (tmul X x y) = tmul X x (f.hom.app (op X) y) := by
  have h := ConcreteCategory.congr_hom (((linearTensorForgetIso R).app G).hom.naturality f)
    (tmul X x y)
  have hl : ((linearTensorForgetIso R).hom.app G).app F'
      (((linearTensor R).obj G).map f (tmul X x y)) =
      ((linearTensor R).obj G).map f (tmul X x y) :=
    linearTensorForgetIso_hom_app_app_apply R G F' _
  have hr : (tensor.obj G).map f (((linearTensorForgetIso R).hom.app G).app F (tmul X x y)) =
      tmul X x (f.hom.app (op X) y) := by
    rw [linearTensorForgetIso_hom_app_app_apply, tensor_obj_map_tmul]
  exact hl.symm.trans (h.trans hr)

private lemma linearTensorDualHomEquiv_naturality_left {F F' : ModCat.{w} C} (f : F ⟶ F')
    (G : ModCat.{w} Cᵒᵖ) (h : (((linearTensor (C := C) R).flip.obj F').obj G) ⟶ E) :
    linearTensorDualHomEquiv R E (((linearTensor R).obj G).map f ≫ h) =
      linearTensorDualHomEquiv R E h ≫ (dual R E).map f.op := by
  apply (linearTensorDualHomEquiv R E (F := F) (G := G)).symm.injective
  rw [Equiv.symm_apply_apply]
  apply linearTensor_hom_ext R
  intro X x y
  let k := linearTensorDualHomEquiv R E h
  let φ' := (dualValueIso R E F' (op (op X))).hom (k.hom.app (op (op X)) x)
  let lf := ((AdditiveFunctor.liftToModuleCatFunctor Cᵒᵖ R).map f).app (op X)
  let y' : F.moduleObj R (op X) := y
  have hcomp : ((k ≫ (dual R E).map f.op).hom.app (op (op X))) x =
      ((dual R E).map f.op).hom.app (op (op X)) (k.hom.app (op (op X)) x) := rfl
  calc
    _ = h (((linearTensor R).obj G).map f (tmul X x y)) := rfl
    _ = h (tmul X x (f.hom.app (op X) y)) :=
      congrArg h (linearTensor_obj_map_tmul R G f X x y)
    _ = φ' (f.hom.app (op X) y) := (linearTensorDualHomEquiv_apply R E h X x _).symm
    _ = φ' (lf y') :=
      congrArg φ' (AdditiveFunctor.liftToModuleCatFunctor_map_app_apply R f (op X) y).symm
    _ = (lf ≫ φ') y' := (ModuleCat.comp_apply lf φ' y').symm
    _ = (dualValueIso R E F (op (op X))).hom
          (((dual R E).map f.op).hom.app (op (op X)) (k.hom.app (op (op X)) x)) y' :=
      congrArg (fun ψ : F.moduleObj R (op X) ⟶ E ↦ ψ y')
        (dual_map_app_apply R E f (op (op X)) (k.hom.app (op (op X)) x)).symm
    _ = _ := by
      rw [← hcomp]
      exact (linearTensorDualHomEquiv_symm_tmul R E (k ≫ (dual R E).map f.op) X x y).symm

private def linearTensorDualNatIso (F : ModCat.{w} C) :
    ((linearTensor (C := C) R).flip.obj F).op ⋙
        (linearYoneda R (ModuleCat.{w} R)).obj E ⋙
        ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R (ModCat.{w} Cᵒᵖ)).obj ((dual (C := C) R E).obj (op F)) :=
  NatIso.ofComponents
    (fun G ↦ (ULift.moduleEquiv ≪≫ₗ (dualToTensorLinear R E F G.unop).symm).toModuleIso)
    fun {G₁ G₂} g ↦ by
      ext ⟨h⟩
      exact linearTensorDualHomEquiv_naturality R E g.unop h

private lemma linearTensorDualNatIso_naturality_left {F F' : ModCat.{w} C} (f : F ⟶ F') :
    Functor.whiskerRight (NatTrans.op ((linearTensor (C := C) R).flip.map f))
        ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R) ≫
        (linearTensorDualNatIso R E F).hom =
      (linearTensorDualNatIso R E F').hom ≫
        (linearYoneda R (ModCat.{w} Cᵒᵖ)).map ((dual (C := C) R E).map f.op) := by
  apply NatTrans.ext
  funext G
  ext ⟨h⟩
  exact linearTensorDualHomEquiv_naturality_left R E f G.unop h

private def modCatDualityNatIso [Injective E]
    (T : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R)
    (M : ModCat.{w} C ⥤ ModCat.{w} Cᵒᵖ ⥤ ModuleCat.{w} R) [∀ F, (M.obj F).Additive]
    (D : (ModCat.{w} C)ᵒᵖ ⥤ ModCat.{w} Cᵒᵖ) (n : ℕ)
    (isoTor : ∀ {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G) (F : ModCat.{w} C),
      (T.obj G).obj F ≅ (((M.obj F).mapHomologicalComplex (.down ℕ)).obj P.complex).homology n)
    (isoTor_nat_left : ∀ {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G)
      {F F' : ModCat.{w} C} (f : F ⟶ F'), ((T.obj G).map f) ≫ (isoTor P F').hom =
      (isoTor P F).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (M.map f) (.down ℕ)).app P.complex) n)
    (isoTor_nat_right : ∀ {G G' : ModCat.{w} Cᵒᵖ} (g : G' ⟶ G) (P' : ProjectiveResolution G')
      (P : ProjectiveResolution G) (φ : P'.complex ⟶ P.complex)
      (_ : φ.f 0 ≫ P.π.f 0 = P'.π.f 0 ≫ g) (F : ModCat.{w} C),
      ((T.map g).app F) ≫ (isoTor P F).hom = (isoTor P' F).hom ≫
        HomologicalComplex.homologyMap (((M.obj F).mapHomologicalComplex (.down ℕ)).map φ) n)
    (e : ∀ F : ModCat.{w} C, (M.obj F).op ⋙ (linearYoneda R (ModuleCat.{w} R)).obj E ⋙
      ModuleCat.uliftFunctor.{u, w} R ≅ (linearYoneda R (ModCat.{w} Cᵒᵖ)).obj (D.obj (op F)))
    (e_nat : ∀ {F F' : ModCat.{w} C} (f : F ⟶ F'),
      Functor.whiskerRight (NatTrans.op (M.map f))
          ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R) ≫
          (e F).hom = (e F').hom ≫ (linearYoneda R (ModCat.{w} Cᵒᵖ)).map (D.map f.op)) :
    T.op ⋙ Functor.opHom (ModCat.{w} C) (ModuleCat.{w} R) ⋙
        (Functor.whiskeringRight _ _ _).obj ((linearYoneda R (ModuleCat.{w} R)).obj E) ≅
      Abelian.linearExtFunctor R (ModCat.{w} Cᵒᵖ) n ⋙ (Functor.whiskeringLeft _ _ _).obj D :=
  NatIso.ofComponents
    (fun G ↦ NatIso.ofComponents
      (fun F ↦ (abstractDualityEquiv E (projectiveResolution G.unop) (M.obj F.unop)
        ((T.obj G.unop).obj F.unop) n (isoTor _ F.unop) (e F.unop)).toModuleIso)
      fun {F₁ F₂} f ↦ by
        ext h
        exact abstractDualityEquiv_naturality_left E (projectiveResolution G.unop) n
          (isoTor _ F₂.unop) (isoTor _ F₁.unop) (e F₂.unop) (e F₁.unop) (M.map f.unop)
          ((T.obj G.unop).map f.unop) (D.map f) (isoTor_nat_left _ f.unop) (e_nat f.unop) h)
    fun {G₁ G₂} g ↦ by
      apply NatTrans.ext
      funext F
      ext h
      exact abstractDualityEquiv_naturality_right E g.unop (projectiveResolution G₂.unop)
        (projectiveResolution G₁.unop) (M.obj F.unop) n (isoTor _ F.unop) (isoTor _ F.unop)
        (e F.unop) ((T.map g.unop).app F.unop) (ProjectiveResolution.lift g.unop _ _)
        (ProjectiveResolution.lift_commutes_zero g.unop _ _)
        (isoTor_nat_right g.unop _ _ _ (ProjectiveResolution.lift_commutes_zero g.unop _ _) F.unop)
        h

/-- Bifunctorial `Tor`–`Ext` duality: for an injective `R`-module `E`, applying `Hom_R(-, E)`
to `linearTor R n` is naturally isomorphic to `Extⁿ(-, (-)^E)`. -/
def torExtDualityNatIso [Injective E] (n : ℕ) :
    (linearTor (C := C) R n).op ⋙ Functor.opHom (ModCat.{w} C) (ModuleCat.{w} R) ⋙
        (Functor.whiskeringRight _ _ _).obj ((linearYoneda R (ModuleCat.{w} R)).obj E) ≅
      Abelian.linearExtFunctor R (ModCat.{w} Cᵒᵖ) n ⋙
        (Functor.whiskeringLeft _ _ _).obj (dual (C := C) R E) :=
  modCatDualityNatIso R E (linearTor (C := C) R n) (linearTensor (C := C) R).flip
    (dual (C := C) R E) n
    (fun {_} P F ↦ linearTorIsoHomologyRight R P F n)
    (fun {_} P {_ _} f ↦ linearTorIsoHomologyRight_hom_naturality_left R P f n)
    (fun {_ _} g P' P φ hφ F ↦ linearTorIsoHomologyRight_hom_naturality_right R g P' P φ hφ F n)
    (linearTensorDualNatIso R E)
    (fun {_ _} f ↦ linearTensorDualNatIso_naturality_left R E f)

/-- Existence of the bifunctorial `Tor`–`Ext` duality isomorphism for an injective
`R`-module `E`. -/
theorem nonempty_torExtDualityNatIso [Injective E] (n : ℕ) :
    Nonempty ((ModCat.linearTor (C := C) R n).op ⋙ Functor.opHom (ModCat.{w} C) (ModuleCat.{w} R) ⋙
        (Functor.whiskeringRight _ _ _).obj ((linearYoneda R (ModuleCat.{w} R)).obj E) ≅
      Abelian.linearExtFunctor R (ModCat.{w} Cᵒᵖ) n ⋙
        (Functor.whiskeringLeft _ _ _).obj (ModCat.dual (C := C) R E)) :=
  ⟨torExtDualityNatIso R E n⟩

end TauCeti.ModCat
