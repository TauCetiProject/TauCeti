/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Linear.Yoneda
public import TauCeti.CategoryTheory.Abelian.Projective.Ext
public import TauCeti.CategoryTheory.Preadditive.ModCat.Dual
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Dual
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Linear

import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Bifunctorial Tor–Ext duality for modules over a linear category

For an essentially small `R`-linear preadditive category `C` (with `R` commutative) and an
injective `R`-module `E`, applying `Hom_R(-, E)` to `TauCeti.ModCat.linearTor R n` yields a
bifunctor naturally isomorphic to `Extⁿ(-, (-)^E)` where `(-)^E = TauCeti.ModCat.dual R E` is
the pointwise scalar dual (`TauCeti.ModCat.torExtDualityNatIso`).

The construction computes `linearTor` from a projective resolution `P` of the right module `G`
via `TauCeti.ModCat.linearTorIsoHomologyRight`, identifies `Hom_R(P ⊗_C F, E)` with
`Hom(P, F^E)` via the `R`-linear tensor–dual adjunction (`TauCeti.ModCat.linearTensorDualHomEquiv`),
and applies `CategoryTheory.ProjectiveResolution.homologyDualEquiv`.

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

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]

section

variable (R : Type*) [CommRing R] [Linear R C] (E : ModuleCat.{w} R)

private lemma dualToTensor_map_smul (F : ModCat.{w} C) (G : ModCat.{w} Cᵒᵖ) (r : R)
    (k : G ⟶ (dual (C := C) R E).obj (op F)) :
    (linearTensorDualHomEquiv R E (F := F) (G := G)).symm (r • k) =
      r • (linearTensorDualHomEquiv R E (F := F) (G := G)).symm k := by
  apply linearTensor_hom_ext R
  intro X x y
  let e := (dualValueIso R E F (op (op X))).hom
  let φ := e (k.hom.app (op (op X)) x)
  -- `F.moduleObj R (op X)` has the same underlying type as `F.obj.obj (op X)` by definition.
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
  -- `tmul X x y` has the same underlying type in `((linearTensor R).flip.obj F).obj G` as in
  -- `G.tensorObj F` by definition (`linearTensor` is exposed).
  let t : ((linearTensor (C := C) R).flip.obj F).obj G := tmul X x y
  calc
    (linearTensorDualHomEquiv R E).symm (r • k) t
      = e ((r • k).hom.app (op (op X)) x) y' :=
        linearTensorDualHomEquiv_symm_tmul R E (r • k) X x y
    _ = r • φ y' := hval
    _ = r • (linearTensorDualHomEquiv R E).symm k t := by
      rw [linearTensorDualHomEquiv_symm_tmul]
    _ = (r • (linearTensorDualHomEquiv R E).symm k) t :=
      (LinearMap.smul_apply r ((linearTensorDualHomEquiv R E).symm k).hom t).symm

private def dualToTensorLinear (F : ModCat.{w} C) (G : ModCat.{w} Cᵒᵖ) :
    (G ⟶ (dual (C := C) R E).obj (op F)) ≃ₗ[R]
      (((linearTensor (C := C) R).flip.obj F).obj G ⟶ E) where
  toEquiv := (linearTensorDualHomEquiv R E (F := F) (G := G)).symm
  map_add' k₁ k₂ := by
    apply linearTensor_hom_ext R
    intro X x y
    let e := (dualValueIso R E F (op (op X))).hom
    -- `F.moduleObj R (op X)` has the same underlying type as `F.obj.obj (op X)` by definition.
    let y' : F.moduleObj R (op X) := y
    -- `tmul X x y` has the same underlying type in `((linearTensor R).flip.obj F).obj G` as in
    -- `G.tensorObj F` by definition (`linearTensor` is exposed).
    let t : ((linearTensor (C := C) R).flip.obj F).obj G := tmul X x y
    have hsum : e ((k₁ + k₂).hom.app (op (op X)) x) y' =
        e (k₁.hom.app (op (op X)) x) y' + e (k₂.hom.app (op (op X)) x) y' := by
      have hk : (k₁ + k₂).hom.app (op (op X)) x =
          k₁.hom.app (op (op X)) x + k₂.hom.app (op (op X)) x := by
        have hadd := ((additiveFunctor Cᵒᵖᵒᵖ AddCommGrpCat.{w}).ι).map_add (f := k₁) (g := k₂)
        have hcomp := NatTrans.congr_app hadd (op (op X))
        simpa only [ObjectProperty.ι_map, NatTrans.app_add, AddCommGrpCat.hom_add_apply] using
          ConcreteCategory.congr_hom hcomp x
      rw [hk, map_add]
      exact LinearMap.add_apply _ _ y'
    calc
      (linearTensorDualHomEquiv R E).symm (k₁ + k₂) t
        = e ((k₁ + k₂).hom.app (op (op X)) x) y' :=
          linearTensorDualHomEquiv_symm_tmul R E (k₁ + k₂) X x y
      _ = e (k₁.hom.app (op (op X)) x) y' + e (k₂.hom.app (op (op X)) x) y' := hsum
      _ = (linearTensorDualHomEquiv R E).symm k₁ t +
            (linearTensorDualHomEquiv R E).symm k₂ t := by
        rw [linearTensorDualHomEquiv_symm_tmul, linearTensorDualHomEquiv_symm_tmul]
      _ = ((linearTensorDualHomEquiv R E).symm k₁ +
            (linearTensorDualHomEquiv R E).symm k₂) t :=
        (LinearMap.add_apply ((linearTensorDualHomEquiv R E).symm k₁).hom
          ((linearTensorDualHomEquiv R E).symm k₂).hom t).symm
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
  -- `F.moduleObj R (op X)` has the same underlying type as `F.obj.obj (op X)` by definition.
  let y' : F.moduleObj R (op X) := y
  -- `tmul X x y` has the same underlying type in `((linearTensor R).obj G).obj F` as in
  -- `G.tensorObj F` by definition (`linearTensor` is exposed).
  let t : ((linearTensor (C := C) R).obj G).obj F := tmul X x y
  have hcomp : ((k ≫ (dual R E).map f.op).hom.app (op (op X))) x =
      ((dual R E).map f.op).hom.app (op (op X)) (k.hom.app (op (op X)) x) := by
    rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ConcreteCategory.comp_apply]
  calc
    (((linearTensor R).obj G).map f ≫ h) t
      = h (((linearTensor R).obj G).map f t) := ModuleCat.comp_apply _ _ t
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

private def linearTensorDualNatIsoOp (F : (ModCat.{w} C)ᵒᵖ) :
    ((linearTensor (C := C) R).flip.obj F.unop).op ⋙
        (linearYoneda R (ModuleCat.{w} R)).obj E ⋙
        ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R (ModCat.{w} Cᵒᵖ)).obj ((dual (C := C) R E).obj F) :=
  NatIso.ofComponents
    (fun G ↦ (ULift.moduleEquiv ≪≫ₗ (dualToTensorLinear R E F.unop G.unop).symm).toModuleIso)
    fun {G₁ G₂} g ↦ by
      ext ⟨h⟩
      exact linearTensorDualHomEquiv_naturality R E g.unop h

/-- Natural isomorphism `Hom_R(- ⊗_C F, E) ≅ Hom(-, F^E)` (lifted to the hom universe of
`ModCat Cᵒᵖ`) obtained from the `R`-linear tensor–dual adjunction. -/
def linearTensorDualNatIso (F : ModCat.{w} C) :
    ((linearTensor (C := C) R).flip.obj F).op ⋙
        (linearYoneda R (ModuleCat.{w} R)).obj E ⋙
        ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R (ModCat.{w} Cᵒᵖ)).obj ((dual (C := C) R E).obj (op F)) :=
  linearTensorDualNatIsoOp R E (op F)

/-- On each right module `G`, `linearTensorDualNatIso` applies `linearTensorDualHomEquiv`. -/
theorem linearTensorDualNatIso_hom_app_apply (F : ModCat.{w} C) (G : ModCat.{w} Cᵒᵖ)
    (h : ((linearTensor (C := C) R).flip.obj F).obj G ⟶ E) :
    (linearTensorDualNatIso (C := C) R E F).hom.app (op G) (ULift.up h) =
      linearTensorDualHomEquiv R E h :=
  (rfl)

private lemma linearTensorDualNatIso_naturality_left {F F' : (ModCat.{w} C)ᵒᵖ} (f : F ⟶ F') :
    Functor.whiskerRight (NatTrans.op ((linearTensor (C := C) R).flip.map f.unop))
        ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R) ≫
        (linearTensorDualNatIsoOp R E F').hom =
      (linearTensorDualNatIsoOp R E F).hom ≫
        (linearYoneda R (ModCat.{w} Cᵒᵖ)).map ((dual (C := C) R E).map f) := by
  apply NatTrans.ext
  funext G
  ext ⟨h⟩
  exact linearTensorDualHomEquiv_naturality_left R E f.unop G.unop h

end

-- Package the `[Ring R]` right-resolution computation of `linearTor` before entering the
-- `[CommRing R]` duality wrapper, avoiding `CommSemiring.toSemiring`/`Ring.toSemiring` unfolding
-- on the exposed `linearTensor`.
section TorRightData

variable (R : Type*) [Ring R] [Linear R C]

private structure TorRightData (n : ℕ) where
  T : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R
  M : ModCat.{w} C ⥤ ModCat.{w} Cᵒᵖ ⥤ ModuleCat.{w} R
  additiveM : ∀ F, (M.obj F).Additive
  isoTor : ∀ {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G) (F : ModCat.{w} C),
    (T.obj G).obj F ≅
      letI := additiveM F
      (((M.obj F).mapHomologicalComplex (.down ℕ)).obj P.complex).homology n
  isoTor_nat_left : ∀ {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G)
    {F F' : ModCat.{w} C} (f : F ⟶ F'),
    letI := additiveM F
    letI := additiveM F'
    ((T.obj G).map f) ≫ (isoTor P F').hom = (isoTor P F).hom ≫
      HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex (M.map f) (.down ℕ)).app P.complex) n
  isoTor_nat_right : ∀ {G G' : ModCat.{w} Cᵒᵖ} (g : G' ⟶ G) (P' : ProjectiveResolution G')
    (P : ProjectiveResolution G) (φ : P'.complex ⟶ P.complex)
    (_ : φ.f 0 ≫ P.π.f 0 = P'.π.f 0 ≫ g) (F : ModCat.{w} C),
    letI := additiveM F
    ((T.map g).app F) ≫ (isoTor P F).hom = (isoTor P' F).hom ≫
      HomologicalComplex.homologyMap (((M.obj F).mapHomologicalComplex (.down ℕ)).map φ) n

private def linearTorRightData (n : ℕ) : TorRightData (C := C) R n where
  T := linearTor (C := C) R n
  M := (linearTensor (C := C) R).flip
  additiveM _ := inferInstance
  isoTor {_} P F := linearTorIsoHomologyRight R P F n
  isoTor_nat_left {_} P {_ _} f := linearTorIsoHomologyRight_hom_naturality_left R P f n
  isoTor_nat_right {_ _} g P' P φ hφ F :=
    linearTorIsoHomologyRight_hom_naturality_right R g P' P φ hφ F n

end TorRightData

section Duality

variable (R : Type*) [CommRing R] [Linear R C] (E : ModuleCat.{w} R)

private def modCatDualityNatIso [Injective E] {n : ℕ} (data : TorRightData (C := C) R n)
    (D : (ModCat.{w} C)ᵒᵖ ⥤ ModCat.{w} Cᵒᵖ)
    (e : ∀ F : (ModCat.{w} C)ᵒᵖ, (data.M.obj F.unop).op ⋙
      (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R (ModCat.{w} Cᵒᵖ)).obj (D.obj F))
    (e_nat : ∀ {F F' : (ModCat.{w} C)ᵒᵖ} (f : F ⟶ F'),
      Functor.whiskerRight (NatTrans.op (data.M.map f.unop))
          ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R) ≫
          (e F').hom = (e F).hom ≫ (linearYoneda R (ModCat.{w} Cᵒᵖ)).map (D.map f)) :
    data.T.op ⋙ Functor.opHom (ModCat.{w} C) (ModuleCat.{w} R) ⋙
        (Functor.whiskeringRight _ _ _).obj ((linearYoneda R (ModuleCat.{w} R)).obj E) ≅
      Abelian.linearExtFunctor R (ModCat.{w} Cᵒᵖ) n ⋙ (Functor.whiskeringLeft _ _ _).obj D :=
  letI := data.additiveM
  ProjectiveResolution.homologyDualNatIso E data.T data.M D n data.isoTor data.isoTor_nat_left
    data.isoTor_nat_right e e_nat

private theorem modCatDualityNatIso_hom_app_app_apply [Injective E] {n : ℕ}
    (data : TorRightData (C := C) R n) (D : (ModCat.{w} C)ᵒᵖ ⥤ ModCat.{w} Cᵒᵖ)
    (e : ∀ F : (ModCat.{w} C)ᵒᵖ, (data.M.obj F.unop).op ⋙
      (linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R (ModCat.{w} Cᵒᵖ)).obj (D.obj F))
    (e_nat : ∀ {F F' : (ModCat.{w} C)ᵒᵖ} (f : F ⟶ F'),
      Functor.whiskerRight (NatTrans.op (data.M.map f.unop))
          ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R) ≫
          (e F').hom = (e F).hom ≫ (linearYoneda R (ModCat.{w} Cᵒᵖ)).map (D.map f))
    (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (h : (data.T.obj G).obj F ⟶ E) :
    ((modCatDualityNatIso R E data D e e_nat).hom.app (op G)).app (op F) h =
      letI := data.additiveM F
      (projectiveResolution G).homologyDualEquiv E (data.M.obj F) ((data.T.obj G).obj F) n
        (data.isoTor (projectiveResolution G) F) (e (op F)) h :=
  letI := data.additiveM
  ProjectiveResolution.homologyDualNatIso_hom_app_app_apply E data.T data.M D n data.isoTor
    data.isoTor_nat_left data.isoTor_nat_right e e_nat G F h

/-- Bifunctorial `Tor`–`Ext` duality: for an injective `R`-module `E`, applying `Hom_R(-, E)`
to `linearTor R n` is naturally isomorphic to `Extⁿ(-, (-)^E)`. -/
def torExtDualityNatIso [Injective E] (n : ℕ) :
    (linearTor (C := C) R n).op ⋙ Functor.opHom (ModCat.{w} C) (ModuleCat.{w} R) ⋙
        (Functor.whiskeringRight _ _ _).obj ((linearYoneda R (ModuleCat.{w} R)).obj E) ≅
      Abelian.linearExtFunctor R (ModCat.{w} Cᵒᵖ) n ⋙
        (Functor.whiskeringLeft _ _ _).obj (dual (C := C) R E) :=
  modCatDualityNatIso R E (linearTorRightData R n) (dual (C := C) R E)
    (linearTensorDualNatIsoOp R E)
    (fun {_ _} f ↦ linearTensorDualNatIso_naturality_left R E f)

/-- On each pair `(G, F)`, `torExtDualityNatIso` sends a linear map `h : Torₙ(G, F) ⟶ E` to the
`Extⁿ(G, F^E)` class computed by `homologyDualEquiv` via `linearTorIsoHomologyRight` and
`linearTensorDualNatIso`. -/
theorem torExtDualityNatIso_hom_app_app_apply [Injective E] (n : ℕ)
    (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (h : ((linearTor (C := C) R n).obj G).obj F ⟶ E) :
    ((torExtDualityNatIso (C := C) R E n).hom.app (op G)).app (op F) h =
      (projectiveResolution G).homologyDualEquiv E ((linearTensor (C := C) R).flip.obj F)
        (((linearTor (C := C) R n).obj G).obj F) n
        (linearTorIsoHomologyRight R (projectiveResolution G) F n)
        (linearTensorDualNatIso R E F) h :=
  modCatDualityNatIso_hom_app_app_apply R E (linearTorRightData R n) (dual (C := C) R E)
    (linearTensorDualNatIsoOp R E)
    (fun {_ _} f ↦ linearTensorDualNatIso_naturality_left R E f) G F h

/-- Existence of the bifunctorial `Tor`–`Ext` duality isomorphism for an injective
`R`-module `E`. -/
theorem nonempty_torExtDualityNatIso [Injective E] (n : ℕ) :
    Nonempty ((ModCat.linearTor (C := C) R n).op ⋙ Functor.opHom (ModCat.{w} C) (ModuleCat.{w} R) ⋙
        (Functor.whiskeringRight _ _ _).obj ((linearYoneda R (ModuleCat.{w} R)).obj E) ≅
      Abelian.linearExtFunctor R (ModCat.{w} Cᵒᵖ) n ⋙
        (Functor.whiskeringLeft _ _ _).obj (ModCat.dual (C := C) R E)) :=
  ⟨torExtDualityNatIso R E n⟩

end Duality

end TauCeti.ModCat
