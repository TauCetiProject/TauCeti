/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import TauCeti.CategoryTheory.Abelian.LeftDerived.Balance
public import TauCeti.CategoryTheory.Abelian.LeftDerived.Comp
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Linear
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.Basic

import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ConcreteCategory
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

The `R`-scalar action on both `linearTor` and `linearTorRight` agrees with the action induced by
`smulEnd R r` in either module variable (`linearTor_map_smulEnd_right`,
`linearTor_map_smulEnd_left`, `linearTorForgetIso_hom_smul_right`,
`linearTorForgetIso_hom_smul_left`, `linearTorRight_map_smulEnd_left`,
`linearTorRight_map_smulEnd_right`). When `R` is commutative, both `linearTor` and
`linearTorRight` are `R`-linear in both variables.

## References

* B. Mitchell, *Rings with several objects*, Adv. Math. 8 (1972), §§6, 10–11.
* C. A. Weibel, *An Introduction to Homological Algebra*, Theorem 2.7.2 (balance of `Tor`).
-/

public section

noncomputable section

open CategoryTheory Category Limits
open CategoryTheory.AdditiveFunctor (smulEnd)

universe u v w

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]
variable (R : Type*) [Ring R] [Linear R C]

/-- Tensoring over an `R`-linear category with a projective right module preserves homology. -/
instance preservesHomology_linearTensor_obj_of_projective (G : ModCat.{w} Cᵒᵖ) [Projective G] :
    ((linearTensor (C := C) R).obj G).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  refine (ShortComplex.exact_iff_exact_map_forget₂ _).2 ?_
  have he : ((linearTensor (C := C) R).obj G) ⋙
      forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w} ≅ tensor.obj G :=
    (linearTensorForgetIso R).app G
  exact ShortComplex.exact_of_iso (S.mapNatIso he).symm (hS.map (tensor.obj G))

/-- Tensoring over an `R`-linear category with a projective left module preserves homology. -/
instance preservesHomology_linearTensor_flip_obj_of_projective (F : ModCat.{w} C) [Projective F] :
    ((linearTensor (C := C) R).flip.obj F).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  refine (ShortComplex.exact_iff_exact_map_forget₂ _).2 ?_
  have he : ((linearTensor (C := C) R).flip.obj F) ⋙
      forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w} ≅ tensor.flip.obj F :=
    NatIso.ofComponents (fun G ↦ ((linearTensorForgetIso R).app G).app F)
      (fun {G G'} g ↦ by
        have h := NatTrans.congr_app ((linearTensorForgetIso R).hom.naturality g) F
        simpa using h)
  exact ShortComplex.exact_of_iso (S.mapNatIso he).symm (hS.map (tensor.flip.obj F))

/-- The `R`-linear Tor bifunctor `Mod Cᵒᵖ ⥤ Mod C ⥤ ModuleCat R`, obtained by deriving the
scalar-linear coend tensor product in the left module. -/
def linearTor (n : ℕ) : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R :=
  (linearTensor (C := C) R).leftDerivedLeft n

/-- On a fixed right module, `linearTor` is the left derived functor of `linearTensor.obj G`. -/
@[simp]
theorem linearTor_obj (n : ℕ) (G : ModCat.{w} Cᵒᵖ) :
    (linearTor (C := C) R n).obj G = ((linearTensor (C := C) R).obj G).leftDerived n :=
  (linearTensor (C := C) R).leftDerivedLeft_obj n G

/-- A map of right modules acts on `linearTor` by the left derived natural transformation. -/
@[simp]
theorem linearTor_map (n : ℕ) {G G' : ModCat.{w} Cᵒᵖ} (g : G ⟶ G') :
    (linearTor (C := C) R n).map g =
      eqToHom (linearTor_obj R n G) ≫ NatTrans.leftDerived ((linearTensor (C := C) R).map g) n ≫
        eqToHom (linearTor_obj R n G').symm := by
  change NatTrans.leftDerived ((linearTensor (C := C) R).map g) n =
    eqToHom rfl ≫ NatTrans.leftDerived ((linearTensor (C := C) R).map g) n ≫ eqToHom rfl
  simp only [eqToHom_refl, id_comp, comp_id]

/-- For a fixed right module, `linearTor` is additive in the left module. -/
instance (n : ℕ) (G : ModCat.{w} Cᵒᵖ) : ((linearTor (C := C) R n).obj G).Additive :=
  inferInstanceAs (((linearTensor (C := C) R).leftDerivedLeft n).obj G).Additive

/-- `linearTor` is additive in the right module. -/
instance (n : ℕ) : (linearTor (C := C) R n).Additive :=
  inferInstanceAs ((linearTensor (C := C) R).leftDerivedLeft n).Additive

/-- Forgetting the `R`-module structure on `linearTor` recovers the abelian-group-valued
`ModCat.tor`, naturally in both module variables. -/
def linearTorForgetIso (n : ℕ) :
    linearTor (C := C) R n ⋙
        (Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) ≅
      tor (C := C) n :=
  let U := forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}
  NatIso.ofComponents
    (fun G ↦ eqToIso (congrArg (· ⋙ U) (linearTor_obj R n G)) ≪≫
      ((linearTensor (C := C) R).obj G).leftDerivedCompIso U (tensor.obj G)
        ((linearTensorForgetIso R).app G) n)
    fun {G G'} g ↦ by
      apply NatTrans.ext
      funext F
      have hnat := NatTrans.congr_app (Functor.leftDerivedCompIso_naturality U
        ((linearTensorForgetIso R).app G) ((linearTensorForgetIso R).app G')
        ((linearTensor (C := C) R).map g) (tensor.map g)
        ((linearTensorForgetIso R).hom.naturality g) n) F
      simp only [NatTrans.comp_app, Functor.whiskerRight_app] at hnat
      change U.map (((linearTor (C := C) R n).map g).app F) ≫
          ((eqToIso (congrArg (· ⋙ U) (linearTor_obj R n G'))).hom.app F ≫
            (((linearTensor (C := C) R).obj G').leftDerivedCompIso U (tensor.obj G')
              ((linearTensorForgetIso R).app G') n).hom.app F) =
        ((eqToIso (congrArg (· ⋙ U) (linearTor_obj R n G))).hom.app F ≫
          (((linearTensor (C := C) R).obj G).leftDerivedCompIso U (tensor.obj G)
            ((linearTensorForgetIso R).app G) n).hom.app F) ≫
        ((tor (C := C) n).map g).app F
      simp only [linearTor_map, tor_map, NatTrans.comp_app, eqToIso.hom, eqToHom_app,
        Functor.map_comp, eqToHom_map, eqToHom_trans_assoc, eqToHom_refl, id_comp, assoc]
      exact congrArg (eqToHom _ ≫ ·) hnat

/-- On each right module `G`, `linearTorForgetIso` is `Functor.leftDerivedCompIso` applied to
`linearTensorForgetIso`. -/
@[simp]
theorem linearTorForgetIso_app (n : ℕ) (G : ModCat.{w} Cᵒᵖ) :
    (linearTorForgetIso (C := C) R n).app G =
      eqToIso (congrArg (· ⋙ forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w})
          (linearTor_obj R n G)) ≪≫
        ((linearTensor (C := C) R).obj G).leftDerivedCompIso
          (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}) (tensor.obj G)
          ((linearTensorForgetIso R).app G) n :=
  (rfl)

/-- On any projective resolution `P` of `F`, `linearTorForgetIso` conjugates the homology
comparison of the forgetful functor and `linearTensorForgetIso` by `isoLeftDerivedObj`. -/
theorem linearTorForgetIso_hom_app_app_comp_isoLeftDerivedObj_hom (n : ℕ)
    (G : ModCat.{w} Cᵒᵖ) {F : ModCat.{w} C} (P : ProjectiveResolution F) :
    ((linearTorForgetIso (C := C) R n).hom.app G).app F ≫
        (P.isoLeftDerivedObj (tensor.obj G) n).hom =
      (forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}).map
          (eqToHom (congrArg (Functor.obj · F) (linearTor_obj R n G)) ≫
            (P.isoLeftDerivedObj ((linearTensor (C := C) R).obj G) n).hom) ≫
        ((forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}).mapHomologicalComplexCompHomologyFunctorIso
          (.down ℕ) n).inv.app
          ((((linearTensor (C := C) R).obj G).mapHomologicalComplex (.down ℕ)).obj P.complex) ≫
        HomologicalComplex.homologyMap
          ((Functor.mapHomologicalComplexCompIso ((linearTensorForgetIso R).app G)
            (.down ℕ)).hom.app P.complex) n := by
  let U := forget₂ (ModuleCat.{w} R) AddCommGrpCat.{w}
  have h0 : ((linearTorForgetIso (C := C) R n).hom.app G).app F =
      U.map (eqToHom (congrArg (Functor.obj · F) (linearTor_obj R n G))) ≫
        (((linearTensor (C := C) R).obj G).leftDerivedCompIso U (tensor.obj G)
          ((linearTensorForgetIso R).app G) n).hom.app F := by
    rw [← Iso.app_hom, linearTorForgetIso_app]
    simp only [U, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom, eqToHom_app, eqToHom_map]
    rfl
  dsimp only [tor, Functor.leftDerivedLeft, Functor.comp_obj,
    Functor.whiskeringRight_obj_obj] at h0 ⊢
  rw [h0, assoc, Functor.leftDerivedCompIso_hom_app_projectiveResolution, U.map_comp_assoc]

/-- The scalar-linear tensor product derived in the right module. Its first argument is the fixed
left module. -/
def linearTorRight (n : ℕ) : ModCat.{w} C ⥤ ModCat.{w} Cᵒᵖ ⥤ ModuleCat.{w} R :=
  (linearTensor (C := C) R).flip.leftDerivedLeft n

/-- On a fixed left module, `linearTorRight` is the left derived functor of
`(linearTensor R).flip.obj F`. -/
@[simp]
theorem linearTorRight_obj (n : ℕ) (F : ModCat.{w} C) :
    (linearTorRight (C := C) R n).obj F = ((linearTensor (C := C) R).flip.obj F).leftDerived n :=
  (linearTensor (C := C) R).flip.leftDerivedLeft_obj n F

/-- A map of left modules acts on `linearTorRight` by the left derived natural transformation. -/
@[simp]
theorem linearTorRight_map (n : ℕ) {F F' : ModCat.{w} C} (f : F ⟶ F') :
    (linearTorRight (C := C) R n).map f =
      eqToHom (linearTorRight_obj R n F) ≫
        NatTrans.leftDerived ((linearTensor (C := C) R).flip.map f) n ≫
        eqToHom (linearTorRight_obj R n F').symm := by
  change NatTrans.leftDerived ((linearTensor (C := C) R).flip.map f) n =
    eqToHom rfl ≫ NatTrans.leftDerived ((linearTensor (C := C) R).flip.map f) n ≫ eqToHom rfl
  simp only [eqToHom_refl, id_comp, comp_id]

/-- For a fixed left module, `linearTorRight` is additive in the right module. -/
instance (n : ℕ) (F : ModCat.{w} C) : ((linearTorRight (C := C) R n).obj F).Additive :=
  inferInstanceAs (((linearTensor (C := C) R).flip.leftDerivedLeft n).obj F).Additive

private theorem linearTor_eq_leftDerivedLeft (n : ℕ) :
    linearTor (C := C) R n = (linearTensor (C := C) R).leftDerivedLeft n :=
  rfl

private theorem linearTorRight_eq_leftDerivedLeft (n : ℕ) :
    linearTorRight (C := C) R n = (linearTensor (C := C) R).flip.leftDerivedLeft n :=
  rfl

/-- `linearTorRight` is additive in the left module. -/
instance (n : ℕ) : (linearTorRight (C := C) R n).Additive := by
  have := (linearTensor (C := C) R).flip.additive_of_flip_obj
  rw [linearTorRight_eq_leftDerivedLeft]
  infer_instance

-- Specializing the polymorphic `leftDerivedBalanceNatIso` / `leftDerivedLeftIsoHomologyRight`
-- API at opaque bifunctors on `ModCat` keeps the kernel from unfolding the exposed `linearTensor`.
omit [Linear R C] in
private def modCatLeftDerivedBalanceNatIso
    (L : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R)
    (L' : ModCat.{w} C ⥤ ModCat.{w} Cᵒᵖ ⥤ ModuleCat.{w} R)
    (T : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R)
    [∀ G, (T.obj G).Additive] [∀ F, (T.flip.obj F).Additive]
    (h₁ : ∀ F : ModCat.{w} C, Projective F → (T.flip.obj F).PreservesHomology)
    (h₂ : ∀ G : ModCat.{w} Cᵒᵖ, Projective G → (T.obj G).PreservesHomology) (n : ℕ)
    (hL : L = T.leftDerivedLeft n) (hL' : L' = T.flip.leftDerivedLeft n) :
    L ≅ L'.flip :=
  hL ▸ hL' ▸ T.leftDerivedBalanceNatIso h₁ h₂ n

omit [Linear R C] in
private theorem modCatLeftDerivedBalanceNatIso_app_app
    (L : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R)
    (L' : ModCat.{w} C ⥤ ModCat.{w} Cᵒᵖ ⥤ ModuleCat.{w} R)
    (T : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R)
    [∀ G, (T.obj G).Additive] [∀ F, (T.flip.obj F).Additive]
    (h₁ : ∀ F : ModCat.{w} C, Projective F → (T.flip.obj F).PreservesHomology)
    (h₂ : ∀ G : ModCat.{w} Cᵒᵖ, Projective G → (T.obj G).PreservesHomology) (n : ℕ)
    (hL : L = T.leftDerivedLeft n) (hL' : L' = T.flip.leftDerivedLeft n)
    (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C)
    (hG : L.obj G = (T.obj G).leftDerived n) (hF : L'.obj F = (T.flip.obj F).leftDerived n) :
    ((modCatLeftDerivedBalanceNatIso R L L' T h₁ h₂ n hL hL').app G).app F =
      eqToIso (congrArg (Functor.obj · F) hG) ≪≫
        ProjectiveResolution.leftDerivedBalanceIso T
          (projectiveResolution G) (projectiveResolution F) n h₁ h₂ ≪≫
        eqToIso (congrArg (Functor.obj · G) hF).symm := by
  subst hL hL'
  exact T.leftDerivedBalanceNatIso_app_app h₁ h₂ n G F

omit [Linear R C] in
private def modCatLeftDerivedIsoHomologyRight
    (L : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R)
    (T : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R)
    [∀ G, (T.obj G).Additive] [∀ F, (T.flip.obj F).Additive]
    (h₁ : ∀ F : ModCat.{w} C, Projective F → (T.flip.obj F).PreservesHomology)
    (h₂ : ∀ G : ModCat.{w} Cᵒᵖ, Projective G → (T.obj G).PreservesHomology)
    {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G) (F : ModCat.{w} C) (n : ℕ)
    (hL : L = T.leftDerivedLeft n) :
    (L.obj G).obj F ≅
      (((T.flip.obj F).mapHomologicalComplex (.down ℕ)).obj P.complex).homology n :=
  hL ▸ P.leftDerivedLeftIsoHomologyRight T h₁ h₂ F n

omit [Linear R C] in
private theorem modCatLeftDerivedIsoHomologyRight_hom
    (L : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R)
    (L' : ModCat.{w} C ⥤ ModCat.{w} Cᵒᵖ ⥤ ModuleCat.{w} R)
    (T : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R)
    [∀ G, (T.obj G).Additive] [∀ F, (T.flip.obj F).Additive]
    (h₁ : ∀ F : ModCat.{w} C, Projective F → (T.flip.obj F).PreservesHomology)
    (h₂ : ∀ G : ModCat.{w} Cᵒᵖ, Projective G → (T.obj G).PreservesHomology)
    {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G) (F : ModCat.{w} C) (n : ℕ)
    (hL : L = T.leftDerivedLeft n) (hL' : L' = T.flip.leftDerivedLeft n)
    (hF : L'.obj F = (T.flip.obj F).leftDerived n) :
    (modCatLeftDerivedIsoHomologyRight R L T h₁ h₂ P F n hL).hom =
      ((modCatLeftDerivedBalanceNatIso R L L' T h₁ h₂ n hL hL').hom.app G).app F ≫
        eqToHom (congrArg (Functor.obj · G) hF) ≫
        (P.isoLeftDerivedObj (T.flip.obj F) n).hom := by
  subst hL hL'
  exact P.leftDerivedLeftIsoHomologyRight_hom T h₁ h₂ F n

omit [Linear R C] in
private theorem modCatLeftDerivedIsoHomologyRight_hom_naturality_left
    (L : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R)
    (T : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R)
    [∀ G, (T.obj G).Additive] [∀ F, (T.flip.obj F).Additive]
    (h₁ : ∀ F : ModCat.{w} C, Projective F → (T.flip.obj F).PreservesHomology)
    (h₂ : ∀ G : ModCat.{w} Cᵒᵖ, Projective G → (T.obj G).PreservesHomology)
    {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G) {F F' : ModCat.{w} C} (f : F ⟶ F')
    (n : ℕ) (hL : L = T.leftDerivedLeft n) :
    (L.obj G).map f ≫
        (modCatLeftDerivedIsoHomologyRight R L T h₁ h₂ P F' n hL).hom =
      (modCatLeftDerivedIsoHomologyRight R L T h₁ h₂ P F n hL).hom ≫
        HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex (T.flip.map f) (.down ℕ)).app P.complex) n := by
  subst hL
  exact P.leftDerivedLeftIsoHomologyRight_hom_naturality_left T h₁ h₂ f n

omit [Linear R C] in
private theorem modCatLeftDerivedIsoHomologyRight_hom_naturality_right
    (L : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R)
    (T : ModCat.{w} Cᵒᵖ ⥤ ModCat.{w} C ⥤ ModuleCat.{w} R)
    [∀ G, (T.obj G).Additive] [∀ F, (T.flip.obj F).Additive]
    (h₁ : ∀ F : ModCat.{w} C, Projective F → (T.flip.obj F).PreservesHomology)
    (h₂ : ∀ G : ModCat.{w} Cᵒᵖ, Projective G → (T.obj G).PreservesHomology)
    {G G' : ModCat.{w} Cᵒᵖ} (g : G ⟶ G') (P : ProjectiveResolution G)
    (P' : ProjectiveResolution G') (φ : P.complex ⟶ P'.complex)
    (hφ : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g) (F : ModCat.{w} C) (n : ℕ)
    (hL : L = T.leftDerivedLeft n) :
    (L.map g).app F ≫
        (modCatLeftDerivedIsoHomologyRight R L T h₁ h₂ P' F n hL).hom =
      (modCatLeftDerivedIsoHomologyRight R L T h₁ h₂ P F n hL).hom ≫
        HomologicalComplex.homologyMap
          (((T.flip.obj F).mapHomologicalComplex (.down ℕ)).map φ) n := by
  subst hL
  exact P.leftDerivedLeftIsoHomologyRight_hom_naturality_right g P' φ hφ T h₁ h₂ F n

/-- The two partial derived functors of `linearTensor` agree naturally in both modules. -/
def linearTorIsoLinearTorRightFlip (n : ℕ) :
    linearTor (C := C) R n ≅ (linearTorRight (C := C) R n).flip :=
  modCatLeftDerivedBalanceNatIso R (linearTor (C := C) R n) (linearTorRight (C := C) R n)
    (linearTensor (C := C) R) (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) n
    (linearTor_eq_leftDerivedLeft R n) (linearTorRight_eq_leftDerivedLeft R n)

/-- The `linearTor` balance comparison is `leftDerivedBalanceIso` on the chosen projective
resolutions. -/
@[simp]
theorem linearTorIsoLinearTorRightFlip_app_app (n : ℕ) (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) :
    ((linearTorIsoLinearTorRightFlip (C := C) R n).app G).app F =
      eqToIso (congrArg (Functor.obj · F) (linearTor_obj R n G)) ≪≫
        ProjectiveResolution.leftDerivedBalanceIso (linearTensor (C := C) R)
          (projectiveResolution G) (projectiveResolution F) n
          (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) ≪≫
        eqToIso (congrArg (Functor.obj · G) (linearTorRight_obj R n F)).symm :=
  modCatLeftDerivedBalanceNatIso_app_app R (linearTor (C := C) R n) (linearTorRight (C := C) R n)
    (linearTensor (C := C) R) (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) n
    (linearTor_eq_leftDerivedLeft R n) (linearTorRight_eq_leftDerivedLeft R n) G F
    (linearTor_obj R n G) (linearTorRight_obj R n F)

/-- Compute `linearTor` using any projective resolution of the right module and tensoring it with
the fixed left module. -/
def linearTorIsoHomologyRight {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G) (F : ModCat.{w} C)
    (n : ℕ) :
    ((linearTor (C := C) R n).obj G).obj F ≅
      ((((linearTensor (C := C) R).flip.obj F).mapHomologicalComplex
        (.down ℕ)).obj P.complex).homology n :=
  modCatLeftDerivedIsoHomologyRight R (linearTor (C := C) R n) (linearTensor (C := C) R)
    (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) P F n
    (linearTor_eq_leftDerivedLeft R n)

/-- The right-resolution computation of `linearTor` first applies balance and then computes the
derived functor on the chosen resolution. -/
theorem linearTorIsoHomologyRight_hom {G : ModCat.{w} Cᵒᵖ} (P : ProjectiveResolution G)
    (F : ModCat.{w} C) (n : ℕ) :
    (linearTorIsoHomologyRight (C := C) R P F n).hom =
      ((linearTorIsoLinearTorRightFlip (C := C) R n).hom.app G).app F ≫
        eqToHom (congrArg (Functor.obj · G) (linearTorRight_obj R n F)) ≫
        (P.isoLeftDerivedObj ((linearTensor (C := C) R).flip.obj F) n).hom :=
  modCatLeftDerivedIsoHomologyRight_hom R (linearTor (C := C) R n) (linearTorRight (C := C) R n)
    (linearTensor (C := C) R) (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) P F n
    (linearTor_eq_leftDerivedLeft R n) (linearTorRight_eq_leftDerivedLeft R n)
    (linearTorRight_obj R n F)

/-- A morphism of left modules acts on the right-resolution computation of `linearTor` by the
induced map on the homology of the tensor complexes. -/
@[reassoc]
theorem linearTorIsoHomologyRight_hom_naturality_left {G : ModCat.{w} Cᵒᵖ}
    (P : ProjectiveResolution G) {F F' : ModCat.{w} C} (f : F ⟶ F') (n : ℕ) :
    ((linearTor (C := C) R n).obj G).map f ≫ (linearTorIsoHomologyRight R P F' n).hom =
      (linearTorIsoHomologyRight R P F n).hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex ((linearTensor (C := C) R).flip.map f) (.down ℕ)).app
          P.complex) n :=
  modCatLeftDerivedIsoHomologyRight_hom_naturality_left R (linearTor (C := C) R n)
    (linearTensor (C := C) R) (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) P f n
    (linearTor_eq_leftDerivedLeft R n)

/-- A morphism of right modules acts on the right-resolution computation of `linearTor` by the
induced map on homology for any lift to a map of projective resolutions. -/
@[reassoc]
theorem linearTorIsoHomologyRight_hom_naturality_right {G G' : ModCat.{w} Cᵒᵖ} (g : G ⟶ G')
    (P : ProjectiveResolution G) (P' : ProjectiveResolution G') (φ : P.complex ⟶ P'.complex)
    (hφ : φ.f 0 ≫ P'.π.f 0 = P.π.f 0 ≫ g) (F : ModCat.{w} C) (n : ℕ) :
    ((linearTor (C := C) R n).map g).app F ≫ (linearTorIsoHomologyRight R P' F n).hom =
      (linearTorIsoHomologyRight R P F n).hom ≫ HomologicalComplex.homologyMap
        ((((linearTensor (C := C) R).flip.obj F).mapHomologicalComplex (.down ℕ)).map φ) n :=
  modCatLeftDerivedIsoHomologyRight_hom_naturality_right R (linearTor (C := C) R n)
    (linearTensor (C := C) R) (fun _ _ ↦ inferInstance) (fun _ _ ↦ inferInstance) g P P' φ hφ F n
    (linearTor_eq_leftDerivedLeft R n)

/-- Positive-degree `linearTor` vanishes when the left module is projective. -/
theorem isZero_linearTor_succ_of_projective (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C)
    [Projective F] (n : ℕ) : IsZero (((linearTor (C := C) R (n + 1)).obj G).obj F) := by
  rw [linearTor_obj]
  exact ((linearTensor (C := C) R).obj G).isZero_leftDerived_obj_projective_succ n F

/-- Positive-degree `linearTor` vanishes when the right module is projective. -/
theorem isZero_linearTor_succ_of_projective_right (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C)
    [Projective G] (n : ℕ) : IsZero (((linearTor (C := C) R (n + 1)).obj G).obj F) :=
  IsZero.of_iso (((linearTensor (C := C) R).flip.obj F).isZero_leftDerived_obj_projective_succ n G)
    (((linearTorIsoLinearTorRightFlip R (n + 1)).app G).app F ≪≫
      eqToIso (congrArg (Functor.obj · G) (linearTorRight_obj R (n + 1) F)))

section ScalarAction

private lemma homologyMap_apply_eq_smul {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{w} R) c) (ψ : K ⟶ K) (r : R)
    (hψ : ∀ i (x : K.X i), ψ.f i x = r • x) (n : ι) (z : K.homology n) :
    HomologicalComplex.homologyMap ψ n z = r • z := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ n)).1 inferInstance z
  have hcyc : HomologicalComplex.cyclesMap ψ n y = r • y := by
    apply (ModuleCat.mono_iff_injective (K.iCycles n)).1 inferInstance
    calc
      K.iCycles n (HomologicalComplex.cyclesMap ψ n y)
        = (HomologicalComplex.cyclesMap ψ n ≫ K.iCycles n) y := (ModuleCat.comp_apply _ _ y).symm
      _ = (K.iCycles n ≫ ψ.f n) y := by rw [HomologicalComplex.cyclesMap_i]
      _ = ψ.f n (K.iCycles n y) := ModuleCat.comp_apply _ _ y
      _ = r • K.iCycles n y := hψ n _
      _ = K.iCycles n (r • y) := ((K.iCycles n).hom.map_smul r y).symm
  calc
    HomologicalComplex.homologyMap ψ n (K.homologyπ n y)
      = (K.homologyπ n ≫ HomologicalComplex.homologyMap ψ n) y :=
        (ModuleCat.comp_apply _ _ y).symm
    _ = (HomologicalComplex.cyclesMap ψ n ≫ K.homologyπ n) y := by
      rw [HomologicalComplex.homologyπ_naturality]
    _ = K.homologyπ n (HomologicalComplex.cyclesMap ψ n y) := ModuleCat.comp_apply _ _ y
    _ = K.homologyπ n (r • y) := congrArg (K.homologyπ n) hcyc
    _ = r • K.homologyπ n y := (K.homologyπ n).hom.map_smul r y

/-- On `linearTor`, the scalar endomorphism `smulEnd R r` of the left module acts as scalar
multiplication by `r`. -/
theorem linearTor_map_smulEnd_right (n : ℕ) (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (r : R)
    (z : ((linearTor (C := C) R n).obj G).obj F) :
    ((linearTor (C := C) R n).obj G).map (smulEnd R r F) z = r • z := by
  let P := projectiveResolution F
  let φ : P.complex ⟶ P.complex :=
    { f i := smulEnd R r (P.complex.X i)
      comm' i j _ := (AdditiveFunctor.comp_smulEnd R r (P.complex.d i j)).symm }
  have hφ : φ.f 0 ≫ P.π.f 0 = P.π.f 0 ≫ smulEnd R r F :=
    (AdditiveFunctor.comp_smulEnd R r (P.π.f 0)).symm
  let iso := eqToIso (congrArg (Functor.obj · F) (linearTor_obj R n G)) ≪≫
    P.isoLeftDerivedObj ((linearTensor (C := C) R).obj G) n
  have hnat : ((linearTor (C := C) R n).obj G).map (smulEnd R r F) ≫ iso.hom =
      iso.hom ≫ HomologicalComplex.homologyMap
        ((((linearTensor (C := C) R).obj G).mapHomologicalComplex (.down ℕ)).map φ) n := by
    have h := ProjectiveResolution.isoLeftDerivedObj_hom_naturality (smulEnd R r F) P P φ hφ
      ((linearTensor (C := C) R).obj G) n
    have hmap := Functor.congr_hom (linearTor_obj (C := C) R n G) (smulEnd R r F)
    simp only [iso, Iso.trans_hom, eqToIso.hom, hmap, assoc, eqToHom_trans_assoc,
      eqToHom_refl, id_comp]
    exact congrArg (eqToHom _ ≫ ·) h
  have hdeg : ∀ i (x : (((linearTensor (C := C) R).obj G).obj (P.complex.X i))),
      ((((linearTensor (C := C) R).obj G).mapHomologicalComplex (.down ℕ)).map φ).f i x =
        r • x := by
    intro i x
    have hnatF := ConcreteCategory.congr_hom
      (((linearTensorForgetIso R).hom.app G).naturality (smulEnd R r (P.complex.X i))) x
    have hl : ((linearTensorForgetIso R).hom.app G).app (P.complex.X i)
        (((linearTensor (C := C) R).obj G).map (smulEnd R r (P.complex.X i)) x) =
        ((linearTensor (C := C) R).obj G).map (smulEnd R r (P.complex.X i)) x :=
      linearTensorForgetIso_hom_app_app_apply R G (P.complex.X i) _
    have hr : (tensor.obj G).map (smulEnd R r (P.complex.X i))
        (((linearTensorForgetIso R).hom.app G).app (P.complex.X i) x) = r • x :=
      (congrArg ((tensor.obj G).map (smulEnd R r (P.complex.X i)))
        (linearTensorForgetIso_hom_app_app_apply R G (P.complex.X i) x)).trans
        (linearTensor_smul R G (P.complex.X i) r x).symm
    exact hl.symm.trans (hnatF.trans hr)
  apply (ModuleCat.mono_iff_injective iso.hom).1 inferInstance
  calc
    iso.hom (((linearTor (C := C) R n).obj G).map (smulEnd R r F) z)
      = (((linearTor (C := C) R n).obj G).map (smulEnd R r F) ≫ iso.hom) z :=
        (ModuleCat.comp_apply _ _ z).symm
    _ = HomologicalComplex.homologyMap
          ((((linearTensor (C := C) R).obj G).mapHomologicalComplex (.down ℕ)).map φ) n
          (iso.hom z) := by rw [hnat, ModuleCat.comp_apply]
    _ = r • iso.hom z := homologyMap_apply_eq_smul R _ _ r hdeg n (iso.hom z)
    _ = iso.hom (r • z) := (iso.hom.hom.map_smul r z).symm

/-- On `linearTor`, the scalar endomorphism `smulEnd R r` of the right module acts as scalar
multiplication by `r`. -/
theorem linearTor_map_smulEnd_left (n : ℕ) (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (r : R)
    (z : ((linearTor (C := C) R n).obj G).obj F) :
    ((linearTor (C := C) R n).map (smulEnd R r G)).app F z = r • z := by
  let P := projectiveResolution F
  let iso := eqToIso (congrArg (Functor.obj · F) (linearTor_obj R n G)) ≪≫
    P.isoLeftDerivedObj ((linearTensor (C := C) R).obj G) n
  have hnat : ((linearTor (C := C) R n).map (smulEnd R r G)).app F ≫ iso.hom =
      iso.hom ≫ HomologicalComplex.homologyMap
        ((NatTrans.mapHomologicalComplex ((linearTensor (C := C) R).map (smulEnd R r G))
          (.down ℕ)).app P.complex) n := by
    have h := P.leftDerived_app_comp_isoLeftDerivedObj_hom
      ((linearTensor (C := C) R).map (smulEnd R r G)) n
    simp only [linearTor_map, iso, NatTrans.comp_app, Iso.trans_hom, eqToIso.hom, eqToHom_app,
      eqToHom_trans_assoc, eqToHom_refl, id_comp, assoc]
    exact congrArg (eqToHom _ ≫ ·) h
  have hdeg : ∀ i (x : (((linearTensor (C := C) R).obj G).obj (P.complex.X i))),
      ((NatTrans.mapHomologicalComplex ((linearTensor (C := C) R).map (smulEnd R r G))
        (.down ℕ)).app P.complex).f i x = r • x := by
    intro i x
    simp only [NatTrans.mapHomologicalComplex_app_f]
    exact (linearTensor_flip_map_hom_apply R (P.complex.X i) (smulEnd R r G) x).trans <|
      (ConcreteCategory.congr_hom (tensor_map_app_smulEnd R G (P.complex.X i) r) x).trans
        (linearTensor_smul R G (P.complex.X i) r x).symm
  apply (ModuleCat.mono_iff_injective iso.hom).1 inferInstance
  calc
    iso.hom (((linearTor (C := C) R n).map (smulEnd R r G)).app F z)
      = (((linearTor (C := C) R n).map (smulEnd R r G)).app F ≫ iso.hom) z :=
        (ModuleCat.comp_apply _ _ z).symm
    _ = HomologicalComplex.homologyMap
          ((NatTrans.mapHomologicalComplex ((linearTensor (C := C) R).map (smulEnd R r G))
            (.down ℕ)).app P.complex) n (iso.hom z) := by rw [hnat, ModuleCat.comp_apply]
    _ = r • iso.hom z := homologyMap_apply_eq_smul R _ _ r hdeg n (iso.hom z)
    _ = iso.hom (r • z) := (iso.hom.hom.map_smul r z).symm

/-- Through `linearTorForgetIso`, scalar multiplication by `r` on `linearTor` corresponds to the
action of `smulEnd R r` on the left module variable of `ModCat.tor`. -/
theorem linearTorForgetIso_hom_smul_right (n : ℕ) (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (r : R)
    (z : ((linearTor (C := C) R n).obj G).obj F) :
    ((linearTorForgetIso (C := C) R n).hom.app G).app F (r • z) =
      ((tor n).obj G).map (smulEnd R r F)
        (((linearTorForgetIso (C := C) R n).hom.app G).app F z) := by
  rw [← linearTor_map_smulEnd_right R n G F r z]
  exact ConcreteCategory.congr_hom
    (((linearTorForgetIso (C := C) R n).hom.app G).naturality (smulEnd R r F)) z

/-- Through `linearTorForgetIso`, scalar multiplication by `r` on `linearTor` corresponds to the
action of `smulEnd R r` on the right module variable of `ModCat.tor`. -/
theorem linearTorForgetIso_hom_smul_left (n : ℕ) (G : ModCat.{w} Cᵒᵖ) (F : ModCat.{w} C) (r : R)
    (z : ((linearTor (C := C) R n).obj G).obj F) :
    ((linearTorForgetIso (C := C) R n).hom.app G).app F (r • z) =
      ((tor n).map (smulEnd R r G)).app F
        (((linearTorForgetIso (C := C) R n).hom.app G).app F z) := by
  rw [← linearTor_map_smulEnd_left R n G F r z]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app ((linearTorForgetIso (C := C) R n).hom.naturality (smulEnd R r G)) F) z

/-- On `linearTorRight`, the scalar endomorphism `smulEnd R r` of the right module acts as scalar
multiplication by `r`. -/
theorem linearTorRight_map_smulEnd_left (n : ℕ) (F : ModCat.{w} C) (G : ModCat.{w} Cᵒᵖ) (r : R)
    (z : ((linearTorRight (C := C) R n).obj F).obj G) :
    ((linearTorRight (C := C) R n).obj F).map (smulEnd R r G) z = r • z := by
  let e := ((linearTorIsoLinearTorRightFlip (C := C) R n).app G).app F
  have hnat := NatTrans.congr_app
    ((linearTorIsoLinearTorRightFlip (C := C) R n).hom.naturality (smulEnd R r G)) F
  simp only [NatTrans.comp_app, Functor.flip_map_app] at hnat
  calc
    ((linearTorRight (C := C) R n).obj F).map (smulEnd R r G) z
      = (e.inv ≫ e.hom ≫ ((linearTorRight (C := C) R n).obj F).map (smulEnd R r G)) z := by
        rw [Iso.inv_hom_id_assoc]
    _ = (e.inv ≫ ((linearTor (C := C) R n).map (smulEnd R r G)).app F ≫ e.hom) z := by
      dsimp only [e]
      rw [Iso.app_hom, Iso.app_hom, ← hnat]
    _ = e.hom (((linearTor (C := C) R n).map (smulEnd R r G)).app F (e.inv z)) := by
      simp only [ConcreteCategory.comp_apply]
    _ = e.hom (r • e.inv z) := by rw [linearTor_map_smulEnd_left]
    _ = r • (e.inv ≫ e.hom) z := by rw [e.hom.hom.map_smul, ModuleCat.comp_apply]
    _ = r • z := by rw [Iso.inv_hom_id, ModuleCat.id_apply]

/-- On `linearTorRight`, the scalar endomorphism `smulEnd R r` of the left module acts as scalar
multiplication by `r`. -/
theorem linearTorRight_map_smulEnd_right (n : ℕ) (F : ModCat.{w} C) (G : ModCat.{w} Cᵒᵖ) (r : R)
    (z : ((linearTorRight (C := C) R n).obj F).obj G) :
    ((linearTorRight (C := C) R n).map (smulEnd R r F)).app G z = r • z := by
  let e := ((linearTorIsoLinearTorRightFlip (C := C) R n).app G).app F
  have hnat := ((linearTorIsoLinearTorRightFlip (C := C) R n).hom.app G).naturality (smulEnd R r F)
  simp only [Functor.flip_obj_map] at hnat
  calc
    ((linearTorRight (C := C) R n).map (smulEnd R r F)).app G z
      = (e.inv ≫ e.hom ≫ ((linearTorRight (C := C) R n).map (smulEnd R r F)).app G) z := by
        rw [Iso.inv_hom_id_assoc]
    _ = (e.inv ≫ ((linearTor (C := C) R n).obj G).map (smulEnd R r F) ≫ e.hom) z := by
      dsimp only [e]
      rw [Iso.app_hom, Iso.app_hom, ← hnat]
    _ = e.hom (((linearTor (C := C) R n).obj G).map (smulEnd R r F) (e.inv z)) := by
      simp only [ConcreteCategory.comp_apply]
    _ = e.hom (r • e.inv z) := by rw [linearTor_map_smulEnd_right]
    _ = r • (e.inv ≫ e.hom) z := by rw [e.hom.hom.map_smul, ModuleCat.comp_apply]
    _ = r • z := by rw [Iso.inv_hom_id, ModuleCat.id_apply]

end ScalarAction

section CommRing

variable (S : Type*) [CommRing S] [Linear S C]

attribute [local instance] AdditiveFunctor.sourceLinear

/-- For a fixed right module, `linearTor` is `S`-linear in the left module. -/
instance (n : ℕ) (G : ModCat.{w} Cᵒᵖ) : ((linearTor (C := C) S n).obj G).Linear S :=
  (Functor.linear_iff S _).2 fun F r ↦ by
    apply ModuleCat.hom_ext
    ext z
    have h : r • 𝟙 F = smulEnd S r F := by
      simp [AdditiveFunctor.sourceLinear_smul_eq_comp_smulEnd]
    rw [h, ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
    exact linearTor_map_smulEnd_right S n G F r z

/-- `linearTor` is `S`-linear in the right module. -/
instance (n : ℕ) : (linearTor (C := C) S n).Linear S :=
  (Functor.linear_iff S _).2 fun G r ↦ by
    apply NatTrans.ext
    funext F
    apply ModuleCat.hom_ext
    ext z
    have h : r • 𝟙 G = smulEnd S r G := by
      simp [AdditiveFunctor.sourceLinear_smul_eq_comp_smulEnd]
    rw [h, NatTrans.app_smul, NatTrans.id_app, ModuleCat.hom_smul, LinearMap.smul_apply,
      ModuleCat.hom_id, LinearMap.id_apply]
    exact linearTor_map_smulEnd_left S n G F r z

/-- For a fixed left module, `linearTorRight` is `S`-linear in the right module. -/
instance (n : ℕ) (F : ModCat.{w} C) : ((linearTorRight (C := C) S n).obj F).Linear S :=
  (Functor.linear_iff S _).2 fun G r ↦ by
    apply ModuleCat.hom_ext
    ext z
    have h : r • 𝟙 G = smulEnd S r G := by
      simp [AdditiveFunctor.sourceLinear_smul_eq_comp_smulEnd]
    rw [h, ModuleCat.hom_smul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply]
    exact linearTorRight_map_smulEnd_left S n F G r z

/-- `linearTorRight` is `S`-linear in the left module. -/
instance (n : ℕ) : (linearTorRight (C := C) S n).Linear S :=
  (Functor.linear_iff S _).2 fun F r ↦ by
    apply NatTrans.ext
    funext G
    apply ModuleCat.hom_ext
    ext z
    have h : r • 𝟙 F = smulEnd S r F := by
      simp [AdditiveFunctor.sourceLinear_smul_eq_comp_smulEnd]
    rw [h, NatTrans.app_smul, NatTrans.id_app, ModuleCat.hom_smul, LinearMap.smul_apply,
      ModuleCat.hom_id, LinearMap.id_apply]
    exact linearTorRight_map_smulEnd_right S n F G r z

end CommRing

end TauCeti.ModCat
