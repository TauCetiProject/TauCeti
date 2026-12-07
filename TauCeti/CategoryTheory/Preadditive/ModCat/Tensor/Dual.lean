/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.CategoryTheory.Linear.Yoneda
public import TauCeti.CategoryTheory.Preadditive.ModCat.Dual
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Linear

/-!
# The scalar-linear tensor–dual comparison

Linear maps out of the coend tensor product correspond to maps into the pointwise scalar
dual (`TauCeti.ModCat.linearTensorDualHomEquiv`), upgrading to an `R`-linear equivalence
(`TauCeti.ModCat.linearTensorDualLinearEquiv`) and a natural isomorphism of representable
functors (`TauCeti.ModCat.linearTensorDualNatIso`, natural in the left module via
`TauCeti.ModCat.linearTensorDualNatIso_naturality_left`). The correspondence sends evaluation
at a pure tensor to iterated evaluation. This is the scalar-linear form of the comparison in
Stenström, *Purity in functor categories*, Theorem 1.

For an injective cogenerator of scalar modules, this comparison detects monomorphisms
after tensoring by extension of maps into the pointwise dual, as in Lambek,
*A module is flat if and only if its character module is injective*, pp. 239–241.
-/

public section

universe u v w

open CategoryTheory Category Opposite
open scoped TauCeti.ModCat

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [EssentiallySmall.{w} C]
variable (R : Type*) [CommRing R] [Linear R C] (E : ModuleCat.{w} R)
variable {F : ModCat.{w} C} {G G' : ModCat.{w} Cᵒᵖ}

local notation "T" => (Functor.obj (Functor.flip (linearTensor R)) F)
local notation "D" => (Functor.obj (dual R E) (op F))

private noncomputable def linearTensorPairing (h : (T).obj G ⟶ E) (X : C) :
    G.moduleObj R (op (op X)) →ₗ[R] F.moduleObj R (op X) →ₗ[R] E :=
  (LinearMap.compRight R h.hom).comp (linearTmulLinear R X)

private lemma linearTensorPairing_apply (h : (T).obj G ⟶ E) (X : C)
    (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    linearTensorPairing R E h X x y = h (tmul X x y) := by
  -- The module values have the same carriers as the abelian-group values. Simplification
  -- by `LinearMap.comp_apply` does not match across these presentations of the carriers.
  calc
    _ = h (linearTmulLinear R X x y) := rfl
    _ = _ := congrArg h (linearTmulLinear_apply R X x y)

private noncomputable def tensorToDualApp (h : (T).obj G ⟶ E) (X : Cᵒᵖᵒᵖ) :
    G.obj.obj X ⟶ (D).obj.obj X :=
  AddCommGrpCat.ofHom <| ((dualValueIso R E F X).inv).hom.comp <|
    ModuleCat.homAddEquiv.symm.toAddMonoidHom.comp <|
      (linearTensorPairing R E h X.unop.unop).toAddMonoidHom

private lemma tensorToDualApp_apply_eq (h : (T).obj G ⟶ E) (X : Cᵒᵖᵒᵖ)
    (x : G.obj.obj X) :
    tensorToDualApp R E h X x =
      (dualValueIso R E F X).inv (ConcreteCategory.ofHom (C := ModuleCat R)
        (linearTensorPairing R E h X.unop.unop x)) :=
  rfl

private lemma tensorToDualApp_apply (h : (T).obj G ⟶ E) (X : Cᵒᵖᵒᵖ)
    (x : G.obj.obj X) (y : F.moduleObj R X.unop) :
    (dualValueIso R E F X).hom (tensorToDualApp R E h X x) y =
      h (tmul X.unop.unop x y) := by
  rw [tensorToDualApp_apply_eq, ← ConcreteCategory.comp_apply, Iso.inv_hom_id,
    ConcreteCategory.id_apply]
  exact linearTensorPairing_apply R E h _ x y

private noncomputable def tensorToDual (h : (T).obj G ⟶ E) : G ⟶ D :=
  ObjectProperty.homMk
    { app X := tensorToDualApp R E h X
      naturality {X Y} f := by
        apply dual_obj_obj_hom_ext R E
        intro x y
        simp only [ConcreteCategory.comp_apply]
        rw [dual_obj_map_apply R E F f]
        exact (tensorToDualApp_apply R E h Y _ y).trans
          ((congrArg h (tmul_balance f.unop.unop x y)).trans
            (tensorToDualApp_apply R E h X x _).symm) }

omit [EssentiallySmall.{w} C] in
private def dualPairing (k : G ⟶ D) (X : C) :
    G.moduleObj R (op (op X)) →ₗ[R] F.moduleObj R (op X) →ₗ[R] E where
  toFun x := ((dualValueIso R E F (op (op X))).hom (k.hom.app (op (op X)) x)).hom
  map_add' x x' := by
    let f : G.obj.obj (op (op X)) →+ (F.moduleObj R (op X) ⟶ E) :=
      (k.hom.app (op (op X)) ≫ (dualValueIso R E F (op (op X))).hom).hom
    exact congrArg ModuleCat.Hom.hom (f.map_add x x')
  map_smul' r x := by
    rw [RingHom.id_apply]
    apply LinearMap.ext
    intro y
    let a := k.hom.app (op (op X))
    let e := (dualValueIso R E F (op (op X))).hom
    let φ := e (a x)
    let f : op (op X) ⟶ op (op X) := r • 𝟙 _
    have hg : r • x = G.obj.map f x := AdditiveFunctor.moduleObj_smul R G _ r x
    have hn := k.hom.naturality_apply f (x : G.obj.obj (op (op X)))
    have hd := dual_obj_map_apply R E F f (a x)
    have hf : f.unop = r • 𝟙 (op X) := by simp [f, Linear.unop_smul]
    calc
      _ = e (a (G.obj.map f x)) y :=
        congrArg (fun z ↦ e (a z) y) hg
      _ = e (((dual R E).obj (op F)).obj.map f (a x)) y :=
        congrArg (fun z ↦ e z y) hn
      _ = ((F.liftToModuleCat R).map f.unop ≫ φ) y :=
        congrArg (fun g : F.moduleObj R (op X) ⟶ E ↦ g y) hd
      _ = φ ((F.liftToModuleCat R).map f.unop y) := ModuleCat.comp_apply _ _ y
      _ = φ (r • y) := by
        rw [hf]
        exact congrArg φ (AdditiveFunctor.moduleObj_smul R F (op X) r y).symm
      _ = _ := φ.hom.map_smul r y

private noncomputable def dualToTensor (k : G ⟶ D) : (T).obj G ⟶ E :=
  linearTensorDesc R (dualPairing R E k) fun X Y f x y ↦ by
    let e := (dualValueIso R E F (op (op Y))).hom
    let φ := (dualValueIso R E F (op (op X))).hom (k.hom.app (op (op X)) x)
    have h := k.hom.naturality_apply f.op.op x
    have hd := dual_obj_map_apply R E F f.op.op (k.hom.app (op (op X)) x)
    exact ((congrArg (fun a ↦ e a y) h).trans
      (congrArg (fun g : F.moduleObj R (op Y) ⟶ E ↦ g y) hd)).trans
      (ModuleCat.comp_apply ((F.liftToModuleCat R).map f.op) φ y)

private lemma dualToTensor_tmul (k : G ⟶ D) (X : C)
    (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    dualToTensor R E k (tmul X x y) =
      (dualValueIso R E F (op (op X))).hom (k.hom.app (op (op X)) x) y :=
  linearTensorDesc_tmul R _ _ X x y

/-- Linear maps out of the coend tensor correspond to maps into the scalar dual of the left
module. -/
noncomputable def linearTensorDualHomEquiv :
    ((T).obj G ⟶ E) ≃ (G ⟶ D) where
  toFun := tensorToDual R E
  invFun := dualToTensor R E
  left_inv h := linearTensor_hom_ext R fun X x y ↦
    (dualToTensor_tmul R E _ X x y).trans (tensorToDualApp_apply R E h _ x y)
  right_inv k := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    apply dual_obj_obj_hom_ext R E
    intro x y
    exact (tensorToDualApp_apply R E (dualToTensor R E k) X x y).trans
      (dualToTensor_tmul R E k X.unop.unop x y)

/-- Currying evaluates the corresponding linear map on the pure tensor of the two inputs. -/
@[simp↓]
theorem linearTensorDualHomEquiv_apply (h : (T).obj G ⟶ E) (X : C)
    (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    (dualValueIso R E F (op (op X))).hom
      ((linearTensorDualHomEquiv R E h).hom.app (op (op X)) x) y = h (tmul X x y) :=
  tensorToDualApp_apply R E h _ x y

/-- Uncurrying evaluates a map into the scalar dual on the two factors of a pure tensor. -/
@[simp↓]
theorem linearTensorDualHomEquiv_symm_tmul (k : G ⟶ D) (X : C)
    (x : G.obj.obj (op (op X))) (y : F.obj.obj (op X)) :
    (linearTensorDualHomEquiv R E).symm k (tmul X x y) =
      (dualValueIso R E F (op (op X))).hom (k.hom.app (op (op X)) x) y :=
  dualToTensor_tmul R E k X x y

/-- The tensor–dual comparison commutes with precomposition in the right module. -/
@[simp↓]
theorem linearTensorDualHomEquiv_symm_naturality (i : G ⟶ G') (k : G' ⟶ D) :
    (linearTensorDualHomEquiv R E).symm (i ≫ k) =
      (T).map i ≫ (linearTensorDualHomEquiv R E).symm k := by
  apply linearTensor_hom_ext R
  intro X x y
  let h := (linearTensorDualHomEquiv R E).symm k
  let x' := i.hom.app (op (op X)) x
  calc
    _ = (dualValueIso R E F (op (op X))).hom (k.hom.app (op (op X)) x') y :=
      linearTensorDualHomEquiv_symm_tmul R E (i ≫ k) X x y
    _ = h (tmul X x' y) := (linearTensorDualHomEquiv_symm_tmul R E k X x' y).symm
    _ = h ((T).map i (tmul X x y)) := (congrArg h
      ((linearTensor_flip_map_hom_apply R F i (tmul X x y)).trans
        (tensor_map_app_tmul i F X x y))).symm
    _ = _ := (ModuleCat.comp_apply _ _ _).symm

/-- Currying a linear map after precomposition by a tensor map gives precomposition
by the original morphism of right modules. -/
@[simp↓]
theorem linearTensorDualHomEquiv_naturality (i : G ⟶ G') (h : (T).obj G' ⟶ E) :
    linearTensorDualHomEquiv R E ((T).map i ≫ h) = i ≫ linearTensorDualHomEquiv R E h := by
  apply (linearTensorDualHomEquiv R E (F := F) (G := G)).symm.injective
  simp only [linearTensorDualHomEquiv_symm_naturality, Equiv.symm_apply_apply]

/-- If tensoring a morphism gives a monomorphism, every map into the scalar dual with
injective coefficients extends along the morphism. -/
theorem surjective_comp_dual_of_mono [Injective E] (i : G ⟶ G')
    [Mono ((tensor.map i).app F)] : Function.Surjective (fun k : G' ⟶ D ↦ i ≫ k) := by
  have := (mono_tensor_map_iff_mono_linearTensor_map R i).mp
    (inferInstance : Mono ((tensor.map i).app F))
  let e (H : ModCat.{w} Cᵒᵖ) := linearTensorDualHomEquiv R E (F := F) (G := H)
  intro k
  let g := Injective.factorThru ((e G).symm k) ((T).map i)
  refine ⟨e G' g, (e G).symm.injective ?_⟩
  rw [linearTensorDualHomEquiv_symm_naturality, Equiv.symm_apply_apply]
  exact Injective.comp_factorThru _ _

/-- Tensoring a morphism with the left module gives a monomorphism exactly when every map into
its scalar dual extends along that morphism, for injective cogenerator coefficients. -/
theorem mono_tensor_map_iff_surjective_comp_dual [Injective E] (hE : IsCoseparator E)
    (i : G ⟶ G') :
    Mono ((tensor.map i).app F) ↔ Function.Surjective (fun k : G' ⟶ D ↦ i ≫ k) := by
  refine ⟨fun _ ↦ surjective_comp_dual_of_mono R E i, fun h ↦
    (mono_tensor_map_iff_mono_linearTensor_map R i).mpr ?_⟩
  let e (H : ModCat.{w} Cᵒᵖ) := linearTensorDualHomEquiv R E (F := F) (G := H)
  constructor
  intro Z f g hfg
  apply hE.def f g
  intro k
  obtain ⟨l, hl⟩ := h (e G k)
  have hk : k = (T).map i ≫ (e G').symm l := by
    simpa only [e, Equiv.symm_apply_apply, linearTensorDualHomEquiv_symm_naturality] using
      congrArg (e G).symm hl.symm
  rw [hk]
  simpa only [Category.assoc] using congrArg (fun a ↦ a ≫ (e G').symm l) hfg

section LinearEquiv

private lemma linearTensorDualHomEquiv_symm_smul (F : ModCat.{w} C) (G : ModCat.{w} Cᵒᵖ) (r : R)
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

private noncomputable def dualToTensorLinearEquiv (F : ModCat.{w} C) (G : ModCat.{w} Cᵒᵖ) :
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
    exact linearTensorDualHomEquiv_symm_smul R E F G r k

/-- The `R`-linear upgrade of `linearTensorDualHomEquiv`: linear maps out of the coend tensor
correspond `R`-linearly to morphisms into the pointwise scalar dual. -/
noncomputable def linearTensorDualLinearEquiv (F : ModCat.{w} C) (G : ModCat.{w} Cᵒᵖ) :
    (((linearTensor (C := C) R).obj G).obj F ⟶ E) ≃ₗ[R]
      (G ⟶ (dual (C := C) R E).obj (op F)) :=
  (dualToTensorLinearEquiv R E F G).symm

/-- `linearTensorDualLinearEquiv` has the same underlying map as `linearTensorDualHomEquiv`. -/
@[simp]
theorem linearTensorDualLinearEquiv_apply (F : ModCat.{w} C) (G : ModCat.{w} Cᵒᵖ)
    (h : ((linearTensor (C := C) R).obj G).obj F ⟶ E) :
    linearTensorDualLinearEquiv R E F G h = linearTensorDualHomEquiv R E h :=
  (rfl)

/-- The inverse of `linearTensorDualLinearEquiv` is `(linearTensorDualHomEquiv R E).symm`. -/
@[simp]
theorem linearTensorDualLinearEquiv_symm_apply (F : ModCat.{w} C) (G : ModCat.{w} Cᵒᵖ)
    (k : G ⟶ (dual (C := C) R E).obj (op F)) :
    (linearTensorDualLinearEquiv R E F G).symm k = (linearTensorDualHomEquiv R E).symm k :=
  (rfl)

/-- The tensor–dual correspondence is natural in the left module `F`. -/
@[simp↓]
theorem linearTensorDualHomEquiv_naturality_left {F F' : ModCat.{w} C} (f : F ⟶ F')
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

/-- Natural isomorphism `Hom_R(- ⊗_C F, E) ≅ Hom(-, F^E)` (lifted to the hom universe of
`ModCat Cᵒᵖ`) obtained from the `R`-linear tensor–dual adjunction. -/
noncomputable def linearTensorDualNatIso (F : ModCat.{w} C) :
    ((linearTensor (C := C) R).flip.obj F).op ⋙
        (linearYoneda R (ModuleCat.{w} R)).obj E ⋙
        ModuleCat.uliftFunctor.{u, w} R ≅
      (linearYoneda R (ModCat.{w} Cᵒᵖ)).obj ((dual (C := C) R E).obj (op F)) :=
  NatIso.ofComponents
    (fun G ↦ (ULift.moduleEquiv ≪≫ₗ linearTensorDualLinearEquiv R E F G.unop).toModuleIso)
    fun {G₁ G₂} g ↦ by
      ext ⟨h⟩
      exact linearTensorDualHomEquiv_naturality R E g.unop h

/-- On each right module `G`, `linearTensorDualNatIso` applies `linearTensorDualHomEquiv`. -/
theorem linearTensorDualNatIso_hom_app_apply (F : ModCat.{w} C) (G : ModCat.{w} Cᵒᵖ)
    (h : ((linearTensor (C := C) R).flip.obj F).obj G ⟶ E) :
    (linearTensorDualNatIso (C := C) R E F).hom.app (op G) (ULift.up h) =
      linearTensorDualHomEquiv R E h :=
  (rfl)

/-- Naturality of `linearTensorDualNatIso` in the left module `F`. -/
theorem linearTensorDualNatIso_naturality_left {F F' : ModCat.{w} C} (f : F ⟶ F') :
    Functor.whiskerRight (NatTrans.op ((linearTensor (C := C) R).flip.map f))
        ((linearYoneda R (ModuleCat.{w} R)).obj E ⋙ ModuleCat.uliftFunctor.{u, w} R) ≫
        (linearTensorDualNatIso (C := C) R E F).hom =
      (linearTensorDualNatIso (C := C) R E F').hom ≫
        (linearYoneda R (ModCat.{w} Cᵒᵖ)).map ((dual (C := C) R E).map f.op) := by
  apply NatTrans.ext
  funext G
  ext ⟨h⟩
  exact linearTensorDualHomEquiv_naturality_left R E f G.unop h

end LinearEquiv

end TauCeti.ModCat
