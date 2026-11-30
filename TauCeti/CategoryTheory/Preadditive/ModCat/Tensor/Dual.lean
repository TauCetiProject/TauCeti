/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Dual
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Linear

import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-!
# The scalar-linear tensor–dual comparison

Linear maps out of the coend tensor product correspond to maps into the pointwise scalar
dual. The correspondence sends evaluation at a pure tensor to iterated evaluation. This
is the scalar-linear form of the comparison in Stenström, *Purity in functor categories*,
Theorem 1.

For an injective cogenerator of scalar modules, this comparison detects monomorphisms
after tensoring by extension of maps into the pointwise dual, as in Lambek,
*A module is flat if and only if its character module is injective*, pp. 239–241.
-/

public section

universe u v w

open CategoryTheory Opposite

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
  let b := linearTmulLinear R (G := G) (F := F) X
  let x' : G.moduleObj R (op (op X)) := x
  let y' : F.moduleObj R (op X) := y
  have hc := LinearMap.comp_apply (LinearMap.compRight R h.hom) b x'
  have hd := LinearMap.compRight_apply R h.hom (b x')
  exact (congrArg (fun g : F.moduleObj R (op X) →ₗ[R] E ↦ g y') hc).trans
    ((LinearMap.congr_fun hd y').trans (congrArg h (linearTmulLinear_apply R X x y)))

private noncomputable def tensorToDualApp (h : (T).obj G ⟶ E) (X : Cᵒᵖᵒᵖ) :
    G.obj.obj X ⟶ (D).obj.obj X :=
  AddCommGrpCat.ofHom <| ((dualValueIso R E F X).inv).hom.comp <|
    ModuleCat.homAddEquiv.symm.toAddMonoidHom.comp <|
      (linearTensorPairing R E h X.unop.unop).toAddMonoidHom

private lemma tensorToDualApp_apply (h : (T).obj G ⟶ E) (X : Cᵒᵖᵒᵖ)
    (x : G.obj.obj X) (y : F.moduleObj R X.unop) :
    (dualValueIso R E F X).hom (tensorToDualApp R E h X x) y =
      h (tmul X.unop.unop x y) := by
  have he := ConcreteCategory.congr_hom (dualValueIso R E F X).inv_hom_id
    (ModuleCat.ofHom (linearTensorPairing R E h X.unop.unop x))
  -- The inverse of the value isomorphism is applied to the bundled pairing in `tensorToDualApp`.
  have he' : (dualValueIso R E F X).hom (tensorToDualApp R E h X x) =
      ModuleCat.ofHom (linearTensorPairing R E h X.unop.unop x) := he
  rw [he']
  exact linearTensorPairing_apply R E h _ x y

omit [EssentiallySmall.{w} C] in
private lemma dualValue_hom_ext {X : Cᵒᵖᵒᵖ} {A : AddCommGrpCat.{w}}
    {f g : A ⟶ (D).obj.obj X}
    (h : ∀ (x : A) (y : F.moduleObj R X.unop),
      (dualValueIso R E F X).hom (f x) y = (dualValueIso R E F X).hom (g x) y) : f = g := by
  apply AddCommGrpCat.ext
  intro x
  apply (AddCommGrpCat.mono_iff_injective _).mp
    (inferInstance : Mono (dualValueIso R E F X).hom)
  exact ModuleCat.hom_ext (LinearMap.ext (h x))

private noncomputable def tensorToDual (h : (T).obj G ⟶ E) : G ⟶ D :=
  ObjectProperty.homMk
    { app X := tensorToDualApp R E h X
      naturality {X Y} f := by
        apply dualValue_hom_ext R E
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
    apply dualValue_hom_ext R E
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

private lemma mono_tensor_map_iff_mono_linearTensor_map (i : G ⟶ G') :
    Mono ((tensor.map i).app F) ↔ Mono ((T).map i) := by
  rw [AddCommGrpCat.mono_iff_injective, ModuleCat.mono_iff_injective]
  have hmap (z : (T).obj G) : (T).map i z = (tensor.map i).app F z :=
    linearTensor_flip_map_hom_apply R F i z
  constructor
  · intro h x y hxy
    exact h ((hmap x).symm.trans (hxy.trans (hmap y)))
  · intro h x y hxy
    exact h ((hmap x).trans (hxy.trans (hmap y).symm))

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

end TauCeti.ModCat
