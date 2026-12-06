/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.FunctorCocycle
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.ExternalProduct
import Mathlib.Algebra.Category.Grp.Preadditive
import TauCeti.Algebra.Homology.Ext.SignComm
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-!
# Tensor product of functor 1-cocycles and projections on external products

For 1-cocycles `D₁ : TauCeti.FunctorCocycle F₁ G₁` and `D₂ : TauCeti.FunctorCocycle F₂ G₂` on
functors `C ⥤ AddCommGrpCat`, `TauCeti.FunctorCocycle.tensor D₁ D₂` is the 1-cocycle
`F₁ ⊗ F₂ ⟶ (G₁ ⊗ F₂) ⊞ (F₁ ⊗ G₂)` with coordinates `D₁(f) ⊗ F₂(f)` and `F₁(f) ⊗ D₂(f)`.
Projecting `externalProduct x y ≫ (D₁.tensor D₂).totalExtClass` to either summand applies `D₁`
to `x` or `(-1) ^ a • D₂` to `y`.

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026
Anthropic, PBC), `src/Lib/PadicComparison/HodgeTate/Map.lean`.
-/

public section

open CategoryTheory Limits Abelian TensorProduct
open AddCommGrpCat hiding epi_iff_surjective mono_iff_injective
universe t w v u
namespace TauCeti.FunctorCocycle
variable {C : Type u} [Category.{v} C] {F₁ G₁ F₂ G₂ : C ⥤ AddCommGrpCat.{w}}
local notation "T" => objectwiseTensor C

/-- Tensoring on the left with a fixed abelian group `A` as an endofunctor of `AddCommGrpCat`. -/
private noncomputable def tensorLeft (A : AddCommGrpCat.{w}) :
    AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} where
  obj B := AddCommGrpCat.of (A ⊗[ℤ] B)
  map f := ofHom (TensorProduct.map (LinearMap.id (R := ℤ) (M := A)) f.hom.toIntLinearMap)
  map_id _ := tensor_hom_ext fun _ _ ↦ by simp
  map_comp _ _ := tensor_hom_ext fun _ _ ↦ by simp

-- The `show (tensorLeft A).obj X from a ⊗ₜ x` ascription is required so downstream `rw`
-- steps (which check types at `implicit` transparency) match `ConcreteCategory.hom` on
-- `(tensorLeft A).obj X`; it uses the definitional equality
-- `(tensorLeft A).obj X = AddCommGrpCat.of (A ⊗[ℤ] X)`.
private lemma tensorLeft_hom_ext {A X Y : AddCommGrpCat.{w}} {f g : (tensorLeft A).obj X ⟶ Y}
    (h : ∀ (a : A) (x : X),
      f (show (tensorLeft A).obj X from a ⊗ₜ x) = g (show (tensorLeft A).obj X from a ⊗ₜ x)) :
    f = g :=
  tensor_hom_ext h

-- Uses the definitional equality `(tensorLeft A).obj X = AddCommGrpCat.of (A ⊗[ℤ] X)` so `rw`
-- sees a term of type `↑((tensorLeft A).obj X)` under `implicit` transparency.
private lemma tensorLeft_map_tmul (A : AddCommGrpCat.{w}) {X Y : AddCommGrpCat.{w}} (f : X ⟶ Y)
    (a : A) (x : X) :
    (tensorLeft A).map f (show (tensorLeft A).obj X from a ⊗ₜ x) = a ⊗ₜ f x :=
  rfl

private instance (A : AddCommGrpCat.{w}) : (tensorLeft A).Additive where
  map_add := tensorLeft_hom_ext fun _ _ ↦ by
    rw [AddCommGrpCat.hom_add_apply, tensorLeft_map_tmul, tensorLeft_map_tmul, tensorLeft_map_tmul,
      AddCommGrpCat.hom_add_apply, tmul_add]
    -- `AddCommGrpCat.hom_add_apply` and `TensorProduct` addition agree definitionally across
    -- `AddCommGrpCat.ofHom` and `AddMonoidHom.toIntLinearMap`.
    rfl

/-- Evaluating a short complex after objectwise left-tensoring with `K` agrees with applying
`tensorLeft (K.obj c)` to the evaluated short complex. -/
private lemma map_objectwiseTensor_evaluation (S : ShortComplex (C ⥤ AddCommGrpCat.{w}))
    (K : C ⥤ AddCommGrpCat.{w}) (c : C) :
    (S.map ((T).obj K)).map ((evaluation C AddCommGrpCat.{w}).obj c) =
      (S.map ((evaluation C AddCommGrpCat.{w}).obj c)).map (tensorLeft (K.obj c)) :=
  rfl

/-- Tensoring `D₂.extension` on the left with any `K` is short exact, since `D₂.extension` splits
objectwise. -/
theorem shortExact_objectwiseTensor_extension (D₂ : FunctorCocycle F₂ G₂)
    (K : C ⥤ AddCommGrpCat.{w}) : (D₂.extension.map ((T).obj K)).ShortExact := by
  refine ShortComplex.shortExact_of_forall_evaluation _ fun c ↦ ?_
  have hs := D₂.shortExact_extension.map_of_exact ((evaluation C AddCommGrpCat.{w}).obj c)
  let spl := ShortComplex.Splitting.ofExactOfSection _ hs.exact (D₂.extensionInr c)
    (D₂.extensionInr_comp_extensionSnd c) hs.mono_f
  rw [map_objectwiseTensor_evaluation]
  exact (spl.map (tensorLeft (K.obj c))).shortExact

private lemma add_inl_inr_app_comp_fst {X Y₁ Y₂ : C ⥤ AddCommGrpCat.{w}} {c d : C}
    (u : X.obj c ⟶ Y₁.obj d) (v : X.obj c ⟶ Y₂.obj d) :
    (u ≫ (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂).app d + v ≫ (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂).app d) ≫
      (biprod.fst : Y₁ ⊞ Y₂ ⟶ Y₁).app d = u := by
  simp only [Preadditive.add_comp, Category.assoc, ← NatTrans.comp_app, biprod.inl_fst,
    biprod.inr_fst, NatTrans.id_app, Limits.zero_app, Category.comp_id, Limits.comp_zero, add_zero]

private lemma add_inl_inr_app_comp_snd {X Y₁ Y₂ : C ⥤ AddCommGrpCat.{w}} {c d : C}
    (u : X.obj c ⟶ Y₁.obj d) (v : X.obj c ⟶ Y₂.obj d) :
    (u ≫ (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂).app d + v ≫ (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂).app d) ≫
      (biprod.snd : Y₁ ⊞ Y₂ ⟶ Y₂).app d = v := by
  simp only [Preadditive.add_comp, Category.assoc, ← NatTrans.comp_app, biprod.inl_snd,
    biprod.inr_snd, NatTrans.id_app, Limits.zero_app, Category.comp_id, Limits.comp_zero, zero_add]

private lemma add_inl_inr_cocycle_comp {X Y₁ Y₂ : C ⥤ AddCommGrpCat.{w}} {c d e : C}
    (f : c ⟶ d) (g : d ⟶ e) (u₁ : X.obj c ⟶ Y₁.obj d) (v₁ : X.obj c ⟶ Y₂.obj d)
    (u₂ : X.obj d ⟶ Y₁.obj e) (v₂ : X.obj d ⟶ Y₂.obj e) :
    (u₁ ≫ Y₁.map g + X.map f ≫ u₂) ≫ (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂).app e +
      (v₁ ≫ Y₂.map g + X.map f ≫ v₂) ≫ (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂).app e =
    (u₁ ≫ (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂).app d + v₁ ≫ (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂).app d) ≫
      (Y₁ ⊞ Y₂).map g +
    X.map f ≫
      (u₂ ≫ (biprod.inl : Y₁ ⟶ Y₁ ⊞ Y₂).app e + v₂ ≫ (biprod.inr : Y₂ ⟶ Y₁ ⊞ Y₂).app e) := by
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, NatTrans.naturality]
  abel

private noncomputable def objectwiseTensorMap {A B A' B' : C ⥤ AddCommGrpCat.{w}} {c d : C}
    (u : A.obj c ⟶ A'.obj d) (v : B.obj c ⟶ B'.obj d) :
    (((T).obj A).obj B).obj c ⟶ (((T).obj A').obj B').obj d :=
  ofHom (TensorProduct.map u.hom.toIntLinearMap v.hom.toIntLinearMap)

-- The `show (((T).obj A).obj B).obj c from a ⊗ₜ b` ascriptions are required so downstream `rw`
-- steps (at `implicit` transparency) see elements of `↑(((T).obj A).obj B).obj c` rather than
-- bare `A.obj c ⊗[ℤ] B.obj c`; they use the definitional equality
-- `(((T).obj A).obj B).obj c = AddCommGrpCat.of (A.obj c ⊗[ℤ] B.obj c)`.
private lemma objectwiseTensorMap_tmul {A B A' B' : C ⥤ AddCommGrpCat.{w}} {c d : C}
    (u : A.obj c ⟶ A'.obj d) (v : B.obj c ⟶ B'.obj d) (a : A.obj c) (b : B.obj c) :
    objectwiseTensorMap u v (show (((T).obj A).obj B).obj c from a ⊗ₜ b) =
      (show (((T).obj A').obj B').obj d from u a ⊗ₜ v b) :=
  rfl

-- Same `implicit`-transparency ascription via
-- `(((T).obj A).obj B).obj c = AddCommGrpCat.of (A.obj c ⊗[ℤ] B.obj c)`.
private lemma objectwiseTensor_obj_hom_ext {A B : C ⥤ AddCommGrpCat.{w}} {c : C}
    {X : AddCommGrpCat.{w}} {f g : (((T).obj A).obj B).obj c ⟶ X}
    (h : ∀ (a : A.obj c) (b : B.obj c),
      f (show (((T).obj A).obj B).obj c from a ⊗ₜ b) =
        g (show (((T).obj A).obj B).obj c from a ⊗ₜ b)) : f = g :=
  tensor_hom_ext h

private lemma tensorMap_add_comp {A B A' B' : C ⥤ AddCommGrpCat.{w}} {c d e : C}
    (f : c ⟶ d) (g : d ⟶ e)
    (u : A.obj c ⟶ A'.obj e) (u₁ : A.obj c ⟶ A'.obj d) (u₂ : A.obj d ⟶ A'.obj e)
    (v : B.obj c ⟶ B'.obj e) (v₁ : B.obj c ⟶ B'.obj d) (v₂ : B.obj d ⟶ B'.obj e)
    (h : ∀ (a : A.obj c) (b : B.obj c),
      u a ⊗ₜ[ℤ] v b = A'.map g (u₁ a) ⊗ₜ[ℤ] B'.map g (v₁ b) +
        u₂ (A.map f a) ⊗ₜ[ℤ] v₂ (B.map f b)) :
    objectwiseTensorMap (A := A) (B := B) (A' := A') (B' := B') u v =
      objectwiseTensorMap u₁ v₁ ≫ (((T).obj A').obj B').map g +
      (((T).obj A).obj B).map f ≫ objectwiseTensorMap u₂ v₂ :=
  objectwiseTensor_obj_hom_ext fun a b ↦ by
    rw [AddCommGrpCat.hom_add_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      objectwiseTensorMap_tmul, objectwiseTensorMap_tmul, objectwiseTensor.obj_obj_map_tmul,
      objectwiseTensor.obj_obj_map_tmul, objectwiseTensorMap_tmul]
    exact h a b

variable (D₁ : FunctorCocycle F₁ G₁) (D₂ : FunctorCocycle F₂ G₂)

/-- The tensor product of `D₁` and `D₂`: a 1-cocycle `F₁ ⊗ F₂ ⟶ (G₁ ⊗ F₂) ⊞ (F₁ ⊗ G₂)` with
coordinates `D₁.component f ⊗ F₂.map f` and `F₁.map f ⊗ D₂.component f`. -/
noncomputable def tensor :
    FunctorCocycle (((T).obj F₁).obj F₂) ((((T).obj G₁).obj F₂) ⊞ (((T).obj F₁).obj G₂)) where
  component {c d} f :=
    objectwiseTensorMap (D₁.component f) (F₂.map f) ≫
      (biprod.inl : ((T).obj G₁).obj F₂ ⟶ _).app d +
    objectwiseTensorMap (F₁.map f) (D₂.component f) ≫
      (biprod.inr : ((T).obj F₁).obj G₂ ⟶ _).app d
  cocycle_comp {c d e} f g := by
    have h₁ := tensorMap_add_comp (A := F₁) (B := F₂) (A' := G₁) (B' := F₂) f g
      (D₁.component (f ≫ g)) (D₁.component f) (D₁.component g)
      (F₂.map (f ≫ g)) (F₂.map f) (F₂.map g) fun a b ↦ by
        simp [D₁.cocycle_comp, add_tmul]
    have h₂ := tensorMap_add_comp (A := F₁) (B := F₂) (A' := F₁) (B' := G₂) f g
      (F₁.map (f ≫ g)) (F₁.map f) (F₁.map g)
      (D₂.component (f ≫ g)) (D₂.component f) (D₂.component g) fun a b ↦ by
        simp [D₂.cocycle_comp, tmul_add]
    exact (congrArg₂ (· + ·) (congrArg (· ≫ _) h₁) (congrArg (· ≫ _) h₂)).trans
      (add_inl_inr_cocycle_comp (X := ((T).obj F₁).obj F₂) (Y₁ := ((T).obj G₁).obj F₂)
        (Y₂ := ((T).obj F₁).obj G₂) f g _ _ _ _)

/-- The component of `D₁.tensor D₂` on a morphism `f`. -/
theorem tensor_component {c d : C} (f : c ⟶ d) :
    (D₁.tensor D₂).component f =
      ofHom (TensorProduct.map (D₁.component f).hom.toIntLinearMap (F₂.map f).hom.toIntLinearMap) ≫
        (biprod.inl : ((T).obj G₁).obj F₂ ⟶ _).app d +
      ofHom (TensorProduct.map (F₁.map f).hom.toIntLinearMap (D₂.component f).hom.toIntLinearMap) ≫
        (biprod.inr : ((T).obj F₁).obj G₂ ⟶ _).app d := by
  rfl

/-- Projecting the component of `D₁.tensor D₂` to the first summand `G₁ ⊗ F₂` gives
`D₁.component f ⊗ F₂.map f`. -/
@[reassoc (attr := simp)]
theorem tensor_component_comp_fst {c d : C} (f : c ⟶ d) :
    (D₁.tensor D₂).component f ≫
        (biprod.fst : (((T).obj G₁).obj F₂) ⊞ (((T).obj F₁).obj G₂) ⟶ _).app d =
      ofHom (TensorProduct.map (D₁.component f).hom.toIntLinearMap
        (F₂.map f).hom.toIntLinearMap) :=
  add_inl_inr_app_comp_fst _ _

/-- Projecting the component of `D₁.tensor D₂` to the second summand `F₁ ⊗ G₂` gives
`F₁.map f ⊗ D₂.component f`. -/
@[reassoc (attr := simp)]
theorem tensor_component_comp_snd {c d : C} (f : c ⟶ d) :
    (D₁.tensor D₂).component f ≫
        (biprod.snd : (((T).obj G₁).obj F₂) ⊞ (((T).obj F₁).obj G₂) ⟶ _).app d =
      ofHom (TensorProduct.map (F₁.map f).hom.toIntLinearMap
        (D₂.component f).hom.toIntLinearMap) :=
  add_inl_inr_app_comp_snd _ _

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- Projecting `(D₁.tensor D₂).extClass` to `G₁ ⊗ F₂` gives `D₁.extClass` tensored on the right
with `F₂`. -/
@[simp]
theorem tensor_extClass_comp_fst [F₂.HasFlatValues] :
    (D₁.tensor D₂).extClass.comp (Ext.mk₀ biprod.fst) (add_zero 1) =
      D₁.extClass.mapExactFunctor ((T).flip.obj F₂) := by
  have h := (D₁.tensor D₂).extClass_comp_mk₀
    (D₁.shortExact_extension.map_of_exact ((T).flip.obj F₂)) (𝟙 _) biprod.fst
    (fun c ↦ objectwiseTensorMap (A := F₁) (B := F₂) (A' := D₁.extension.X₂) (B' := F₂)
      (D₁.extensionInr c) (𝟙 (F₂.obj c)))
    (fun c ↦ objectwiseTensor_obj_hom_ext fun a b ↦ by
      rw [ConcreteCategory.comp_apply, objectwiseTensorMap_tmul]
      exact (objectwiseTensor.map_app_app_tmul D₁.extensionSnd F₂ c _ b).trans
        (congrArg (· ⊗ₜ[ℤ] b) (ConcreteCategory.congr_hom (D₁.extensionInr_comp_extensionSnd c) a)))
    (fun {c d} f ↦ by
      rw [← Category.assoc, tensor_component_comp_fst]
      exact objectwiseTensor_obj_hom_ext fun a b ↦
        (congrArg (· ⊗ₜ[ℤ] F₂.map f b)
          (ConcreteCategory.congr_hom (D₁.extensionInr_comp_map f) a)).trans (add_tmul _ _ _))
  simpa only [Ext.mk₀_id_comp, extClass_def, Ext.mapExactFunctor_extClass] using h

/-- Projecting `(D₁.tensor D₂).totalExtClass` to `G₁ ⊗ F₂` gives `D₁.totalExtClass` tensored on
the right with `F₂`. -/
theorem tensor_totalExtClass_comp_fst [F₂.HasFlatValues] :
    TotalExt.comp (D₁.tensor D₂).totalExtClass (TotalExt.mk₀ biprod.fst) =
      TotalExt.map ((T).flip.obj F₂) D₁.totalExtClass := by
  simp only [totalExtClass_def, TotalExt.mk₀, TotalExt.comp_of_of _ _ (add_zero 1),
    tensor_extClass_comp_fst, Functor.flip_obj_obj, TotalExt.map_of]

/-- Projecting `(D₁.tensor D₂).extClass` to `F₁ ⊗ G₂` gives the extension class of
`D₂.extension` tensored on the left with `F₁`. -/
@[simp]
theorem tensor_extClass_comp_snd :
    (D₁.tensor D₂).extClass.comp (Ext.mk₀ biprod.snd) (add_zero 1) =
      (shortExact_objectwiseTensor_extension D₂ F₁).extClass := by
  have h := (D₁.tensor D₂).extClass_comp_mk₀ (shortExact_objectwiseTensor_extension D₂ F₁)
    (𝟙 _) biprod.snd
    (fun c ↦ objectwiseTensorMap (A := F₁) (B := F₂) (A' := F₁) (B' := D₂.extension.X₂)
      (𝟙 (F₁.obj c)) (D₂.extensionInr c))
    (fun c ↦ objectwiseTensor_obj_hom_ext fun a b ↦ by
      rw [ConcreteCategory.comp_apply, objectwiseTensorMap_tmul]
      exact (objectwiseTensor.obj_map_app_tmul F₁ D₂.extensionSnd c a _).trans
        (congrArg (a ⊗ₜ[ℤ] ·) (ConcreteCategory.congr_hom (D₂.extensionInr_comp_extensionSnd c) b)))
    (fun {c d} f ↦ by
      rw [← Category.assoc, tensor_component_comp_snd]
      exact objectwiseTensor_obj_hom_ext fun a b ↦
        (congrArg (F₁.map f a ⊗ₜ[ℤ] ·)
          (ConcreteCategory.congr_hom (D₂.extensionInr_comp_map f) b)).trans (tmul_add _ _ _))
  simpa only [Ext.mk₀_id_comp] using h

/-- Projecting `externalProduct x y ≫ (D₁.tensor D₂).totalExtClass` to `G₁ ⊗ F₂` applies
`D₁.totalExtClass` to `x`. -/
theorem externalProduct_comp_tensor_fst {M N : C ⥤ AddCommGrpCat.{w}} [M.HasFlatValues]
    [F₂.HasFlatValues] (x : TotalExt.{t} M F₁) (y : TotalExt.{t} N F₂) :
    TotalExt.comp (TotalExt.comp (TotalExt.externalProduct x y) (D₁.tensor D₂).totalExtClass)
        (TotalExt.mk₀ biprod.fst) =
      TotalExt.externalProduct (TotalExt.comp x D₁.totalExtClass) y := by
  rw [TotalExt.externalProduct_apply, TotalExt.externalProduct_apply, TotalExt.comp_assoc,
    tensor_totalExtClass_comp_fst, TotalExt.comp_assoc, TotalExt.map_comp]

/-- Projecting `externalProduct (DirectSum.of _ a x) y ≫ (D₁.tensor D₂).totalExtClass` to
`F₁ ⊗ G₂` applies `D₂.totalExtClass` to `y` with the Koszul sign `(-1) ^ a`. -/
theorem externalProduct_comp_tensor_snd [EnoughInjectives (C ⥤ AddCommGrpCat.{w})]
    {M N : C ⥤ AddCommGrpCat.{w}} [M.HasFlatValues] [F₂.HasFlatValues] [G₂.HasFlatValues]
    {a : ℕ} (x : Ext.{t} M F₁ a) (y : TotalExt.{t} N F₂) :
    TotalExt.comp (TotalExt.comp (TotalExt.externalProduct (DirectSum.of _ a x) y)
        (D₁.tensor D₂).totalExtClass) (TotalExt.mk₀ biprod.snd) =
      (-1 : ℤ) ^ a •
        TotalExt.externalProduct (DirectSum.of _ a x) (TotalExt.comp y D₂.totalExtClass) := by
  have hstep : TotalExt.comp (TotalExt.map ((T).flip.obj F₂) (DirectSum.of _ a x))
      (TotalExt.comp (D₁.tensor D₂).totalExtClass (TotalExt.mk₀ biprod.snd)) =
      (-1 : ℤ) ^ a • TotalExt.comp (TotalExt.map ((T).obj M) D₂.totalExtClass)
        (TotalExt.map ((T).flip.obj G₂) (DirectSum.of _ a x)) := by
    rw [totalExtClass_def, TotalExt.mk₀, TotalExt.comp_of_of _ _ (add_zero 1),
      tensor_extClass_comp_snd]
    refine (TotalExt.extClass_sign_comm_of_enoughInjectives
      (ShortComplex.mk ((T).flip.map D₂.extensionInl) ((T).flip.map D₂.extensionSnd)
        (by rw [← Functor.map_comp, D₂.extensionInl_comp_extensionSnd, Functor.map_zero]))
      (shortExact_objectwiseTensor_extension D₂) x).trans
      (congrArg (fun z ↦ (-1 : ℤ) ^ a • TotalExt.comp z _) ?_)
    rw [totalExtClass_def, TotalExt.map_of, extClass_def]
    exact congrArg (DirectSum.of _ 1)
      (Ext.mapExactFunctor_extClass ((T).obj M) D₂.shortExact_extension).symm
  rw [TotalExt.externalProduct_apply, TotalExt.externalProduct_apply, TotalExt.map_comp,
    TotalExt.comp_assoc, TotalExt.comp_assoc, hstep, map_zsmul, ← TotalExt.comp_assoc]

end TauCeti.FunctorCocycle
