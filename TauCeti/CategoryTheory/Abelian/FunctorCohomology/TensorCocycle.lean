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

/-- Tensoring `D₂.extension` on the left with any `K` is short exact, since `D₂.extension` splits
objectwise. -/
theorem shortExact_objectwiseTensor_extension (D₂ : FunctorCocycle F₂ G₂)
    (K : C ⥤ AddCommGrpCat.{w}) : (D₂.extension.map ((T).obj K)).ShortExact := by
  refine ShortComplex.shortExact_of_forall_evaluation _ fun c ↦ ?_
  have hs := D₂.shortExact_extension.map_of_exact ((evaluation C AddCommGrpCat.{w}).obj c)
  let spl := ShortComplex.Splitting.ofExactOfSection _ hs.exact (D₂.extensionInr c)
    (D₂.extensionInr_comp_extensionSnd c) hs.mono_f
  -- Reuse the `Functor.Additive` instance on `objectwiseTensor` via `Discrete PUnit` instead of
  -- constructing a separate `K.obj c ⊗[ℤ] -` endofunctor of `AddCommGrpCat`. Evaluating `F`
  -- agrees definitionally on objects and morphisms with evaluating `(T).obj K` at `c`, so
  -- `(spl.map F).shortExact` is definitionally the required `ShortExact` witness.
  have : (Functor.const (Discrete.{0} PUnit) (C := AddCommGrpCat.{w})).Additive := ⟨rfl⟩
  let F : AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} :=
    Functor.const (Discrete.{0} PUnit) ⋙
      (objectwiseTensor (Discrete.{0} PUnit)).obj ((Functor.const _).obj (K.obj c)) ⋙
      (evaluation (Discrete.{0} PUnit) AddCommGrpCat.{w}).obj ⟨⟨⟩⟩
  have : F.Additive := inferInstanceAs (Functor.const (Discrete.{0} PUnit) ⋙ _).Additive
  exact (spl.map F).shortExact

variable (D₁ : FunctorCocycle F₁ G₁) (D₂ : FunctorCocycle F₂ G₂)

/-- The tensor product of `D₁` and `D₂`: a 1-cocycle `F₁ ⊗ F₂ ⟶ (G₁ ⊗ F₂) ⊞ (F₁ ⊗ G₂)` with
coordinates `D₁.component f ⊗ F₂.map f` and `F₁.map f ⊗ D₂.component f`. -/
noncomputable def tensor :
    FunctorCocycle (((T).obj F₁).obj F₂) ((((T).obj G₁).obj F₂) ⊞ (((T).obj F₁).obj G₂)) where
  component {c d} f :=
    ofHom (TensorProduct.map (D₁.component f).hom.toIntLinearMap (F₂.map f).hom.toIntLinearMap) ≫
      (biprod.inl : ((T).obj G₁).obj F₂ ⟶ _).app d +
    ofHom (TensorProduct.map (F₁.map f).hom.toIntLinearMap (D₂.component f).hom.toIntLinearMap) ≫
      (biprod.inr : ((T).obj F₁).obj G₂ ⟶ _).app d
  cocycle_comp {c d e} f g := by
    have h₁ : (ofHom (TensorProduct.map (D₁.component (f ≫ g)).hom.toIntLinearMap
          (F₂.map (f ≫ g)).hom.toIntLinearMap) :
          (((T).obj F₁).obj F₂).obj c ⟶ (((T).obj G₁).obj F₂).obj e) =
        ofHom (TensorProduct.map (D₁.component f).hom.toIntLinearMap
          (F₂.map f).hom.toIntLinearMap) ≫ (((T).obj G₁).obj F₂).map g +
        (((T).obj F₁).obj F₂).map f ≫
          ofHom (TensorProduct.map (D₁.component g).hom.toIntLinearMap
            (F₂.map g).hom.toIntLinearMap) :=
      tensor_hom_ext fun _ _ ↦ by rw [D₁.cocycle_comp, F₂.map_comp]; exact add_tmul _ _ _
    have h₂ : (ofHom (TensorProduct.map (F₁.map (f ≫ g)).hom.toIntLinearMap
          (D₂.component (f ≫ g)).hom.toIntLinearMap) :
          (((T).obj F₁).obj F₂).obj c ⟶ (((T).obj F₁).obj G₂).obj e) =
        ofHom (TensorProduct.map (F₁.map f).hom.toIntLinearMap
          (D₂.component f).hom.toIntLinearMap) ≫ (((T).obj F₁).obj G₂).map g +
        (((T).obj F₁).obj F₂).map f ≫
          ofHom (TensorProduct.map (F₁.map g).hom.toIntLinearMap
            (D₂.component g).hom.toIntLinearMap) :=
      tensor_hom_ext fun _ _ ↦ by rw [F₁.map_comp, D₂.cocycle_comp]; exact tmul_add _ _ _
    have hcomp : ∀ (u₁ : (((T).obj F₁).obj F₂).obj c ⟶ (((T).obj G₁).obj F₂).obj d)
        (v₁ : (((T).obj F₁).obj F₂).obj c ⟶ (((T).obj F₁).obj G₂).obj d)
        (u₂ : (((T).obj F₁).obj F₂).obj d ⟶ (((T).obj G₁).obj F₂).obj e)
        (v₂ : (((T).obj F₁).obj F₂).obj d ⟶ (((T).obj F₁).obj G₂).obj e),
        (u₁ ≫ (((T).obj G₁).obj F₂).map g + (((T).obj F₁).obj F₂).map f ≫ u₂) ≫
            (biprod.inl : ((T).obj G₁).obj F₂ ⟶ _).app e +
          (v₁ ≫ (((T).obj F₁).obj G₂).map g + (((T).obj F₁).obj F₂).map f ≫ v₂) ≫
            (biprod.inr : ((T).obj F₁).obj G₂ ⟶ _).app e =
        (u₁ ≫ (biprod.inl : ((T).obj G₁).obj F₂ ⟶ _).app d +
          v₁ ≫ (biprod.inr : ((T).obj F₁).obj G₂ ⟶ _).app d) ≫
          ((((T).obj G₁).obj F₂) ⊞ (((T).obj F₁).obj G₂)).map g +
        (((T).obj F₁).obj F₂).map f ≫
          (u₂ ≫ (biprod.inl : ((T).obj G₁).obj F₂ ⟶ _).app e +
            v₂ ≫ (biprod.inr : ((T).obj F₁).obj G₂ ⟶ _).app e) := fun _ _ _ _ ↦ by
      simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, NatTrans.naturality]
      abel
    exact (congrArg₂ (· + ·) (congrArg (· ≫ _) h₁) (congrArg (· ≫ _) h₂)).trans (hcomp _ _ _ _)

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
        (F₂.map f).hom.toIntLinearMap) := by
  have h (u : (((T).obj F₁).obj F₂).obj c ⟶ (((T).obj G₁).obj F₂).obj d)
      (v : (((T).obj F₁).obj F₂).obj c ⟶ (((T).obj F₁).obj G₂).obj d) :
      (u ≫ (biprod.inl : ((T).obj G₁).obj F₂ ⟶ _).app d +
        v ≫ (biprod.inr : ((T).obj F₁).obj G₂ ⟶ _).app d) ≫
        (biprod.fst : (((T).obj G₁).obj F₂) ⊞ (((T).obj F₁).obj G₂) ⟶ _).app d = u := by
    simp only [Preadditive.add_comp, Category.assoc, ← NatTrans.comp_app, biprod.inl_fst,
      biprod.inr_fst, NatTrans.id_app, Limits.zero_app, Category.comp_id, Limits.comp_zero,
      add_zero]
  exact h _ _

/-- Projecting the component of `D₁.tensor D₂` to the second summand `F₁ ⊗ G₂` gives
`F₁.map f ⊗ D₂.component f`. -/
@[reassoc (attr := simp)]
theorem tensor_component_comp_snd {c d : C} (f : c ⟶ d) :
    (D₁.tensor D₂).component f ≫
        (biprod.snd : (((T).obj G₁).obj F₂) ⊞ (((T).obj F₁).obj G₂) ⟶ _).app d =
      ofHom (TensorProduct.map (F₁.map f).hom.toIntLinearMap
        (D₂.component f).hom.toIntLinearMap) := by
  have h (u : (((T).obj F₁).obj F₂).obj c ⟶ (((T).obj G₁).obj F₂).obj d)
      (v : (((T).obj F₁).obj F₂).obj c ⟶ (((T).obj F₁).obj G₂).obj d) :
      (u ≫ (biprod.inl : ((T).obj G₁).obj F₂ ⟶ _).app d +
        v ≫ (biprod.inr : ((T).obj F₁).obj G₂ ⟶ _).app d) ≫
        (biprod.snd : (((T).obj G₁).obj F₂) ⊞ (((T).obj F₁).obj G₂) ⟶ _).app d = v := by
    simp only [Preadditive.add_comp, Category.assoc, ← NatTrans.comp_app, biprod.inl_snd,
      biprod.inr_snd, NatTrans.id_app, Limits.zero_app, Category.comp_id, Limits.comp_zero,
      zero_add]
  exact h _ _

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- Projecting `(D₁.tensor D₂).extClass` to `G₁ ⊗ F₂` gives `D₁.extClass` tensored on the right
with `F₂`. -/
@[simp]
theorem tensor_extClass_comp_fst [F₂.HasFlatValues] :
    (D₁.tensor D₂).extClass.comp (Ext.mk₀ biprod.fst) (add_zero 1) =
      D₁.extClass.mapExactFunctor ((T).flip.obj F₂) := by
  have h := (D₁.tensor D₂).extClass_comp_mk₀
    (D₁.shortExact_extension.map_of_exact ((T).flip.obj F₂)) (𝟙 _) biprod.fst
    (fun c ↦ ofHom (TensorProduct.map (D₁.extensionInr c).hom.toIntLinearMap
      (LinearMap.id (R := ℤ) (M := F₂.obj c))))
    (fun c ↦ tensor_hom_ext fun a b ↦
      congrArg (· ⊗ₜ[ℤ] b) (ConcreteCategory.congr_hom (D₁.extensionInr_comp_extensionSnd c) a))
    (fun {c d} f ↦ by
      rw [← Category.assoc, tensor_component_comp_fst]
      exact tensor_hom_ext fun a b ↦ (congrArg (· ⊗ₜ[ℤ] F₂.map f b)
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
    (fun c ↦ ofHom (TensorProduct.map (LinearMap.id (R := ℤ) (M := F₁.obj c))
      (D₂.extensionInr c).hom.toIntLinearMap))
    (fun c ↦ tensor_hom_ext fun a b ↦
      congrArg (a ⊗ₜ[ℤ] ·) (ConcreteCategory.congr_hom (D₂.extensionInr_comp_extensionSnd c) b))
    (fun {c d} f ↦ by
      rw [← Category.assoc, tensor_component_comp_snd]
      exact tensor_hom_ext fun a b ↦ (congrArg (F₁.map f a ⊗ₜ[ℤ] ·)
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
