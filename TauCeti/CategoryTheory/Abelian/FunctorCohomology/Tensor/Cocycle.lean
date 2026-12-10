/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Ext.FunctorCocycle
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Total.ExternalProduct
import TauCeti.Algebra.Homology.Ext.SignComm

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
  rw [objectwiseTensor.map_evaluation]
  exact (spl.map (AddCommGrpCat.tensorLeft (K.obj c))).shortExact

variable (D₁ : FunctorCocycle F₁ G₁) (D₂ : FunctorCocycle F₂ G₂)

/-- The tensor product of `D₁` and `D₂`: a 1-cocycle `F₁ ⊗ F₂ ⟶ (G₁ ⊗ F₂) ⊞ (F₁ ⊗ G₂)` with
coordinates `D₁.component f ⊗ F₂.map f` and `F₁.map f ⊗ D₂.component f`. -/
noncomputable def tensor :
    FunctorCocycle (((T).obj F₁).obj F₂) ((((T).obj G₁).obj F₂) ⊞ (((T).obj F₁).obj G₂)) :=
  FunctorCocycle.biprod
    { component := fun f ↦ objectwiseTensor.mapHom (D₁.component f) (F₂.map f)
      cocycle_comp := fun f g ↦
        objectwiseTensor.mapHom_add_comp (M := F₁) (N := F₂) (M' := G₁) (N' := F₂) f g
          (D₁.component (f ≫ g)) (D₁.component f) (D₁.component g)
          (F₂.map (f ≫ g)) (F₂.map f) (F₂.map g) fun _ _ ↦ by
            simp [D₁.cocycle_comp, add_tmul] }
    { component := fun f ↦ objectwiseTensor.mapHom (F₁.map f) (D₂.component f)
      cocycle_comp := fun f g ↦
        objectwiseTensor.mapHom_add_comp (M := F₁) (N := F₂) (M' := F₁) (N' := G₂) f g
          (F₁.map (f ≫ g)) (F₁.map f) (F₁.map g)
          (D₂.component (f ≫ g)) (D₂.component f) (D₂.component g) fun _ _ ↦ by
            simp [D₂.cocycle_comp, tmul_add] }

/-- The component of `D₁.tensor D₂` on a morphism `f`. -/
theorem tensor_component {c d : C} (f : c ⟶ d) :
    (D₁.tensor D₂).component f =
      ofHom (TensorProduct.map (D₁.component f).hom.toIntLinearMap (F₂.map f).hom.toIntLinearMap) ≫
        (biprod.inl : ((T).obj G₁).obj F₂ ⟶ _).app d +
      ofHom (TensorProduct.map (F₁.map f).hom.toIntLinearMap (D₂.component f).hom.toIntLinearMap) ≫
        (biprod.inr : ((T).obj F₁).obj G₂ ⟶ _).app d := by
  rw [tensor, biprod_component]
  dsimp only
  rw [objectwiseTensor.mapHom_def, objectwiseTensor.mapHom_def]
  -- Both sides match up to the implicit type ascription on `biprod.inl` and `biprod.inr`.
  rfl

/-- Projecting the component of `D₁.tensor D₂` to the first summand `G₁ ⊗ F₂` gives
`D₁.component f ⊗ F₂.map f`. -/
@[reassoc (attr := simp)]
theorem tensor_component_comp_fst {c d : C} (f : c ⟶ d) :
    (D₁.tensor D₂).component f ≫
        (biprod.fst : (((T).obj G₁).obj F₂) ⊞ (((T).obj F₁).obj G₂) ⟶ _).app d =
      ofHom (TensorProduct.map (D₁.component f).hom.toIntLinearMap
        (F₂.map f).hom.toIntLinearMap) := by
  rw [tensor, biprod_component_comp_fst]
  exact objectwiseTensor.mapHom_def _ _

/-- Projecting the component of `D₁.tensor D₂` to the second summand `F₁ ⊗ G₂` gives
`F₁.map f ⊗ D₂.component f`. -/
@[reassoc (attr := simp)]
theorem tensor_component_comp_snd {c d : C} (f : c ⟶ d) :
    (D₁.tensor D₂).component f ≫
        (biprod.snd : (((T).obj G₁).obj F₂) ⊞ (((T).obj F₁).obj G₂) ⟶ _).app d =
      ofHom (TensorProduct.map (F₁.map f).hom.toIntLinearMap
        (D₂.component f).hom.toIntLinearMap) := by
  rw [tensor, biprod_component_comp_snd]
  exact objectwiseTensor.mapHom_def _ _

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{w})]

/-- Shared compatibility step for projecting `(D₁.tensor D₂).extClass` onto a tensor factor:
given an additive functor `Φ` whose action extends to an objectwise additive `lift f u` along
morphisms `f : c ⟶ d`, projecting `(D₁.tensor D₂).extClass` along `proj` gives
`(D.extension.map Φ).extClass`. -/
private theorem tensor_extClass_comp_of_lift {F G : C ⥤ AddCommGrpCat.{w}}
    (D : FunctorCocycle F G) (Φ : (C ⥤ AddCommGrpCat.{w}) ⥤ C ⥤ AddCommGrpCat.{w})
    [Φ.Additive]
    (hS : (D.extension.map Φ).ShortExact)
    (hdom : ((T).obj F₁).obj F₂ ≅ Φ.obj F)
    (proj : (((T).obj G₁).obj F₂) ⊞ (((T).obj F₁).obj G₂) ⟶ Φ.obj G)
    (lift : ∀ {A B : C ⥤ AddCommGrpCat.{w}} {c d : C},
      (c ⟶ d) → (A.obj c ⟶ B.obj d) → ((Φ.obj A).obj c ⟶ (Φ.obj B).obj d))
    (hlift_id : ∀ {A : C ⥤ AddCommGrpCat.{w}} (c : C), lift (𝟙 c) (𝟙 (A.obj c)) = 𝟙 _)
    (hlift_comp : ∀ {A B B' : C ⥤ AddCommGrpCat.{w}} {c d e : C}
      (f : c ⟶ d) (g : d ⟶ e) (u : A.obj c ⟶ B.obj d) (v : B.obj d ⟶ B'.obj e),
      lift f u ≫ lift g v = lift (f ≫ g) (u ≫ v))
    (hlift_add : ∀ {A B : C ⥤ AddCommGrpCat.{w}} {c d : C}
      (f : c ⟶ d) (u v : A.obj c ⟶ B.obj d), lift f (u + v) = lift f u + lift f v)
    (hlift_map : ∀ {A : C ⥤ AddCommGrpCat.{w}} {c d : C} (f : c ⟶ d),
      (Φ.obj A).map f = lift f (A.map f))
    (hlift_app : ∀ {A B : C ⥤ AddCommGrpCat.{w}} (α : A ⟶ B) (c : C),
      (Φ.map α).app c = lift (𝟙 c) (α.app c))
    (hproj : ∀ {c d : C} (f : c ⟶ d),
      (D₁.tensor D₂).component f ≫ proj.app d = hdom.hom.app c ≫ lift f (D.component f)) :
    (D₁.tensor D₂).extClass.comp (Ext.mk₀ proj) (add_zero 1) =
      (Ext.mk₀ hdom.hom).comp hS.extClass (zero_add 1) :=
  (D₁.tensor D₂).extClass_comp_mk₀ hS hdom.hom proj
    (fun c ↦ hdom.hom.app c ≫ lift (𝟙 c) (D.extensionInr c))
    (fun c ↦ by
      rw [ShortComplex.map_g, hlift_app, Category.assoc, hlift_comp, Category.comp_id,
        D.extensionInr_comp_extensionSnd, hlift_id, Category.comp_id])
    (fun {c d} f ↦ by
      rw [← Category.assoc, hproj f, Category.assoc]
      dsimp only [ShortComplex.map_X₂, ShortComplex.map_f]
      rw [hlift_map, hlift_app, Category.assoc, hlift_comp, hlift_comp, Category.id_comp,
        Category.comp_id, hdom.hom.naturality_assoc, hlift_map, hlift_comp,
        Category.comp_id, ← Preadditive.comp_add, ← hlift_add, D.extensionInr_comp_map])

/-- Projecting `(D₁.tensor D₂).extClass` to `G₁ ⊗ F₂` gives `D₁.extClass` tensored on the right
with `F₂`. -/
@[simp]
theorem tensor_extClass_comp_fst [F₂.HasFlatValues] :
    (D₁.tensor D₂).extClass.comp (Ext.mk₀ biprod.fst) (add_zero 1) =
      D₁.extClass.mapExactFunctor ((T).flip.obj F₂) := by
  have h := tensor_extClass_comp_of_lift D₁ D₂ D₁ ((T).flip.obj F₂)
    (D₁.shortExact_extension.map_of_exact ((T).flip.obj F₂)) (Iso.refl _) biprod.fst
    (fun {A B c d} f u ↦ objectwiseTensor.mapHom (M := A) (N := F₂) (M' := B) (N' := F₂)
      u (F₂.map f))
    (fun c ↦ by simp)
    (fun f g u v ↦ by rw [objectwiseTensor.mapHom_comp, Functor.map_comp])
    (fun _ _ _ ↦ objectwiseTensor.mapHom_add_left _ _ _)
    (fun f ↦ objectwiseTensor.obj_obj_map_eq_mapHom f)
    (fun α c ↦ by simp [objectwiseTensor.map_app_app_eq_mapHom])
    (fun f ↦ by
      rw [tensor_component_comp_fst, ← objectwiseTensor.mapHom_def, Iso.refl_hom, NatTrans.id_app,
        Category.id_comp])
  simpa only [Iso.refl_hom, Ext.mk₀_id_comp, extClass_def, Ext.mapExactFunctor_extClass] using h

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
  have h := tensor_extClass_comp_of_lift D₁ D₂ D₂ ((T).obj F₁)
    (shortExact_objectwiseTensor_extension D₂ F₁) (Iso.refl _) biprod.snd
    (fun {A B c d} f v ↦ objectwiseTensor.mapHom (M := F₁) (N := A) (M' := F₁) (N' := B)
      (F₁.map f) v)
    (fun c ↦ by simp)
    (fun f g u v ↦ by rw [objectwiseTensor.mapHom_comp, Functor.map_comp])
    (fun _ _ _ ↦ objectwiseTensor.mapHom_add_right _ _ _)
    (fun f ↦ objectwiseTensor.obj_obj_map_eq_mapHom f)
    (fun β c ↦ by simp [objectwiseTensor.obj_map_app_eq_mapHom])
    (fun f ↦ by
      rw [tensor_component_comp_snd, ← objectwiseTensor.mapHom_def, Iso.refl_hom, NatTrans.id_app,
        Category.id_comp])
  simpa only [Iso.refl_hom, Ext.mk₀_id_comp] using h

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
