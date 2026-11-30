/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.Submodule
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tensor.Adjunction

import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Subobject.Limits
import TauCeti.CategoryTheory.Preadditive.Yoneda

/-!
# The ideal test for flat modules over preadditive categories

A left module is flat if tensoring with it preserves the inclusions of finitely generated
submodules of right representables. A flat module preserves every such inclusion, including
those of infinitely generated submodules. The proof relates trivializations of finite relations
to balancing in the coend tensor product, as in Oberst and Röhrl, *Flat and coherent functors*,
Theorem 3.2 and its proof on pp. 97–98.
-/

public section

open CategoryTheory Limits Opposite

universe u v

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

variable [EssentiallySmall.{v} C] {F : ModCat.{v} C}

private theorem sum_tmul_eq_zero_of_isTrivialRelation {X : C} {n : ℕ} {Y : Fin n → C}
    {G : ModCat.{v} Cᵒᵖ} (i : G ⟶ (yoneda Cᵒᵖ).obj (op X)) [Mono i]
    (x : ∀ j, G.obj.obj (op (op (Y j)))) (y : ∀ j, F.obj.obj (op (Y j)))
    (h : F.IsTrivialRelation (fun j ↦ (i.hom.app (op (op (Y j))) (x j) :
      op (Y j) ⟶ op X).unop) y) :
    ∑ j, tmul (Y j) (x j) (y j) = 0 := by
  classical
  obtain ⟨m, Z, z, α, hy, hα⟩ := isTrivialRelation_def.mp h
  have hz (k : Fin m) : ∑ j, G.obj.map (α k j).op.op (x j) = 0 := by
    have : Mono i.hom := (additiveFunctor Cᵒᵖᵒᵖ AddCommGrpCat.{v}).ι.map_mono i
    apply (AddCommGrpCat.mono_iff_injective (i.hom.app (op (op (Z k))))).mp
      ((NatTrans.mono_iff_mono_app i.hom).mp ‹Mono i.hom› _)
    rw [map_zero, map_sum]
    simp only [i.hom.naturality_apply]
    have hsum := congrArg Quiver.Hom.op (hα k)
    rw [op_sum, op_zero] at hsum
    simp only [op_comp] at hsum
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) hsum
    exact preadditiveYoneda_obj_map_apply (α k j).op.op
      (i.hom.app (op (op (Y j))) (x j) : op (Y j) ⟶ op X)
  calc
    _ = ∑ j, ∑ k, tmul (Z k) (G.obj.map (α k j).op.op (x j)) (z k) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [hy j]
      exact (map_sum (tmulLinear (Y j) (x j)) _ _).trans
        (Finset.sum_congr rfl fun k _ ↦ (tmul_balance (α k j) (x j) (z k)).symm)
    _ = ∑ k, tmul (Z k) (∑ j, G.obj.map (α k j).op.op (x j)) (z k) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ (map_sum ((tmulLinear (Z k)).flip (z k)) _ _).symm
    _ = 0 := by simp [hz]

/-- Tensoring with a flat module preserves each inclusion into a right representable. -/
theorem Flat.mono_tensor_map_of_yoneda [F.Flat] {X : C}
    {G : ModCat.{v} Cᵒᵖ} (i : G ⟶ (yoneda Cᵒᵖ).obj (op X)) [Mono i] :
    Mono ((tensor.map i).app F) := by
  rw [AddCommGrpCat.mono_iff_injective]
  apply (injective_iff_map_eq_zero ((tensor.map i).app F).hom).mpr
  intro t ht
  obtain ⟨n, Y, x, y, rfl⟩ := exists_sum_tmul_eq t
  have h := congrArg (fun a ↦ (yonedaTensorObjIso X F).hom a) ht
  simp only [map_sum, map_zero, tensor_map_app_tmul] at h
  have hh : _ = ∑ j, F.obj.map (i.hom.app (op (op (Y j))) (x j) : op (Y j) ⟶ op X) (y j) :=
    Finset.sum_congr rfl fun j _ ↦ yonedaTensorObjIso_hom_tmul F _ _
  rw [hh] at h
  exact sum_tmul_eq_zero_of_isTrivialRelation i x y
    (Flat.isTrivialRelation (fun j ↦ (i.hom.app (op (op (Y j))) (x j) :
      op (Y j) ⟶ op X).unop) y h)

section Finite

variable {X : C} {n : ℕ} {Y : Fin n → C} (β : ∀ j, X ⟶ Y j)

local notation "P" => (⨁ fun j ↦ Functor.obj (yoneda (Opposite C)) (op (Y j)))
local notation "b" => (biproduct.desc fun j : Fin n ↦
  CategoryTheory.Functor.map (yoneda (Opposite C)) (Quiver.Hom.op (β j)))
local notation "q" => (factorThruImageSubobject b)
local notation "ι" => (fun j ↦ biproduct.ι (fun j ↦ Functor.obj (yoneda (Opposite C)) (op (Y j))) j)
local notation "π" => (fun j ↦ biproduct.π (fun j ↦ Functor.obj (yoneda (Opposite C)) (op (Y j))) j)

/-- The tuple of elements determines a tensor with the finite sum of right representables. -/
private noncomputable def relationTensor (y : ∀ j, F.obj.obj (op (Y j))) : tensorObj P F :=
  ∑ j, (tensor.map (ι j)).app F ((yonedaTensorObjIso (Y j) F).inv (y j))

private lemma relationTensor_proj (y : ∀ j, F.obj.obj (op (Y j))) (j : Fin n) :
    (yonedaTensorObjIso (Y j) F).hom ((tensor.map (π j)).app F (relationTensor y)) = y j := by
  classical
  let T := tensor.flip.obj F
  have hh (k : Fin n) (hk : k ≠ j) : T.map (ι k ≫ π j) = 0 := by
    rw [biproduct.ι_π_ne _ hk, Functor.map_zero]
  rw [relationTensor, map_sum, map_sum, Finset.sum_eq_single j]
  · have h := ConcreteCategory.congr_hom (T.map_comp (ι j) (π j))
        ((yonedaTensorObjIso (Y j) F).inv (y j))
    rw [biproduct.ι_π_self, T.map_id, ConcreteCategory.id_apply, ConcreteCategory.comp_apply] at h
    exact (congrArg (fun x ↦ (yonedaTensorObjIso (Y j) F).hom x) h.symm).trans
      (by simp)
  · intro k _ hk
    have h := ConcreteCategory.congr_hom (T.map_comp (ι k) (π j))
        ((yonedaTensorObjIso (Y k) F).inv (y k))
    rw [hh k hk, AddCommGrpCat.zero_apply, ConcreteCategory.comp_apply] at h
    exact (congrArg (fun x ↦ (yonedaTensorObjIso (Y j) F).hom x) h.symm).trans (map_zero _)
  · simp

private lemma yonedaTensorObjIso_hom_map_inv {V W : C} (f : W ⟶ V)
    (y : F.obj.obj (op V)) :
    (yonedaTensorObjIso W F).hom
      ((tensor.map ((yoneda Cᵒᵖ).map f.op)).app F ((yonedaTensorObjIso V F).inv y)) =
      F.obj.map f.op y := by
  let g := (yoneda Cᵒᵖ).map f.op
  have hg : g.hom.app (op (op V)) (𝟙 (op V)) = f.op := by
    change (preadditiveYoneda.map f.op).app (op (op V)) (𝟙 (op V)) = _
    rw [preadditiveYoneda_map_app_apply, Category.id_comp]
  calc
    _ = (yonedaTensorObjIso W F).hom (tmul V (g.hom.app (op (op V)) (𝟙 (op V))) y) :=
      congrArg (yonedaTensorObjIso W F).hom
        ((congrArg ((tensor.map g).app F) (yonedaTensorObjIso_inv_apply V F y)).trans
          (tensor_map_app_tmul g F V (𝟙 (op V)) y))
    _ = _ := by rw [hg, yonedaTensorObjIso_hom_tmul]

private lemma relationTensor_arrow (y : ∀ j, F.obj.obj (op (Y j))) :
    (yonedaTensorObjIso X F).hom
      ((tensor.map (imageSubobject b).arrow).app F ((tensor.map q).app F (relationTensor y))) =
      ∑ j, F.obj.map (β j).op (y j) := by
  let T := tensor.flip.obj F
  change (yonedaTensorObjIso X F).hom
    (T.map (imageSubobject b).arrow (T.map q (relationTensor y))) = _
  simp only [relationTensor, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : ι j ≫ q ≫ (imageSubobject b).arrow = (yoneda Cᵒᵖ).map (β j).op := by
    rw [imageSubobject_arrow_comp, biproduct.ι_desc]
  have h : (yonedaTensorObjIso X F).hom
      (T.map (ι j ≫ q ≫ (imageSubobject b).arrow) ((yonedaTensorObjIso (Y j) F).inv (y j))) =
      F.obj.map (β j).op (y j) := by
    rw [hj, Functor.flip_obj_map]
    exact yonedaTensorObjIso_hom_map_inv (β j) (y j)
  simpa only [T, Functor.map_comp, Functor.flip_obj_map, NatTrans.comp_app,
    ConcreteCategory.comp_apply] using h

omit [EssentiallySmall.{v} C] in
private lemma sum_kernel_components {Z : C} (a : (kernel q : ModCat.{v} Cᵒᵖ).obj.obj (op (op Z))) :
    ∑ j, β j ≫ ((π j).hom.app (op (op Z)) ((kernel.ι q).hom.app (op (op Z)) a) :
      op Z ⟶ op (Y j)).unop = 0 := by
  have htotal : (∑ j, π j ≫ (yoneda Cᵒᵖ).map (β j).op) = b := by
    rw [← Category.id_comp b, ← biproduct.total]
    simp only [Preadditive.sum_comp, Category.assoc, biproduct.ι_desc]
  have hz : kernel.ι q ≫ (∑ j, π j ≫ (yoneda Cᵒᵖ).map (β j).op) = 0 := calc
    _ = kernel.ι q ≫ b := congrArg (kernel.ι q ≫ ·) htotal
    _ = kernel.ι q ≫ q ≫ (imageSubobject b).arrow :=
      congrArg (kernel.ι q ≫ ·) (imageSubobject_arrow_comp b).symm
    _ = 0 := by rw [kernel.condition_assoc, zero_comp]
  let p : (yoneda Cᵒᵖ).obj (op Z) ⟶ kernel q := yonedaHomEquiv.symm a
  have h := congrArg (yonedaHomEquiv (X := op Z) (M := (yoneda Cᵒᵖ).obj (op X))) (p ≫= hz)
  simp only [comp_zero, Preadditive.comp_sum, map_sum, map_zero, yonedaHomEquiv_comp,
    p, AddEquiv.apply_symm_apply] at h
  change (∑ j, (preadditiveYoneda.map (β j).op).app (op (op Z))
    ((π j).hom.app (op (op Z)) ((kernel.ι q).hom.app (op (op Z)) a))) = (0 : op Z ⟶ op X) at h
  apply Quiver.Hom.op_inj
  rw [op_sum, op_zero]
  simpa only [op_comp, Quiver.Hom.op_unop, preadditiveYoneda_map_app_apply] using! h

private lemma isTrivialRelation_of_kernel_tensor (t : tensorObj (kernel q) F) :
    F.IsTrivialRelation β (fun j ↦ (yonedaTensorObjIso (Y j) F).hom
      ((tensor.map (kernel.ι q ≫ π j)).app F t)) := by
  obtain ⟨m, Z, a, z, rfl⟩ := exists_sum_tmul_eq t
  refine isTrivialRelation_def.mpr ⟨m, Z, z,
    (fun k j ↦ ((π j).hom.app (op (op (Z k)))
      ((kernel.ι q).hom.app (op (op (Z k))) (a k)) : op (Z k) ⟶ op (Y j)).unop), ?_, ?_⟩
  · intro j
    simp only [map_sum, tensor_map_app_tmul, ObjectProperty.FullSubcategory.comp_hom,
      NatTrans.comp_app, ConcreteCategory.comp_apply]
    exact Finset.sum_congr rfl fun k _ ↦ yonedaTensorObjIso_hom_tmul F _ _
  · exact fun k ↦ sum_kernel_components β (a k)

end Finite

/-- A module is flat if tensoring with it preserves the inclusions of finitely generated
submodules of right representables. -/
theorem flat_of_mono_tensor_map_coyonedaSpan
    (h : ∀ ⦃X : C⦄ ⦃n : ℕ⦄ ⦃Y : Fin n → C⦄ (β : ∀ j, X ⟶ Y j),
      Mono ((tensor.map (coyonedaSpan β).arrow).app F)) : F.Flat where
  isTrivialRelation {X n Y} β y hy := by
    let b := biproduct.desc fun j ↦ (yoneda Cᵒᵖ).map (β j).op
    let q := factorThruImageSubobject b
    let T := (tensor.flip.obj F)
    have : Mono ((tensor.map (imageSubobject b).arrow).app F) := h β
    have hz : T.map q (relationTensor y) = 0 := by
      apply (AddCommGrpCat.mono_iff_injective _).mp
        (inferInstance : Mono ((tensor.map (imageSubobject b).arrow).app F))
      apply (AddCommGrpCat.mono_iff_injective _).mp
        (inferInstance : Mono (yonedaTensorObjIso X F).hom)
      rw [Functor.flip_obj_map, relationTensor_arrow, map_zero, map_zero]
      exact hy
    let S := ShortComplex.mk _ _ (kernel.condition q)
    have hS : S.ShortExact := { exact := ShortComplex.exact_kernel q }
    have hT := (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi T).mp
      (inferInstance : PreservesFiniteColimits T) S hS
    obtain ⟨t, ht⟩ := (ShortComplex.ab_exact_iff (S.map T)).mp hT.1 (relationTensor y) hz
    have ht' : (tensor.map (kernel.ι q)).app F t = relationTensor y := by
      simpa only [ShortComplex.map_f, S, T, Functor.flip_obj_map] using ht
    convert isTrivialRelation_of_kernel_tensor β t using 2 with j
    rw [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply, ht', relationTensor_proj]

/-- It suffices to test monicity after tensoring the inclusions of finitely generated
right ideals of representables. -/
theorem flat_iff_mono_tensor_map_coyonedaSpan :
    F.Flat ↔ ∀ ⦃X : C⦄ ⦃n : ℕ⦄ ⦃Y : Fin n → C⦄ (β : ∀ j, X ⟶ Y j),
      Mono ((tensor.map (coyonedaSpan β).arrow).app F) :=
  ⟨fun _ _ _ _ β ↦ Flat.mono_tensor_map_of_yoneda (coyonedaSpan β).arrow,
    flat_of_mono_tensor_map_coyonedaSpan⟩

end TauCeti.ModCat
