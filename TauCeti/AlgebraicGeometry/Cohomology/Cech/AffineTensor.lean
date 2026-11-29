/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Limits.Affine.SpecIndexedTensorProduct
public import TauCeti.AlgebraicGeometry.Sites.Big.StructureSheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Singleton

/-!
# Singleton Čech cochains of the affine structure sheaf

The singleton Čech terms over an affine base are the additive groups of indexed tensor
powers of the covering algebra. The face maps are the algebra maps inserting units
in the omitted position.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

variable (R : CommRingCat.{u})

/-- Sections of the big additive structure sheaf on a spectrum recover its algebra
as an additive group. -/
def algSpecGaIso (B : CommAlgCat.{u} R) :
    (Scheme.Ga (Spec R)).obj.obj (op ((algSpec R).obj (op B))) ≅ AddCommGrpCat.of B :=
  (Scheme.gaObjSpecEquiv (Spec R) (CommRingCat.of B)
    (Spec.map (CommRingCat.ofHom (algebraMap R B)))).toAddCommGrpIso

/-- Restriction on sections along a morphism of spectra is the underlying algebra map
under the identification with global sections. -/
@[reassoc]
theorem algSpecGaIso_naturality {B D : CommAlgCat.{u} R} (f : B ⟶ D) :
    (Scheme.Ga (Spec R)).obj.map ((algSpec R).map f.op).op ≫ (algSpecGaIso R D).hom =
      (algSpecGaIso R B).hom ≫ AddCommGrpCat.ofHom f.hom.toAddMonoidHom := by
  ext b
  -- Evaluate the two additive maps through the canonical identification of affine sections.
  change Scheme.gaObjSpecEquiv _ (CommRingCat.of D) _ (_ : Γ(Spec (CommRingCat.of D), ⊤)) =
    f.hom (Scheme.gaObjSpecEquiv _ (CommRingCat.of B) _ b)
  erw [Scheme.gaObjSpecEquiv_apply, Scheme.gaObjSpecEquiv_apply]
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality
    ((commAlgCatEquivUnder R).functor.map f).right)) b

variable (B : CommAlgCat.{u} R)

local notation "U" => Functor.obj (algSpec R) (op B)
local notation "P" => ObjectProperty.FullSubcategory.obj (Scheme.Ga (Spec R))

/-- Sections on a finite power of a spectrum over the base identify with its tensor power. -/
def gaTensorSectionIso (n : ℕ) :
    (P).obj (op (∏ᶜ fun _ : Fin (n + 1) ↦ (U))) ≅
      AddCommGrpCat.of (⨂[R] _ : Fin (n + 1), B) :=
  Functor.mapIso (P) (algSpecTensorIsoProduct R (ι := Fin (n + 1)) (fun _ ↦ B)).op ≪≫
    algSpecGaIso R (CommAlgCat.of R (⨂[R] _ : Fin (n + 1), B))

/-- The sections on the degree-`n` singleton Čech term are the additive group of a tensor power. -/
def singletonGaCechTensorIso (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj (P)).X n ≅
      AddCommGrpCat.of (⨂[R] _ : Fin (n + 1), B) :=
  TauCeti.CategoryTheory.singletonCechTermIso (U) (P) n ≪≫ gaTensorSectionIso R B n

/-- On a tensor power, the face map places a unit in the omitted slot. -/
def gaTensorFace {n : ℕ} (m : Fin (n + 2)) :
    AddCommGrpCat.of (⨂[R] _ : Fin (n + 1), B) ⟶ AddCommGrpCat.of (⨂[R] _ : Fin (n + 2), B) :=
  AddCommGrpCat.ofHom
    (PiTensorProduct.fiberwiseMul (R := R) (A := fun _ : Fin (n + 2) ↦ B)
      m.succAbove).toAddMonoidHom

/-- The underlying additive homomorphism of the tensor face is the fibrewise multiplication
along the corresponding injection of tensor indices. -/
theorem gaTensorFace_hom {n : ℕ} (m : Fin (n + 2)) :
    (gaTensorFace R B m).hom =
      (PiTensorProduct.fiberwiseMul (R := R) (A := fun _ : Fin (n + 2) ↦ B)
        m.succAbove).toAddMonoidHom := by
  unfold gaTensorFace
  rfl

/-- On pure tensors, the face inserts the empty product at the omitted index. -/
theorem gaTensorFace_tprod {n : ℕ} (m : Fin (n + 2)) (x : Fin (n + 1) → B) :
    gaTensorFace R B m (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R (fun j ↦ ∏ i with m.succAbove i = j, x i) :=
  PiTensorProduct.fiberwiseMul_tprod_eq_tprod_prod m.succAbove x

/-- Restriction along a coordinate-deleting projection becomes unit insertion. -/
@[reassoc]
theorem gaTensorSectionIso_face {n : ℕ} (m : Fin (n + 2)) :
    (P).map (TauCeti.CategoryTheory.singletonCechFace (U) m).op ≫
        (gaTensorSectionIso R B (n + 1)).hom =
      (gaTensorSectionIso R B n).hom ≫ gaTensorFace R B m := by
  let e := algSpecTensorIsoProduct R (ι := Fin (n + 1)) (fun _ ↦ B)
  let e' := algSpecTensorIsoProduct R (ι := Fin (n + 2)) (fun _ ↦ B)
  let f := CommAlgCat.ofHom
    (PiTensorProduct.fiberwiseMul (R := R) (A := fun _ : Fin (n + 2) ↦ B) m.succAbove)
  have h := algSpecTensorIsoProduct_hom_comp_lift R (ι := Fin (n + 2)) (fun _ ↦ B) m.succAbove
  have hn := algSpecGaIso_naturality R f
  have hface : TauCeti.CategoryTheory.singletonCechFace (U) m =
      Pi.lift (fun k ↦ Pi.π (fun _ : Fin (n + 2) ↦ (U)) (m.succAbove k)) := by
    apply Pi.hom_ext
    intro k
    rw [TauCeti.CategoryTheory.singletonCechFace_π, Pi.lift_comp_π]
  rw [← hface] at h
  have hmap := congrArg (fun g ↦ (P).map g.op) h
  simp only [op_comp, Functor.map_comp] at hmap
  calc
    _ = ((P).map (TauCeti.CategoryTheory.singletonCechFace (U) m).op ≫
        (P).map e'.hom.op) ≫ (algSpecGaIso R _).hom := (Category.assoc _ _ _).symm
    _ = ((P).map e.hom.op ≫ (P).map ((algSpec R).map f.op).op) ≫
        (algSpecGaIso R _).hom :=
      congrArg (fun g ↦ g ≫ (algSpecGaIso R _).hom) hmap
    _ = _ := by
      rw [Category.assoc, hn, ← Category.assoc]
      rfl

/-- In tensor coordinates, the singleton Čech differential is the alternating sum
of unit insertions. -/
@[reassoc]
theorem singletonGaCechTensorIso_d (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj (P)).d n (n + 1) ≫
        (singletonGaCechTensorIso R B (n + 1)).hom =
      (singletonGaCechTensorIso R B n).hom ≫
        ∑ m : Fin (n + 2), (-1 : ℤ) ^ (m : ℕ) • gaTensorFace R B m := by
  simp only [singletonGaCechTensorIso, Iso.trans_hom, Category.assoc]
  rw [TauCeti.CategoryTheory.singletonCech_d_comp_termIso_hom_assoc]
  congr 1
  simp only [Preadditive.sum_comp, Preadditive.comp_sum, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, gaTensorSectionIso_face]

end AlgebraicGeometry
