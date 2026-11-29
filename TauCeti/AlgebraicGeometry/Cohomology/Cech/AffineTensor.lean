/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.AffineTensorSections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Singleton
public import TauCeti.RingTheory.Flat.Amitsur.Indexed

/-!
# Singleton Čech cochains of the additive group on an affine spectrum

Let `B` be an `R`-algebra and consider the singleton family consisting of the affine scheme
`Spec B → Spec R` over the affine base `Spec R`. The Čech cochains of the big additive structure
sheaf `𝔾_a` for this family are the additive groups of the indexed tensor powers of `B`, and the
Čech differential is the Amitsur differential `TauCeti.Amitsur.tensorPowerDifferential`: the
alternating sum of the maps inserting a unit in one slot. Thus Amitsur exactness, whenever its
hypotheses hold, computes the Čech cohomology of `𝔾_a` for this family.

The comparison combines two existing ones:

* `TauCeti.CategoryTheory.singletonCechTermIso` and
  `TauCeti.CategoryTheory.singletonCech_d_comp_termIso_hom` identify the singleton Čech
  complex with sections on finite powers of `Spec B`, with differential the alternating sum of
  restrictions along coordinate-deleting maps;
* `AlgebraicGeometry.gaTensorSectionIso`, built from the finite product comparison
  `AlgebraicGeometry.algSpecTensorIsoProduct`, identifies these sections with tensor powers
  of `B`, turning coordinate deletion into unit insertion.

This is the affine case of the calculation in Stacks Project, Theorem 59.22.4 (tag 03P2); the
theorem itself is not proved here.

## Main declarations

* `AlgebraicGeometry.singletonGaCechTensorIso`: the degree-`n` Čech term is the additive group of
  the tensor power of `B` indexed by `Fin (n + 1)`.
* `AlgebraicGeometry.singletonGaCech_d_comp_tensorIso_hom`: under this identification, the Čech
  differential is the Amitsur differential.
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace AlgebraicGeometry

universe u

variable (R : CommRingCat.{u}) (B : CommAlgCat.{u} R)

local notation "U" => Functor.obj (algSpec R) (op B)
local notation "P" => ObjectProperty.FullSubcategory.obj (Scheme.Ga (Spec R))

/-- The degree-`n` singleton Čech term of `𝔾_a` for `Spec B → Spec R` is the additive group of the
tensor power of `B` indexed by `Fin (n + 1)`. -/
def singletonGaCechTensorIso (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj (P)).X n ≅
      AddCommGrpCat.of (⨂[R] _ : Fin (n + 1), B) :=
  TauCeti.CategoryTheory.singletonCechTermIso (U) (P) n ≪≫
    gaTensorSectionIso R (fun _ : Fin (n + 1) ↦ B)

/-- The comparison reads a Čech cochain as a section on the finite power of `Spec B` and then
as an element of the tensor power. -/
theorem singletonGaCechTensorIso_hom (n : ℕ) :
    (singletonGaCechTensorIso R B n).hom =
      (TauCeti.CategoryTheory.singletonCechTermIso (U) (P) n).hom ≫
        (gaTensorSectionIso R (fun _ : Fin (n + 1) ↦ B)).hom :=
  Iso.trans_hom _ _

/-- In tensor coordinates, the singleton Čech differential of `𝔾_a` is the Amitsur differential,
the alternating sum of unit insertions. -/
@[reassoc]
theorem singletonGaCech_d_comp_tensorIso_hom (n : ℕ) :
    ((cechComplexFunctor (fun _ : PUnit.{u + 1} ↦ (U))).obj (P)).d n (n + 1) ≫
        (singletonGaCechTensorIso R B (n + 1)).hom =
      (singletonGaCechTensorIso R B n).hom ≫
        AddCommGrpCat.ofHom
          (TauCeti.Amitsur.tensorPowerDifferential (R := R) B n).toAddMonoidHom := by
  rw [singletonGaCechTensorIso_hom, singletonGaCechTensorIso_hom, Category.assoc,
    TauCeti.CategoryTheory.singletonCech_d_comp_termIso_hom_assoc]
  congr 1
  rw [Preadditive.sum_comp]
  -- Each singleton face is the map of products selecting the projections `m.succAbove k`;
  -- `singletonCechFace` is not exposed, so compare the two maps on projections.
  have hlift (m : Fin (n + 2)) : TauCeti.CategoryTheory.singletonCechFace (U) m =
      Pi.lift fun k ↦ Pi.π (fun _ : Fin (n + 2) ↦ (U)) (m.succAbove k) :=
    Pi.hom_ext _ _ fun k ↦ by rw [TauCeti.CategoryTheory.singletonCechFace_π, Pi.lift_comp_π]
  have hface (m : Fin (n + 2)) :
      (P).map (TauCeti.CategoryTheory.singletonCechFace (U) m).op ≫
          (gaTensorSectionIso R (fun _ : Fin (n + 2) ↦ B)).hom =
        (gaTensorSectionIso R (fun _ : Fin (n + 1) ↦ B)).hom ≫ AddCommGrpCat.ofHom
          (PiTensorProduct.fiberwiseMul (R := R) (A := fun _ : Fin (n + 2) ↦ B)
            m.succAbove).toAddMonoidHom := by
    rw [hlift]
    -- The family `(fun _ ↦ B) ∘ m.succAbove` of the general statement is the constant family.
    exact map_lift_op_comp_gaTensorSectionIso_hom R (fun _ : Fin (n + 2) ↦ B) m.succAbove
  simp only [Preadditive.zsmul_comp, hface, ← Preadditive.comp_zsmul, ← Preadditive.comp_sum]
  congr 1
  apply AddCommGrpCat.homAddEquiv.injective
  ext x
  rw [map_sum, AddMonoidHom.finsetSum_apply, AddCommGrpCat.homAddEquiv_apply,
    AddCommGrpCat.ofHom_apply, LinearMap.toAddMonoidHom_coe,
    TauCeti.Amitsur.tensorPowerDifferential_apply]
  -- Evaluate each signed face at `x`, peeling off the `AddCommGrpCat` and `AlgHom` wrappers.
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_zsmul, AddMonoidHom.zsmul_apply, AddCommGrpCat.homAddEquiv_apply,
    AddCommGrpCat.ofHom_apply, AlgHom.toRingHom_eq_coe, RingHom.toAddMonoidHom_eq_coe,
    AlgHom.toRingHom_toAddMonoidHom, AlgHom.coe_toAddMonoidHom]

end AlgebraicGeometry
