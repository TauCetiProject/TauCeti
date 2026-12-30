/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import TauCeti.Algebra.Category.Bilattice.Monoidal
public import TauCeti.LinearAlgebra.TensorProduct.Lattice.Pairing
import TauCeti.LinearAlgebra.Exact

/-!
# Integral duality of bilattices

Over a valuation ring the dual of a bilattice has the dual vector space and the two
integral dual lattices. Evaluation and coevaluation preserve both lattices, since each
lattice is free and full. This makes the category rigid. Both adjoint mates of a
morphism are its transpose, so that duality reverses short exact sequences.

The duality is that of Howe and Klevdal, *Admissible pairs and p-adic Hodge structures I*,
§3.2, <https://arxiv.org/abs/2308.11065>. The rigid structure follows
`TauCeti.FiniteIsocrystal.exactPairing`, using Mathlib's triangle identities for
`contractLeft` and `coevaluation`.
-/

public section

noncomputable section

open CategoryTheory TensorProduct Submodule
open scoped MonoidalCategory

universe u v

namespace TauCeti.Bilattice

section

variable {R : Type u} {K : Type v} [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
  [Algebra R K] [IsFractionRing R K]

section Pairing

variable (X : Bilattice.{v} R K)

/-- The dual vector space equipped with the two integral dual lattices. -/
abbrev dual : Bilattice.{v} R K :=
  of K (X.lattice₁.dualLattice K) (X.lattice₂.dualLattice K)

@[simp]
theorem dual_lattice₁ : X.dual.lattice₁ = X.lattice₁.dualLattice K := (rfl)

@[simp]
theorem dual_lattice₂ : X.dual.lattice₂ = X.lattice₂.dualLattice K := (rfl)

/-- The usual evaluation and coevaluation exhibit the integral dual as a right dual. -/
instance exactPairing : ExactPairing X X.dual where
  evaluation' := ofHom (contractLeft K X)
    (fun _ hz ↦ one_eq_span.le (X.lattice₁.contractLeft_mem_one hz))
    (fun _ hz ↦ one_eq_span.le (X.lattice₂.contractLeft_mem_one hz))
  coevaluation' := ofHom (coevaluation K X)
    (fun _ hx ↦ (span_le (p := (X ⊗ X.dual).lattice₁.comap
        ((coevaluation K X).restrictScalars R))).mpr
      (Set.singleton_subset_iff.mpr X.lattice₁.coevaluation_one_mem_map₂_dualLattice) hx)
    (fun _ hx ↦ (span_le (p := (X ⊗ X.dual).lattice₂.comap
        ((coevaluation K X).restrictScalars R))).mpr
      (Set.singleton_subset_iff.mpr X.lattice₂.coevaluation_one_mem_map₂_dualLattice) hx)
  coevaluation_evaluation' := by
    apply hom_ext
    simp only [hom_comp, hom_whiskerLeft, hom_whiskerRight, hom_inv_associator,
      hom_hom_rightUnitor, hom_inv_leftUnitor, LinearMap.comp_assoc]
    exact contractLeft_assoc_coevaluation K X
  evaluation_coevaluation' := by
    apply hom_ext
    simp only [hom_comp, hom_whiskerLeft, hom_whiskerRight, hom_hom_associator,
      hom_hom_leftUnitor, hom_inv_rightUnitor, LinearMap.comp_assoc]
    exact contractLeft_assoc_coevaluation' K X

@[simp]
theorem hom_exactPairing_evaluation : (ε_ X X.dual).hom = contractLeft K X := (rfl)

@[simp]
theorem hom_exactPairing_coevaluation : (η_ X X.dual).hom = coevaluation K X := (rfl)

instance : HasRightDual X := ⟨X.dual⟩

@[simp]
theorem rightDual_eq_dual : Xᘁ = X.dual := (rfl)

instance : RightRigidCategory (Bilattice.{v} R K) where

/-- By symmetry the integral dual is also a left dual. -/
instance : RigidCategory (Bilattice.{v} R K) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

@[simp]
theorem leftDual_eq_dual : (ᘁX) = X.dual := (rfl)

/-- Evaluation for the chosen right dual is the usual contraction. -/
theorem hom_exactPairing_rightDual_evaluation : (ε_ X Xᘁ).hom = contractLeft K X := (rfl)

/-- Coevaluation for the chosen right dual is the usual coevaluation. -/
theorem hom_exactPairing_rightDual_coevaluation : (η_ X Xᘁ).hom = coevaluation K X := (rfl)

/-- Left-dual evaluation contracts a vector with a functional on its right. -/
theorem hom_exactPairing_leftDual_evaluation : (ε_ (ᘁX) X).hom = contractRight K X := by
  -- The left pairing is the swapped right pairing, so evaluation starts with the braiding.
  change ((β_ X X.dual).hom ≫ ε_ X X.dual).hom = _
  rw [hom_comp, hom_hom_braiding, hom_exactPairing_evaluation]
  refine TensorProduct.ext' fun x φ ↦ ?_
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.comm_tmul,
    contractLeft_apply, contractRight_apply]

/-- Left-dual coevaluation exchanges the two factors of the coevaluation tensor. -/
theorem hom_exactPairing_leftDual_coevaluation :
    (η_ (ᘁX) X).hom =
      (TensorProduct.comm K X (Module.Dual K X)).toLinearMap ∘ₗ coevaluation K X := by
  -- The swapped pairing follows coevaluation by the inverse braiding.
  change (η_ X X.dual ≫ (β_ X.dual X).inv).hom = _
  rw [hom_comp, hom_inv_braiding, hom_exactPairing_coevaluation, TensorProduct.comm_symm]

end Pairing

variable {X Y Z : Bilattice.{v} R K}

/-- On vector spaces the categorical transpose is the ordinary dual map. -/
@[simp]
theorem hom_rightAdjointMate (f : X ⟶ Y) : (fᘁ).hom = f.hom.dualMap := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  have h := congrArg Hom.hom (rightAdjointMate_comp_evaluation f)
  simp only [hom_comp, hom_whiskerLeft, hom_whiskerRight,
    hom_exactPairing_rightDual_evaluation] at h
  have he := LinearMap.congr_fun h (φ ⊗ₜ[K] x)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    contractLeft_apply, contractLeft_apply] at he
  rw [LinearMap.dualMap_apply]
  exact he

/-- The left adjoint mate also acts by precomposition on linear functionals. -/
@[simp]
theorem hom_leftAdjointMate (f : X ⟶ Y) : (ᘁf).hom = f.hom.dualMap := by
  refine LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ ?_
  have h := congrArg Hom.hom (leftAdjointMate_comp_evaluation f)
  simp only [hom_comp, hom_whiskerLeft, hom_whiskerRight, hom_exactPairing_leftDual_evaluation] at h
  have he := LinearMap.congr_fun h (x ⊗ₜ[K] φ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
    contractRight_apply, contractRight_apply] at he
  rw [LinearMap.dualMap_apply]
  exact he

/-- Under the integral evaluation pairing the map on the first dual lattice is the
transpose of the map on the first lattice. -/
theorem dualMap_lattice₁Map_comp_dualLatticePairing (f : X ⟶ Y) :
    f.lattice₁Map.dualMap ∘ₗ (Y.lattice₁.dualLatticePairing K).toPerfPair.toLinearMap =
      (X.lattice₁.dualLatticePairing K).toPerfPair.toLinearMap ∘ₗ (fᘁ).lattice₁Map := by
  simp only [Hom.lattice₁Map_def, hom_rightAdjointMate]
  refine LinearMap.ext fun φ ↦ ?_
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.toLinearMap_toPerfPair]
    using LinearMap.congr_fun
      (dualMap_restrict_comp_dualLatticePairing _ _ f.hom f.apply_mem_lattice₁) φ

/-- Under the integral evaluation pairing the map on the second dual lattice is the
transpose of the map on the second lattice. -/
theorem dualMap_lattice₂Map_comp_dualLatticePairing (f : X ⟶ Y) :
    f.lattice₂Map.dualMap ∘ₗ (Y.lattice₂.dualLatticePairing K).toPerfPair.toLinearMap =
      (X.lattice₂.dualLatticePairing K).toPerfPair.toLinearMap ∘ₗ (fᘁ).lattice₂Map := by
  simp only [Hom.lattice₂Map_def, hom_rightAdjointMate]
  refine LinearMap.ext fun φ ↦ ?_
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.toLinearMap_toPerfPair]
    using LinearMap.congr_fun
      (dualMap_restrict_comp_dualLatticePairing _ _ f.hom f.apply_mem_lattice₂) φ

/-- Dualizing a short exact sequence of bilattices gives a short exact sequence in reverse
order. The two integral sequences can split independently, with no common splitting required. -/
theorem ShortExact.rightAdjointMate {f : X ⟶ Y} {g : Y ⟶ Z} (h : ShortExact f g) :
    ShortExact (gᘁ) (fᘁ) := by
  obtain ⟨-, he₁, hs₁⟩ := LinearMap.shortExact_of_dualMap_ladder_linearEquiv_of_projective
    h.injective_lattice₁Map h.exact_lattice₁Map h.surjective_lattice₁Map
    (dualMap_lattice₁Map_comp_dualLatticePairing f)
    (dualMap_lattice₁Map_comp_dualLatticePairing g)
  obtain ⟨-, he₂, hs₂⟩ := LinearMap.shortExact_of_dualMap_ladder_linearEquiv_of_projective
    h.injective_lattice₂Map h.exact_lattice₂Map h.surjective_lattice₂Map
    (dualMap_lattice₂Map_comp_dualLatticePairing f)
    (dualMap_lattice₂Map_comp_dualLatticePairing g)
  obtain ⟨hi, he, hs⟩ := LinearMap.shortExact_dualMap_of_projective h.injective h.exact h.surjective
  refine ⟨?_, ?_, ?_, he₁, hs₁, he₂, hs₂⟩ <;> simp only [hom_rightAdjointMate] <;> assumption

end

/-- Duality negates every elementary divisor. -/
@[simp]
theorem type_dual {R : Type u} {K : Type v} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (X : Bilattice.{v} R K) :
    X.dual.type = X.type.map Neg.neg := by
  rw [type_def, type_def]
  exact latticeElementaryDivisors_dualLattice X.lattice₁ X.lattice₂

end TauCeti.Bilattice
