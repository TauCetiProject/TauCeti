/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.Comparison

/-!
# Differential and homotopy on the polynomial tensor product

Transport the pair to the ordinary tensor product of the symmetric algebra
on the even variables with the exterior algebra on the odd variables.
Its augmentation sets all variables to zero. Both operators change antifield
number by one and the homotopy identity holds for arbitrary polynomials.
-/

public section

noncomputable section

namespace TauCeti.KoszulTate

open SignedSym
open scoped TensorProduct

variable (R V : Type*) [CommRing R] [AddCommGroup V] [Module R V] [Invertible (2 : R)]

local notation "T" => SymmetricAlgebra R V ⊗[R] ExteriorAlgebra R V
local notation "G" => grading R V
local notation "E" => tensorEquiv R V

/-- The antifield-number grading transported to the polynomial tensor product. -/
def tensorGrading : InternalGrading R T ℤ :=
  (InternalGrading.ofDecomposition (signedSymPiece G)).map (tensorEquiv R V).toLinearEquiv

/-- The submodule of polynomials of antifield number `p`. -/
abbrev tensorPiece : ℤ → Submodule R T := (tensorGrading R V).piece

theorem tensorEquiv_mem_tensorPiece_iff (p : ℤ) (a : SignedSym G) :
    E a ∈ tensorPiece R V p ↔ a ∈ signedSymPiece G p := by
  simpa only [tensorPiece, tensorGrading, InternalGrading.ofDecomposition_piece,
    AlgEquiv.toLinearEquiv_apply] using
    InternalGrading.apply_mem_map_piece_iff
      (InternalGrading.ofDecomposition (signedSymPiece G)) (tensorEquiv R V).toLinearEquiv p a

instance : SetLike.GradedMonoid (tensorPiece R V) where
  one_mem := by
    rw [← map_one E, tensorEquiv_mem_tensorPiece_iff]
    exact SetLike.one_mem_graded _
  mul_mem := by
    intro p q a b ha hb
    obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
    obtain ⟨y, rfl⟩ := (tensorEquiv R V).surjective b
    rw [tensorEquiv_mem_tensorPiece_iff] at ha hb
    rw [← map_mul, tensorEquiv_mem_tensorPiece_iff]
    exact SetLike.mul_mem_graded ha hb

instance : GradedAlgebra (tensorPiece R V) :=
  (tensorGrading R V).isInternal.gradedAlgebra

theorem symmetric_mem_tensorPiece (x : V) :
    SymmetricAlgebra.ι R V x ⊗ₜ[R] 1 ∈ tensorPiece R V 2 := by
  rw [← tensorEquiv_c, tensorEquiv_mem_tensorPiece_iff]
  exact c_mem_signedSymPiece R V x

theorem exterior_mem_tensorPiece (x : V) :
    1 ⊗ₜ[R] ExteriorAlgebra.ι R x ∈ tensorPiece R V 1 := by
  rw [← tensorEquiv_z, tensorEquiv_mem_tensorPiece_iff]
  exact z_mem_signedSymPiece R V x

/-- Evaluation at zero in both polynomial factors. -/
def tensorAugmentation : T →ₐ[R] R :=
  (augmentation G).comp (tensorEquiv R V).symm.toAlgHom

@[simp] theorem tensorAugmentation_tensorEquiv (x : SignedSym G) :
    tensorAugmentation R V (E x) = augmentation G x := by
  simp [tensorAugmentation]

@[simp] theorem tensorAugmentation_symmetric (x : V) :
    tensorAugmentation R V (SymmetricAlgebra.ι R V x ⊗ₜ[R] 1) = 0 := by
  rw [← tensorEquiv_c, tensorAugmentation_tensorEquiv, c_apply, augmentation_generator]

@[simp] theorem tensorAugmentation_exterior (x : V) :
    tensorAugmentation R V (1 ⊗ₜ[R] ExteriorAlgebra.ι R x) = 0 := by
  rw [← tensorEquiv_z, tensorAugmentation_tensorEquiv, z_apply, augmentation_generator]

/-- The polynomial differential sends each symmetric generator to its exterior partner. -/
def tensorDifferential : Module.End R T :=
  (tensorEquiv R V).toLinearMap ∘ₗ differential R V ∘ₗ (tensorEquiv R V).symm.toLinearMap

local notation "D" => tensorDifferential R V

@[simp] theorem tensorDifferential_tensorEquiv (x : SignedSym G) :
    D (E x) = E (differential R V x) := by
  simp [tensorDifferential]

theorem tensorDifferential_algebraMap (r : R) : D (algebraMap R T r) = 0 := by
  rw [← (tensorEquiv R V).commutes, tensorDifferential_tensorEquiv, differential_algebraMap,
    map_zero]

@[simp] theorem tensorDifferential_symmetric (x : V) :
    D (SymmetricAlgebra.ι R V x ⊗ₜ[R] 1) = 1 ⊗ₜ[R] ExteriorAlgebra.ι R x := by
  rw [← tensorEquiv_c, tensorDifferential_tensorEquiv, differential_c, tensorEquiv_z]

@[simp] theorem tensorDifferential_exterior (x : V) :
    D (1 ⊗ₜ[R] ExteriorAlgebra.ι R x) = 0 := by
  rw [← tensorEquiv_z, tensorDifferential_tensorEquiv, differential_z, map_zero]

@[simp] theorem tensorDifferential_tensorDifferential (a : T) : D (D a) = 0 := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  simp

theorem tensorDifferential_mem_tensorPiece {p : ℤ} {a : T} (ha : a ∈ tensorPiece R V p) :
    D a ∈ tensorPiece R V (p - 1) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorEquiv_mem_tensorPiece_iff] at ha
  rw [tensorDifferential_tensorEquiv, tensorEquiv_mem_tensorPiece_iff]
  exact (isHomogeneous_differential R V).map_mem ha

theorem tensorDifferential_mul {p : ℤ} {a : T} (ha : a ∈ tensorPiece R V p) (b : T) :
    D (a * b) = D a * b + ((-1 : ℤˣ) ^ p) • (a * D b) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  obtain ⟨y, rfl⟩ := (tensorEquiv R V).surjective b
  rw [tensorEquiv_mem_tensorPiece_iff] at ha
  rw [← map_mul, tensorDifferential_tensorEquiv, differential_mul R V ha, map_add,
    map_zsmul_unit, map_mul, map_mul, tensorDifferential_tensorEquiv,
    tensorDifferential_tensorEquiv]

@[simp] theorem tensorAugmentation_tensorDifferential (a : T) :
    tensorAugmentation R V (D a) = 0 := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorDifferential_tensorEquiv, tensorAugmentation_tensorEquiv,
    differential_eq_endDerivation, augmentation_endDerivation]

variable [Algebra ℚ R]

/-- The reverse derivation normalized by the sum of the two polynomial lengths. -/
def tensorHomotopy : Module.End R T :=
  (tensorEquiv R V).toLinearMap ∘ₗ homotopy R V ∘ₗ (tensorEquiv R V).symm.toLinearMap

local notation "H" => tensorHomotopy R V

@[simp] theorem tensorHomotopy_tensorEquiv (x : SignedSym G) :
    H (E x) = E (homotopy R V x) := by
  simp [tensorHomotopy]

theorem tensorHomotopy_algebraMap (r : R) : H (algebraMap R T r) = 0 := by
  rw [← (tensorEquiv R V).commutes, tensorHomotopy_tensorEquiv, homotopy_algebraMap, map_zero]

@[simp] theorem tensorHomotopy_symmetric (x : V) :
    H (SymmetricAlgebra.ι R V x ⊗ₜ[R] 1) = 0 := by
  rw [← tensorEquiv_c, tensorHomotopy_tensorEquiv, homotopy_c, map_zero]

@[simp] theorem tensorHomotopy_exterior (x : V) :
    H (1 ⊗ₜ[R] ExteriorAlgebra.ι R x) = SymmetricAlgebra.ι R V x ⊗ₜ[R] 1 := by
  rw [← tensorEquiv_z, tensorHomotopy_tensorEquiv, homotopy_z, tensorEquiv_c]

@[simp] theorem tensorHomotopy_tensorHomotopy (a : T) : H (H a) = 0 := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  simp

theorem tensorHomotopy_mem_tensorPiece {p : ℤ} {a : T} (ha : a ∈ tensorPiece R V p) :
    H a ∈ tensorPiece R V (p + 1) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorEquiv_mem_tensorPiece_iff] at ha
  rw [tensorHomotopy_tensorEquiv, tensorEquiv_mem_tensorPiece_iff]
  exact (isHomogeneous_homotopy R V).map_mem ha

/-- The polynomial contraction is a homotopy to the inclusion of the constant term. -/
theorem tensorDifferential_tensorHomotopy_add_tensorHomotopy_tensorDifferential (a : T) :
    D (H a) + H (D a) = a - algebraMap R T (tensorAugmentation R V a) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorHomotopy_tensorEquiv, tensorDifferential_tensorEquiv,
    tensorDifferential_tensorEquiv, tensorHomotopy_tensorEquiv, ← map_add,
    differential_homotopy_add_homotopy_differential, map_sub, AlgEquiv.commutes,
    tensorAugmentation_tensorEquiv]

/-- Every cycle of nonzero antifield number bounds inside the polynomial tensor product. -/
theorem tensorDifferential_tensorHomotopy_of_cycle {p : ℤ} (hp : p ≠ 0) {a : T}
    (ha : a ∈ tensorPiece R V p) (h : D a = 0) : D (H a) = a := by
  have he : tensorAugmentation R V a = 0 := by
    obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
    rw [tensorEquiv_mem_tensorPiece_iff] at ha
    exact (tensorAugmentation_tensorEquiv R V x).trans
      (augmentation_eq_zero_of_mem_signedSymPiece hp ha)
  simpa only [h, he, map_zero, add_zero, sub_zero] using
    tensorDifferential_tensorHomotopy_add_tensorHomotopy_tensorDifferential R V a

@[simp] theorem tensorAugmentation_tensorHomotopy (a : T) :
    tensorAugmentation R V (H a) = 0 := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorHomotopy_tensorEquiv, tensorAugmentation_tensorEquiv, homotopy_eq_radialHomotopy,
    radialHomotopy_apply, invLength_endDerivation, augmentation_endDerivation]

/-- The polynomial tensor product retracts onto its constant term. -/
def tensorContraction : LinearSpecialContraction D (0 : Module.End R R) where
  incl := Algebra.linearMap R T
  proj := (tensorAugmentation R V).toLinearMap
  homotopy := H
  dM_comp_incl := by
    apply LinearMap.ext
    intro r
    simpa only [LinearMap.comp_apply, Algebra.linearMap_apply, LinearMap.zero_apply, map_zero]
      using tensorDifferential_algebraMap R V r
  proj_comp_dM := LinearMap.ext (tensorAugmentation_tensorDifferential R V)
  proj_comp_incl := LinearMap.ext fun r ↦ (tensorAugmentation R V).commutes r
  dM_comp_homotopy_add_homotopy_comp_dM :=
    LinearMap.ext (tensorDifferential_tensorHomotopy_add_tensorHomotopy_tensorDifferential R V)
  homotopy_comp_incl := LinearMap.ext (tensorHomotopy_algebraMap R V)
  proj_comp_homotopy := LinearMap.ext (tensorAugmentation_tensorHomotopy R V)
  homotopy_comp_homotopy := LinearMap.ext (tensorHomotopy_tensorHomotopy R V)

@[simp] theorem tensorContraction_incl :
    (tensorContraction R V).incl = Algebra.linearMap R T := (rfl)

@[simp] theorem tensorContraction_proj :
    (tensorContraction R V).proj = (tensorAugmentation R V).toLinearMap := (rfl)

@[simp] theorem tensorContraction_homotopy :
    (tensorContraction R V).homotopy = H := (rfl)

end TauCeti.KoszulTate
