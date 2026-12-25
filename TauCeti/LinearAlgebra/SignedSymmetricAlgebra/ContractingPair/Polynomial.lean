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

/-- The submodule of polynomials of antifield number `p`. -/
def tensorPiece (p : ℤ) : Submodule R T :=
  (signedSymPiece G p).map (tensorEquiv R V).toLinearMap

theorem tensorEquiv_mem_iff (p : ℤ) (a : SignedSym G) :
    E a ∈ tensorPiece R V p ↔ a ∈ signedSymPiece G p := by
  rw [tensorPiece, Submodule.mem_map]
  simp

theorem tensorPiece_mul {p q : ℤ} {a b : T} (ha : a ∈ tensorPiece R V p)
    (hb : b ∈ tensorPiece R V q) : a * b ∈ tensorPiece R V (p + q) := by
  obtain ⟨x, hx, rfl⟩ := ha
  obtain ⟨y, hy, rfl⟩ := hb
  exact ⟨_, SetLike.mul_mem_graded hx hy, map_mul E x y⟩

theorem symmetric_mem (x : V) :
    SymmetricAlgebra.ι R V x ⊗ₜ[R] 1 ∈ tensorPiece R V 2 :=
  ⟨_, c_mem R V x, tensorEquiv_c R V x⟩

theorem exterior_mem (x : V) :
    1 ⊗ₜ[R] ExteriorAlgebra.ι R x ∈ tensorPiece R V 1 :=
  ⟨_, z_mem R V x, tensorEquiv_z R V x⟩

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

theorem tensorDifferential_mem {p : ℤ} {a : T} (ha : a ∈ tensorPiece R V p) :
    D a ∈ tensorPiece R V (p - 1) := by
  obtain ⟨x, hx, rfl⟩ := ha
  exact ⟨_, (differential_degree R V).map_mem hx, (tensorDifferential_tensorEquiv R V x).symm⟩

theorem tensorDifferential_mul {p : ℤ} {a : T} (ha : a ∈ tensorPiece R V p) (b : T) :
    D (a * b) = D a * b + ((-1 : ℤˣ) ^ p) • (a * D b) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  obtain ⟨y, rfl⟩ := (tensorEquiv R V).surjective b
  rw [tensorEquiv_mem_iff] at ha
  rw [← map_mul, tensorDifferential_tensorEquiv, differential_mul R V ha, map_add,
    map_zsmul_unit, map_mul, map_mul, tensorDifferential_tensorEquiv,
    tensorDifferential_tensorEquiv]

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

theorem tensorHomotopy_mem {p : ℤ} {a : T} (ha : a ∈ tensorPiece R V p) :
    H a ∈ tensorPiece R V (p + 1) := by
  obtain ⟨x, hx, rfl⟩ := ha
  exact ⟨_, (homotopy_degree R V).map_mem hx, (tensorHomotopy_tensorEquiv R V x).symm⟩

/-- The polynomial contraction is a homotopy to the inclusion of the constant term. -/
theorem tensorHomotopy_identity (a : T) :
    D (H a) + H (D a) = a - algebraMap R T (tensorAugmentation R V a) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorHomotopy_tensorEquiv, tensorDifferential_tensorEquiv,
    tensorDifferential_tensorEquiv, tensorHomotopy_tensorEquiv, ← map_add,
    homotopy_identity, map_sub, AlgEquiv.commutes, tensorAugmentation_tensorEquiv]

/-- Every cycle of nonzero antifield number bounds inside the polynomial tensor product. -/
theorem tensorHomotopy_of_cycle {p : ℤ} (hp : p ≠ 0) {a : T}
    (ha : a ∈ tensorPiece R V p) (h : D a = 0) : D (H a) = a := by
  have he : tensorAugmentation R V a = 0 := by
    obtain ⟨x, hx, rfl⟩ := ha
    exact (tensorAugmentation_tensorEquiv R V x).trans
      (augmentation_eq_zero_of_mem_signedSymPiece hp hx)
  simpa only [h, he, map_zero, add_zero, sub_zero] using tensorHomotopy_identity R V a

end TauCeti.KoszulTate
