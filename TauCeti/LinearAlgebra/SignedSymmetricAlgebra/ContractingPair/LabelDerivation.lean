/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.Maps

/-!
# Derivations on the labels of a polynomial pair

A linear endomorphism of the labels induces an ordinary derivation acting on both
copies. It commutes with the Koszul–Tate differential. For jet labels, shifting the
multi-index this way differentiates one factor at a time, treating coefficients as constants.
-/

public section

noncomputable section

namespace TauCeti.KoszulTate

open SignedSym
open scoped TensorProduct

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [Invertible (2 : R)] (f : Module.End R V)

local notation "G" => grading R V
local notation "T" => SymmetricAlgebra R V ⊗[R] ExteriorAlgebra R V
local notation "E" => tensorEquiv R V

/-- The derivation of the polynomial tensor product induced by an endomorphism of labels. -/
def labelDerivation : Module.End R T :=
  (tensorEquiv R V).toLinearEquiv.conj
    (endDerivation (f.prodMap f) (isHomogeneous_prodMap f))

@[simp] theorem labelDerivation_tensorEquiv (x : SignedSym G) :
    labelDerivation f (E x) = E (endDerivation (f.prodMap f) (isHomogeneous_prodMap f) x) := by
  simp [labelDerivation, LinearEquiv.conj_apply_apply]

theorem labelDerivation_algebraMap (r : R) :
    labelDerivation f (algebraMap R T r) = 0 := by
  rw [← (tensorEquiv R V).commutes, labelDerivation_tensorEquiv, endDerivation_algebraMap,
    map_zero]

@[simp] theorem labelDerivation_symmetric (x : V) :
    labelDerivation f (SymmetricAlgebra.ι R V x ⊗ₜ[R] 1) =
      SymmetricAlgebra.ι R V (f x) ⊗ₜ[R] 1 := by
  rw [← tensorEquiv_c, ← tensorEquiv_c, labelDerivation_tensorEquiv, c_apply, c_apply]
  simp

@[simp] theorem labelDerivation_exterior (x : V) :
    labelDerivation f (1 ⊗ₜ[R] ExteriorAlgebra.ι R x) =
      1 ⊗ₜ[R] ExteriorAlgebra.ι R (f x) := by
  rw [← tensorEquiv_z, ← tensorEquiv_z, labelDerivation_tensorEquiv, z_apply, z_apply]
  simp

/-- The derivation induced by the labels satisfies the ordinary product rule. -/
theorem labelDerivation_mul (a b : T) :
    labelDerivation f (a * b) = labelDerivation f a * b + a * labelDerivation f b := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  obtain ⟨y, rfl⟩ := (tensorEquiv R V).surjective b
  rw [← map_mul, labelDerivation_tensorEquiv, endDerivation_mul_of_degree_zero, map_add,
    map_mul, map_mul, labelDerivation_tensorEquiv, labelDerivation_tensorEquiv]

/-- Acting on labels preserves antifield number. -/
theorem labelDerivation_mem_tensorPiece {p : ℤ} {a : T} (ha : a ∈ tensorPiece R V p) :
    labelDerivation f a ∈ tensorPiece R V p := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorEquiv_mem_tensorPiece_iff] at ha
  rw [labelDerivation_tensorEquiv, tensorEquiv_mem_tensorPiece_iff]
  simpa only [add_zero] using (isHomogeneous_endDerivation _ (isHomogeneous_prodMap f)).map_mem ha

/-- The Koszul–Tate differential commutes with derivations on the labels. -/
theorem tensorDifferential_labelDerivation (a : T) :
    tensorDifferential R V (labelDerivation f a) =
      labelDerivation f (tensorDifferential R V a) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [labelDerivation_tensorEquiv, tensorDifferential_tensorEquiv, tensorDifferential_tensorEquiv,
    labelDerivation_tensorEquiv, differential_eq_endDerivation,
    endDerivation_commute _ (isHomogeneous_lower R V) (isHomogeneous_prodMap f)
      (fun x ↦ by simp)]

end TauCeti.KoszulTate
