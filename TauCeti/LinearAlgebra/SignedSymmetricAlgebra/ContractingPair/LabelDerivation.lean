/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.ContractingPair.Maps
import TauCeti.RingTheory.GradedAlgebra.SignedDerivation.Generators

/-!
# Derivations on the labels of a polynomial pair

A linear endomorphism of the labels induces an ordinary derivation acting on both
copies. It commutes with the Koszul–Tate differential. For jet labels, shifting the
multi-index this way differentiates one factor at a time, with coefficients fixed.
-/

public section

noncomputable section

namespace TauCeti.SignedSym

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {G : InternalGrading R V ℤ} {k : ℤ} {d f : Module.End R V}
  (hd : LinearMap.IsHomogeneous d G.piece G.piece k)
  (hf : LinearMap.IsHomogeneous f G.piece G.piece 0)

/-- A degree-zero endomorphism extends by the unsigned Leibniz rule. -/
theorem endDerivation_mul_of_degree_zero (a b : SignedSym G) :
    endDerivation f hf (a * b) = endDerivation f hf a * b + a * endDerivation f hf b := by
  induction a using DirectSum.Decomposition.inductionOn (signedSymPiece G) with
  | zero => simp
  | homogeneous a =>
    simpa using endDerivation_mul f hf a.property b
  | add x y hx hy =>
    simp only [add_mul, map_add, hx, hy]
    abel

/-- Commutation on the generating module suffices when one endomorphism has degree zero. -/
theorem endDerivation_commute (h : ∀ x, d (f x) = f (d x)) (a : SignedSym G) :
    endDerivation d hd (endDerivation f hf a) = endDerivation f hf (endDerivation d hd a) := by
  have hzero := eq_zero_of_signedLeibniz_of_adjoin_eq_top (𝒜 := signedSymPiece G)
    (comp_sub_smul_comp_mul_of_leibniz (signedSymPiece G) (1 : ℤˣ)
      (isHomogeneous_endDerivation d hd).map_mem (isHomogeneous_endDerivation f hf).map_mem
      (endDerivation_mul d hd) (endDerivation_mul f hf)
      (fun _ ↦ by simp) (fun _ ↦ by simp))
    (adjoin_range_generator G) (Set.forall_mem_range.2 fun x ↦ by
      -- Evaluate the unit action on the carrier, where it is ordinary integer scaling.
      change endDerivation d hd (endDerivation f hf (generator G x)) -
        (1 : ℤˣ) • endDerivation f hf (endDerivation d hd (generator G x)) = 0
      simp [h])
  have he : endDerivation d hd (endDerivation f hf a) =
      (1 : ℤˣ) • endDerivation f hf (endDerivation d hd a) :=
    sub_eq_zero.mp (LinearMap.congr_fun hzero a)
  simpa [Units.smul_def] using he

end TauCeti.SignedSym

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
  (tensorEquiv R V).toLinearMap ∘ₗ endDerivation (f.prodMap f) (prodMap_degree f) ∘ₗ
    (tensorEquiv R V).symm.toLinearMap

@[simp] theorem labelDerivation_tensorEquiv (x : SignedSym G) :
    labelDerivation f (E x) = E (endDerivation (f.prodMap f) (prodMap_degree f) x) := by
  simp [labelDerivation]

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

theorem labelDerivation_mul (a b : T) :
    labelDerivation f (a * b) = labelDerivation f a * b + a * labelDerivation f b := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  obtain ⟨y, rfl⟩ := (tensorEquiv R V).surjective b
  rw [← map_mul, labelDerivation_tensorEquiv, endDerivation_mul_of_degree_zero, map_add,
    map_mul, map_mul, labelDerivation_tensorEquiv, labelDerivation_tensorEquiv]

theorem labelDerivation_mem {p : ℤ} {a : T} (ha : a ∈ tensorPiece R V p) :
    labelDerivation f a ∈ tensorPiece R V p := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [tensorEquiv_mem_iff] at ha
  rw [labelDerivation_tensorEquiv, tensorEquiv_mem_iff]
  simpa only [add_zero] using (isHomogeneous_endDerivation _ (prodMap_degree f)).map_mem ha

theorem tensorDifferential_labelDerivation (a : T) :
    tensorDifferential R V (labelDerivation f a) =
      labelDerivation f (tensorDifferential R V a) := by
  obtain ⟨x, rfl⟩ := (tensorEquiv R V).surjective a
  rw [labelDerivation_tensorEquiv, tensorDifferential_tensorEquiv, tensorDifferential_tensorEquiv,
    labelDerivation_tensorEquiv, differential_eq_endDerivation,
    endDerivation_commute (lower_degree R V) (prodMap_degree f) (fun x ↦ by simp)]

end TauCeti.KoszulTate
