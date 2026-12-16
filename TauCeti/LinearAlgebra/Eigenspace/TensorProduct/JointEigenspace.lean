/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenspace

/-!
# Joint eigenspaces for tensor algebra augmentations

A character of a tensor algebra `T ⊗[K] A` that fixes `T` is induced by a `K`-algebra map
`ψ : A →ₐ[K] T`. Its joint eigenspace is determined by the action of `1 ⊗ a` for `a : A`
(`AlgHom.mem_jointEigenspace_liftEquivRight_iff`). A semilinear map over a tensor algebra map
transports this eigenspace by composing the character with the scalar map and the inverse
automorphism of `A` (`LinearMap.map_mem_jointEigenspace_liftEquivRight`).
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct

namespace AlgHom

variable {K A T M : Type*} [CommSemiring K] [CommSemiring A] [CommRing T]
  [Algebra K A] [Algebra K T] [AddCommMonoid M] [Module T M] [Module (T ⊗[K] A) M]
  [IsScalarTower T (T ⊗[K] A) M]

/-- For an augmentation of the tensor algebra induced by `ψ : A →ₐ[K] T`, it suffices to test
the joint eigenvector condition on `1 ⊗ a` for `a : A`. -/
theorem mem_jointEigenspace_liftEquivRight_iff (ψ : A →ₐ[K] T) {x : M} :
    x ∈ (liftEquivRight K T A T ψ).jointEigenspace T M ↔
      ∀ a : A, (1 ⊗ₜ[K] a : T ⊗[K] A) • x = ψ a • x := by
  rw [mem_jointEigenspace]
  refine ⟨fun h a ↦ ?_, fun h t ↦ ?_⟩
  · simpa [liftEquivRight_apply] using h (1 ⊗ₜ[K] a)
  · induction t using TensorProduct.inductionOn with
    | tmul t a =>
      rw [liftEquivRight_apply, lift_tmul, Algebra.ofId_apply]
      calc
        (t ⊗ₜ[K] a) • x = t • ((1 ⊗ₜ[K] a : T ⊗[K] A) • x) := by
          rw [← smul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        _ = (t * ψ a) • x := by rw [h, mul_smul]
    | add a b ha hb => rw [map_add, add_smul, add_smul, ha, hb]

/-- Under a tensor algebra map induced by a scalar map `f` and an automorphism `σ`, a
semilinear map takes the `ψ`-eigenspace into the `f ∘ ψ ∘ σ⁻¹`-eigenspace. -/
theorem _root_.LinearMap.map_mem_jointEigenspace_liftEquivRight
    {U N : Type*} [CommRing U] [Algebra K U] [AddCommMonoid N] [Module U N]
    [Module (U ⊗[K] A) N] [IsScalarTower U (U ⊗[K] A) N]
    (f : T →ₐ[K] U) (σ : A ≃ₐ[K] A)
    (g : M →ₛₗ[(Algebra.TensorProduct.map f σ.toAlgHom).toRingHom] N)
    {ψ : A →ₐ[K] T} {x : M}
    (hx : x ∈ (liftEquivRight K T A T ψ).jointEigenspace T M) :
    g x ∈ (liftEquivRight K U A U ((f.comp ψ).comp σ.symm.toAlgHom)).jointEigenspace U N := by
  rw [mem_jointEigenspace_liftEquivRight_iff] at hx ⊢
  intro a
  have hscalar (t : T) : Algebra.TensorProduct.map f σ.toAlgHom
      (algebraMap T (T ⊗[K] A) t) = algebraMap U (U ⊗[K] A) (f t) := by
    simp [algebraMap_apply]
  have h := congrArg g (hx (σ.symm a))
  rw [← algebraMap_smul (T ⊗[K] A) (ψ (σ.symm a)), g.map_smulₛₗ, g.map_smulₛₗ] at h
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hscalar, algebraMap_smul,
    map_tmul, map_one, AlgEquiv.toAlgHom_apply, AlgEquiv.apply_symm_apply,
    AlgHom.comp_apply] using h

end AlgHom
