/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Separating tensors by linear maps

Families of linear maps detecting zero in the left factor also detect zero after tensoring
with a projective right factor over a commutative semiring. Products of separating families
of linear functionals likewise detect zero tensors by contraction in both factors.
These lemmas supply the shared separation step for rational-point separation and reducedness
of tensor products of algebras. Over a field, every module is projective. In particular, over a
commutative semiring without zero divisors, the tensor product of nonzero vectors of projective
modules is nonzero (`TauCeti.tmul_ne_zero`). Over a field, the line through such a tensor product
determines the lines through the two vectors (`TauCeti.span_singleton_tmul_eq_iff`).
-/

public section

open scoped TensorProduct

namespace TauCeti

/-- Tensoring a family of linear maps detecting zero with a projective module preserves
zero detection. The maps may take values in any module. -/
theorem tensor_eq_zero_of_forall_rTensor_eq_zero
    {R M N P ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module.Projective R N]
    [AddCommMonoid P] [Module R P]
    (f : ι → M →ₗ[R] P) (hf : ∀ m, (∀ i, f i m = 0) → m = 0)
    (x : M ⊗[R] N) (hx : ∀ i, (f i).rTensor N x = 0) :
    x = 0 := by
  apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
  intro φ
  simp only [map_zero]
  apply hf
  intro i
  simpa only [← LinearMap.rTensor_def, hx i, map_zero, LinearMap.comp_id] using
    (LinearMap.tensorComponent_map φ (f i) LinearMap.id x).symm

/-- Products of separating families of linear functionals detect zero tensors when the
right factor is projective. -/
theorem tensor_eq_zero_of_forall_lid_map_eq_zero
    {R M N ι κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module.Projective R N]
    (f : ι → M →ₗ[R] R) (g : κ → N →ₗ[R] R)
    (hf : ∀ m, (∀ i, f i m = 0) → m = 0)
    (hg : ∀ n, (∀ j, g j n = 0) → n = 0)
    (x : M ⊗[R] N)
    (hx : ∀ i j, TensorProduct.lid R R (TensorProduct.map (f i) (g j) x) = 0) :
    x = 0 := by
  apply tensor_eq_zero_of_forall_rTensor_eq_zero f hf x
  intro i
  apply (TensorProduct.lid R N).injective
  simp only [map_zero]
  apply hg
  intro j
  have hcomp : (g j).comp ((TensorProduct.lid R N).toLinearMap.comp
      (TensorProduct.map (f i) LinearMap.id)) =
      (TensorProduct.lid R R).toLinearMap.comp (TensorProduct.map (f i) (g j)) := by
    ext m n
    simp
  exact (DFunLike.congr_fun hcomp x).trans (hx i j)

/-- Over a commutative semiring without zero divisors, for instance a field, the tensor product of
nonzero vectors of projective modules is nonzero: functionals not vanishing at the two vectors
contract their tensor product to a nonzero product of scalars. -/
theorem tmul_ne_zero {R M N : Type*} [CommSemiring R] [NoZeroDivisors R] [AddCommMonoid M]
    [Module R M] [Module.Projective R M] [AddCommMonoid N] [Module R N] [Module.Projective R N]
    {m : M} {n : N} (hm : m ≠ 0) (hn : n ≠ 0) : m ⊗ₜ[R] n ≠ 0 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero R hm
  obtain ⟨g, hg⟩ := Module.Projective.exists_dual_ne_zero R hn
  intro h
  apply mul_ne_zero hf hg
  simpa using congrArg (TensorProduct.lid R R ∘ TensorProduct.map f g) h

/-- **A nonzero pure tensor determines the lines through its factors.** Over a field, if `v` and `w`
are nonzero, then `v' ⊗ w'` and `v ⊗ w` span the same line exactly when `v'` and `v` do and `w'`
and `w` do. -/
theorem span_singleton_tmul_eq_iff {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {v v' : V} {w w' : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    K ∙ (v' ⊗ₜ[K] w') = K ∙ (v ⊗ₜ[K] w) ↔ K ∙ v' = K ∙ v ∧ K ∙ w' = K ∙ w := by
  simp only [Submodule.span_singleton_eq_span_singleton]
  constructor
  · rintro ⟨z, hz⟩
    -- Contract with a functional that is `1` on one of the two vectors.
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hv
    obtain ⟨g, hg⟩ := Module.Projective.exists_dual_eq_one K hw
    have h₁ : (z * g w') • v' = v := by
      simpa [hg, Units.smul_def, smul_smul] using
        congrArg ((TensorProduct.rid K V).toLinearMap ∘ₗ g.lTensor V) hz
    have h₂ : (z * f v') • w' = w := by
      simpa [hf, Units.smul_def, smul_smul] using
        congrArg ((TensorProduct.lid K W).toLinearMap ∘ₗ f.rTensor W) hz
    exact ⟨⟨Units.mk0 (z * g w') fun h ↦ hv (by simpa [h] using h₁.symm), h₁⟩,
      ⟨Units.mk0 (z * f v') fun h ↦ hw (by simpa [h] using h₂.symm), h₂⟩⟩
  · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    exact ⟨a * b, (TensorProduct.smul_tmul_smul (a : K) (b : K) v' w').symm⟩

end TauCeti
