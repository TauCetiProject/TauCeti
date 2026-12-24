/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basis
public import TauCeti.RingTheory.PruferDomain.Basic
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.PruferDomain.Projective

/-!
# Separating tensors by linear maps

Families of linear maps detecting zero in the left factor also detect zero after tensoring
with a projective right factor over a commutative semiring. Products of separating families
of linear functionals likewise detect zero tensors by contraction in both factors.
Over a Prüfer domain, for instance a principal ideal domain, tensoring with a torsion-free
right factor also preserves zero detection when the targets of the detecting maps are flat.
These lemmas supply the shared separation step for rational-point separation and reducedness
of tensor products of algebras. Over a field, every module is projective. In particular, over a
commutative semiring without zero divisors, the tensor product of nonzero vectors of projective
modules is nonzero (`TauCeti.tmul_ne_zero`).

The Prüfer-domain version adapts `New.tensor_eq_zero_of_separating` in
`src/Lib/General/LinearAlgebra/TensorChains.lean` of the community Riemann Hypothesis repository
at `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open scoped TensorProduct

namespace TauCeti

/-- Tensoring a family of linear maps detecting zero with a projective module preserves
zero detection. The maps may take values in any modules, one for each index. -/
theorem tensor_eq_zero_of_forall_rTensor_eq_zero
    {R M N ι : Type*} {P : ι → Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module.Projective R N]
    [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
    (f : ∀ i, M →ₗ[R] P i) (hf : ∀ m, (∀ i, f i m = 0) → m = 0)
    (x : M ⊗[R] N) (hx : ∀ i, (f i).rTensor N x = 0) :
    x = 0 := by
  apply TensorProduct.tensor_eq_of_forall_tensorComponent_eq
  intro φ
  simp only [map_zero]
  apply hf
  intro i
  simpa only [← LinearMap.rTensor_def, hx i, map_zero, LinearMap.comp_id] using
    (LinearMap.tensorComponent_map φ (f i) LinearMap.id x).symm

/-- Over a Prüfer domain, a family detecting zero in the left factor detects zero after tensoring
with a torsion-free module, when the targets of the detecting maps are flat. -/
theorem tensor_eq_zero_of_forall_rTensor_eq_zero_of_isTorsionFree
    {R M N ι : Type*} {P : ι → Type*} [CommRing R] [IsDomain R] [IsPruferDomain R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [Module.IsTorsionFree R N]
    [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)] [∀ i, Module.Flat R (P i)]
    (f : ∀ i, M →ₗ[R] P i)
    (hf : ∀ m, (∀ i, f i m = 0) → m = 0)
    (x : M ⊗[R] N) (hx : ∀ i, (f i).rTensor N x = 0) :
    x = 0 := by
  obtain ⟨L, hL, hmem⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite {x}
    (Set.finite_singleton x)
  let : Module.Finite R L := hL
  obtain ⟨y, rfl⟩ := hmem (Set.mem_singleton x)
  have hy (i : ι) : (f i).rTensor L y = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := P i) L.subtype L.subtype_injective
    rw [map_zero, LinearMap.lTensor_rTensor_comm]
    exact hx i
  rw [tensor_eq_zero_of_forall_rTensor_eq_zero f hf y hy, map_zero]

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

end TauCeti
