/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Separating tensors by linear maps

Families of linear maps detecting zero in the left factor also detect zero after tensoring
with a projective right factor over a commutative semiring. Products of separating families
of linear functionals likewise detect zero tensors by contraction in both factors.
These lemmas supply the shared separation step for rational-point separation and reducedness
of tensor products of algebras. Over a field, every module is projective. In particular, over a
commutative semiring without zero divisors, the tensor product of nonzero vectors of projective
modules is nonzero (`TauCeti.tmul_ne_zero`).

Contractions against a projective right factor also describe the kernel of a map of the left factor.
For a given tensor, finitely many contractions are enough, and they do not depend on the map.

## Main declarations

* `TensorProduct.exists_finset_forall_tensorComponent_eq_zero_imp_map_eq_zero`: finitely many
  contractions of a tensor decide which maps of the left factor send it to zero.
* `TensorProduct.map_eq_zero_iff_forall_tensorComponent`: a map of the left factor sends a tensor
  to zero exactly when it sends each contraction to zero.
* `TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero`: a family of maps that detects zero in the left
  factor also detects zero in the tensor product.
* `TauCeti.tensor_eq_zero_of_forall_lid_map_eq_zero`: products of separating families of functionals
  detect zero tensors.
* `TauCeti.tmul_ne_zero`: the tensor product of nonzero vectors is nonzero.
-/

public section

open scoped TensorProduct

namespace TensorProduct

universe u v w x

variable {R : Type u} {M : Type v} {N : Type w} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- If the right factor is projective, then finitely many contractions of a tensor `x` against
functionals on this factor decide which linear maps of the left factor send `x` to zero. -/
theorem exists_finset_forall_tensorComponent_eq_zero_imp_map_eq_zero [Module.Projective R N]
    (x : M ⊗[R] N) :
    ∃ s : Finset (Module.Dual R N), ∀ {P : Type x} [AddCommMonoid P] [Module R P] (f : M →ₗ[R] P),
      (∀ φ ∈ s, f (_root_.LinearMap.tensorComponent φ x) = 0) →
        map f (LinearMap.id : N →ₗ[R] N) x = 0 := by
  classical
  obtain ⟨i, hi⟩ := Module.projective_def'.mp (inferInstance : Module.Projective R N)
  let b := Finsupp.basisSingleOne (R := R) (ι := N)
  -- The coordinates of `x` in the free module that contains `N` have finite support.
  let c := equivFinsuppOfBasisRight b (map LinearMap.id i x)
  refine ⟨c.support.image fun n ↦ b.coord n ∘ₗ i, fun {P} _ _ f hf ↦ ?_⟩
  have h : map f i x = 0 := by
    apply (equivFinsuppOfBasisRight b (M := P)).injective
    ext n
    rw [map_zero, zero_apply, equivFinsuppOfBasisRight_apply_eq_tensorComponent,
      _root_.LinearMap.tensorComponent_map]
    by_cases hn : n ∈ c.support
    · exact hf _ (Finset.mem_image_of_mem _ hn)
    · have hc : c n = _root_.LinearMap.tensorComponent (b.coord n ∘ₗ i) x := by
        rw [equivFinsuppOfBasisRight_apply_eq_tensorComponent,
          _root_.LinearMap.tensorComponent_map, LinearMap.id_apply]
      rw [← hc, Finsupp.notMem_support_iff.mp hn, map_zero]
  have := congrArg (map LinearMap.id (Finsupp.linearCombination R id)) h
  simpa only [map_map, LinearMap.id_comp, hi, map_zero] using this

/-- If the right factor is projective, then a linear map of the left factor sends a tensor `x` to
zero exactly when it sends each contraction of `x` against a functional on the right factor to
zero. -/
theorem map_eq_zero_iff_forall_tensorComponent {P : Type x} [AddCommMonoid P] [Module R P]
    [Module.Projective R N] (f : M →ₗ[R] P) (x : M ⊗[R] N) :
    map f (LinearMap.id : N →ₗ[R] N) x = 0 ↔
      ∀ φ : Module.Dual R N, f (_root_.LinearMap.tensorComponent φ x) = 0 := by
  refine ⟨fun h φ ↦ ?_, fun h ↦ tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_⟩
  · have hφ := congrArg (_root_.LinearMap.tensorComponent φ) h
    rwa [_root_.LinearMap.tensorComponent_map, LinearMap.comp_id, map_zero] at hφ
  · rw [_root_.LinearMap.tensorComponent_map, LinearMap.comp_id, map_zero]
    exact h φ

end TensorProduct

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

end TauCeti
