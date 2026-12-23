/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Basis

/-!
# Contractions and the kernel of a map of one tensor factor

Let `N` be a projective module over a commutative semiring `R`, and let `f : M → P` be a linear map.
A tensor in `M ⊗ N` is in the kernel of `f ⊗ N` exactly when `f` sends its contractions against the
linear functionals on `N` to zero. For a given tensor, finitely many contractions are enough, and
they do not depend on `f`.

## Main declarations

* `TensorProduct.exists_finset_forall_tensorComponent_eq_zero_imp_map_eq_zero`: finitely many
  contractions of a tensor decide which maps of the left factor send it to zero.
* `TensorProduct.map_id_eq_zero_iff_forall_tensorComponent`: a map of the left factor sends a tensor
  to zero exactly when it sends each contraction to zero.
-/

public section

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
theorem map_id_eq_zero_iff_forall_tensorComponent {P : Type x} [AddCommMonoid P] [Module R P]
    [Module.Projective R N] (f : M →ₗ[R] P) (x : M ⊗[R] N) :
    map f (LinearMap.id : N →ₗ[R] N) x = 0 ↔
      ∀ φ : Module.Dual R N, f (_root_.LinearMap.tensorComponent φ x) = 0 := by
  refine ⟨fun h φ ↦ ?_, fun h ↦ tensor_eq_of_forall_tensorComponent_eq fun φ ↦ ?_⟩
  · have hφ := congrArg (_root_.LinearMap.tensorComponent φ) h
    rwa [_root_.LinearMap.tensorComponent_map, LinearMap.comp_id, map_zero] at hφ
  · rw [_root_.LinearMap.tensorComponent_map, LinearMap.comp_id, map_zero]
    exact h φ

end TensorProduct
