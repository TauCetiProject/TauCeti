/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.HopfAlgebra.Cointegral.Basic
public import TauCeti.Algebra.HopfAlgebra.UnitFiber
import TauCeti.Algebra.TensorProduct.MapLinear

/-!
# Translation invariance of a left cointegral

Let `H` be a commutative Hopf algebra over `k`, with affine group `G = Spec H`, and let `φ` be a
left cointegral on `H`. A `B`-point `f` of `G` gives the left translation
`AlgHom.translationAlgEquiv f` of the coordinate ring `B ⊗ H` of `G` over `B`. This file proves that
the contraction of `B ⊗ H` with `φ` does not change under this translation. In the language of
groups, `φ` is an integral of functions on `G` that is invariant under left translation by the
points of `G` with values in each algebra.

## Main results

* `LinearMap.tensorComponent_map_algHom_id`: contraction of the right factor commutes with an
  algebra map on the left factor.
* `TauCeti.IsLeftCointegral.tensorComponent_translationAlgEquiv`: the contraction with a left
  cointegral is invariant under left translation.

## References

* J. S. Milne, *Algebraic Groups* (2017), §12.l.
-/

public section

open scoped TensorProduct

/-- Contracting the right factor with a functional commutes with applying an algebra map to the
left factor. -/
theorem LinearMap.tensorComponent_map_algHom_id {R A A' C : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] [Semiring A'] [Algebra R A'] [Semiring C] [Algebra R C] (φ : Module.Dual R C)
    (f : A →ₐ[R] A') (y : A ⊗[R] C) :
    LinearMap.tensorComponent φ (Algebra.TensorProduct.map f (AlgHom.id R C) y) =
      f (LinearMap.tensorComponent φ y) := by
  rw [Algebra.TensorProduct.map_apply_eq_map, LinearMap.tensorComponent_map]
  simp

namespace TauCeti

variable {k H B : Type*} [CommSemiring k] [CommSemiring H] [HopfAlgebra k H] [CommSemiring B]
  [Algebra k B]

/-- The contraction of `B ⊗ H` with a left cointegral is invariant under the left translation by a
`B`-point `f` of the affine group with coordinate ring `H`. -/
@[simp]
theorem IsLeftCointegral.tensorComponent_translationAlgEquiv {φ : Module.Dual k H}
    (hφ : IsLeftCointegral φ) (f : H →ₐ[k] B) (z : B ⊗[k] H) :
    LinearMap.tensorComponent φ (f.translationAlgEquiv z) = LinearMap.tensorComponent φ z := by
  have h1 (h : H) : LinearMap.tensorComponent φ (f.translationAlgEquiv (1 ⊗ₜ[k] h)) =
      LinearMap.tensorComponent φ ((1 : B) ⊗ₜ[k] h) := by
    simp only [AlgHom.translationAlgEquiv_one_tmul, AlgHom.translatedAlgHom_apply,
      LinearMap.tensorComponent_map_algHom_id,
      hφ.tensorComponent_comul, map_smul, map_one, LinearMap.tensorComponent_tmul]
  induction z with
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul b h =>
    have hb : b ⊗ₜ[k] h = b • (1 : B) ⊗ₜ[k] h := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    -- The contraction is linear over `B`, because it is an extension of scalars.
    simp only [LinearMap.tensorComponent_eq_liftBaseChange] at h1 ⊢
    rw [hb, map_smul, map_smul, map_smul, h1]

end TauCeti
