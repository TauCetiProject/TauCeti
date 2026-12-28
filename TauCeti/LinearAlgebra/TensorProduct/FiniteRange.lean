/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import TauCeti.LinearAlgebra.TensorProduct.Finiteness

/-!
# Tensoring with a finite module and maps modulo finite range

The tensor product `Q ⊗[R] N` of a finite module `Q` and a Noetherian module `N` is Noetherian
(`TensorProduct.isNoetherian_of_finite`). Since the range of `f.lTensor Q` is the image of
`Q ⊗[R] range f`, tensoring on the left with a finite module sends a linear map with Noetherian
range to one with Noetherian range (`LinearMap.HasNoetherianRange.lTensor`). So `lTensor Q` is
compatible with Mathlib's equivalence of linear maps modulo maps with Noetherian range
(`LinearMap.FiniteRangeSetoid.lTensor_equiv_lTensor`), and it sends quasi-inverses to quasi-inverses
(`LinearMap.IsQuasiInverse.lTensor`).

Since a Fredholm operator is one with a continuous quasi-inverse, this is the algebra behind the
fact that tensoring a Fredholm operator with a finite-dimensional space gives a Fredholm operator.
-/

public section

open scoped TensorProduct

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (Q : Type*) [AddCommGroup Q] [Module R Q] [Module.Finite R Q]

namespace LinearMap

/-- Tensoring on the left with a finite module sends a linear map with Noetherian range to a linear
map with Noetherian range. -/
theorem HasNoetherianRange.lTensor {f : M →ₗ[R] N} (hf : f.HasNoetherianRange) :
    (f.lTensor Q).HasNoetherianRange := by
  have : IsNoetherian R (range f) := hf
  rw [hasNoetherianRange_iff_range, lTensor_range, range_eq_map]
  infer_instance

open scoped FiniteRangeSetoid in
/-- Tensoring on the left with a finite module respects equality of linear maps modulo maps with
Noetherian range. -/
@[gcongr]
theorem FiniteRangeSetoid.lTensor_equiv_lTensor {u v : M →ₗ[R] N} (h : u ≈ v) :
    u.lTensor Q ≈ v.lTensor Q := by
  rw [equiv_iff_hasNoetherianRange] at h ⊢
  rw [← lTensor_sub]
  exact h.lTensor Q

/-- Tensoring on the left with a finite module sends a quasi-inverse of `v` to a quasi-inverse of
`v.lTensor Q`. -/
theorem IsQuasiInverse.lTensor {u : N →ₗ[R] M} {v : M →ₗ[R] N} (h : u.IsQuasiInverse v) :
    (u.lTensor Q).IsQuasiInverse (v.lTensor Q) := by
  refine ⟨?_, ?_⟩
  · rw [IsLeftQuasiInverse, ← lTensor_comp, ← lTensor_id]
    exact FiniteRangeSetoid.lTensor_equiv_lTensor Q h.1
  · rw [IsRightQuasiInverse, ← lTensor_comp, ← lTensor_id]
    exact FiniteRangeSetoid.lTensor_equiv_lTensor Q h.2

end LinearMap
