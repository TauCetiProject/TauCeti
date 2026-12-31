/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Exterior products of initial segments under triangular endomorphisms

Let `v₀, …, v_(r-1)` be vectors of a module and let `f` be an endomorphism with
`f vⱼ = ∑ᵢ Aᵢⱼ vᵢ` for an upper triangular matrix `A`. Then `f` stabilizes the span of each initial
segment of the family, and it multiplies the exterior product `v₀ ∧ ⋯ ∧ v_(k-1)` by the product
`A₀₀ ⋯ A_(k-1,k-1)` of the first `k` diagonal entries. This computes the weights of highest weight
vectors in exterior powers.

## Main results

* `exteriorPower.map_ιMulti_castLE_eq_prod_smul`: the formula above.
-/

public section

open Matrix

namespace exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r k : ℕ}

/-- If an endomorphism `f` acts on a family `v` of `r` vectors through an upper triangular matrix
`A`, that is `f (v j) = ∑ i, A i j • v i`, then `f` multiplies the exterior product of the first `k`
vectors by the product of the first `k` diagonal entries of `A`. No independence of `v` is
needed. -/
theorem map_ιMulti_castLE_eq_prod_smul {A : Matrix (Fin r) (Fin r) R} (hA : A.IsUpperTriangular)
    {f : M →ₗ[R] M} {v : Fin r → M} (hf : ∀ j, f (v j) = ∑ i, A i j • v i) (hk : k ≤ r) :
    map k f (ιMulti R k fun i ↦ v (i.castLE hk)) =
      (∏ i : Fin k, A (i.castLE hk) (i.castLE hk)) • ιMulti R k fun i ↦ v (i.castLE hk) := by
  have hA' : (A.submatrix (Fin.castLE hk) (Fin.castLE hk)).IsUpperTriangular :=
    fun i j hij ↦ hA hij
  refine (map_ιMulti_eq_det_smul (A := A.submatrix (Fin.castLE hk) (Fin.castLE hk))
    fun j ↦ ?_).trans (by rw [det_of_isUpperTriangular hA']; simp only [submatrix_apply])
  rw [hf]
  refine (Fintype.sum_of_injective _ (Fin.castLE_injective hk) _ _ (fun i hi ↦ ?_)
    fun i ↦ rfl).symm
  -- An index outside `Fin k` is larger than `j`.
  have hij : j.castLE hk < i := by
    by_contra h
    exact hi ⟨⟨i, (Fin.le_def.1 (not_lt.1 h)).trans_lt j.isLt⟩, rfl⟩
  have h0 : A i (j.castLE hk) = 0 := hA hij
  rw [h0, zero_smul]

end exteriorPower
