/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Matrix equivalences in the standard basis

The linear equivalence of a matrix with unit determinant acts by matrix-vector
multiplication in `Pi.basisFun`; its inverse acts by the inverse matrix. These evaluation
lemmas allow coordinate calculations without unfolding the equivalence or basis wrappers.

Over a domain, a matrix with a nonzero kernel vector `v` has a finite orbit `{v, 0}` under
`v ↦ M *ᵥ v`. So if every nonzero vector has an infinite orbit, the determinant is nonzero
(`Matrix.det_ne_zero_of_forall_infinite_orbit`).
-/

public section

namespace Matrix

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- In the standard basis, the linear equivalence of a matrix acts by `mulVec`. -/
theorem toLinearEquiv_basisFun_apply (N : Matrix ι ι R) (hN : IsUnit N.det)
    (x : ι → R) : N.toLinearEquiv (Pi.basisFun R ι) hN x = N *ᵥ x := by
  rw [toLinearEquiv_apply, toLin_eq_toLin', Matrix.toLin'_apply', mulVecLin_apply]

/-- In the standard basis, the inverse linear equivalence acts by the inverse matrix. -/
@[simp]
theorem toLinearEquiv_basisFun_symm_apply (N : Matrix ι ι R) (hN : IsUnit N.det)
    (x : ι → R) : (N.toLinearEquiv (Pi.basisFun R ι) hN).symm x = N⁻¹ *ᵥ x := by
  apply (N.toLinearEquiv (Pi.basisFun R ι) hN).injective
  rw [LinearEquiv.apply_symm_apply, toLinearEquiv_basisFun_apply, mulVec_mulVec,
    mul_nonsing_inv N hN, one_mulVec]

/-- If every nonzero vector `v` has an infinite orbit under `v ↦ M *ᵥ v`, then `det M ≠ 0`: a
nonzero kernel vector `v` of `M` has orbit `{v, 0}`. -/
theorem det_ne_zero_of_forall_infinite_orbit [IsDomain R] {M : Matrix ι ι R}
    (h : ∀ v : ι → R, v ≠ 0 → (Set.range fun k : ℕ ↦ (M *ᵥ ·)^[k] v).Infinite) : M.det ≠ 0 := by
  intro hM
  obtain ⟨v, hv, hker⟩ := exists_mulVec_eq_zero_iff.2 hM
  refine h v hv (((Set.finite_singleton 0).insert v).subset ?_)
  rintro _ ⟨k, rfl⟩
  rcases k with _ | k
  · exact Set.mem_insert _ _
  · refine Set.mem_insert_of_mem _ (Set.mem_singleton_iff.2 ?_)
    simp only [Function.iterate_succ_apply, hker]
    exact Function.iterate_fixed (mulVec_zero _) k

end Matrix
