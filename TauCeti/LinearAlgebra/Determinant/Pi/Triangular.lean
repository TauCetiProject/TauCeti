/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Logic.Equiv.Basic

/-!
# Determinants of triangular maps of dependent products

Compute the determinant from the diagonal blocks, allowing different finite free modules in
each coordinate.

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
-/

public section

namespace LinearMap

/-- Over a commutative ring, an endomorphism of a finite product of finite free modules
that preserves the filtration by initial segments of the linear order has determinant
equal to the product of the determinants of its diagonal blocks. -/
theorem det_eq_prod_det_of_apply_single_eq_zero {R ι : Type*} [CommRing R] [Fintype ι]
    [LinearOrder ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]
    (f : Module.End R (∀ i, M i)) (hf : ∀ i j, j < i → ∀ x, f (Pi.single j x) i = 0) :
    f.det = ∏ i, (proj i ∘ₗ f ∘ₗ single R M i).det := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (M i)
  have htriangular : (toMatrix (Pi.basis b) (Pi.basis b) f).BlockTriangular Sigma.fst := by
    rintro ⟨i, a⟩ ⟨j, c⟩ hij
    simp only [toMatrix_apply, Pi.basis_apply, Pi.basis_repr, hf i j hij, map_zero, zero_apply]
  rw [← det_toMatrix (Pi.basis b)]
  rw [htriangular.det_fintype]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Matrix.det_reindex_self (Equiv.sigmaSubtype i)]
  rw [← det_toMatrix (b i)]
  congr 1
  ext a c
  simp only [Matrix.toSquareBlock_def, Matrix.reindex_apply,
    Equiv.sigmaSubtype_symm_apply, Matrix.submatrix_apply, toMatrix_apply, Pi.basis_apply,
    Pi.basis_repr, comp_apply, proj_apply, coe_single]

end LinearMap
