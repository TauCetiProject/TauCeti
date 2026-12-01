/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrix identities for perfect pairings in dual bases

Given a finite basis `e : Module.Basis ι R T` and a perfect pairing `b : T' ≃ₗ[R] (T →ₗ[R] R)`,
the dual basis transported along `b.symm` is `e.dualBasis.map b.symm`. This module records two
basic matrix identities for this dual basis:

* `Module.Basis.toMatrix₂_dualBasis_map_symm`: the matrix of `b` in `(e.dualBasis.map b.symm, e)`
  is the identity matrix.
* `Module.Basis.transpose_toMatrix_mul_toMatrix_of_pairing`: if `f : T' →ₗ[R] T'` and
  `g : T →ₗ[R] T` satisfy `b (f (w m)) (g (e l)) = r • b (w m) (e l)` on the dual basis `w` and
  `e`, then `(f.toMatrix w w)ᵀ * g.toMatrix e e = r • 1`.
-/

public section

open Matrix

namespace Module.Basis

variable {R T T' ι : Type*} [CommSemiring R] [AddCommMonoid T] [Module R T]
  [AddCommMonoid T'] [Module R T'] [Fintype ι] [DecidableEq ι]

/-- The matrix of a perfect pairing `b : T' ≃ₗ[R] (T →ₗ[R] R)` in the dual basis
`e.dualBasis.map b.symm` and `e` is the identity matrix. -/
@[simp]
theorem toMatrix₂_dualBasis_map_symm (e : Basis ι R T) (b : T' ≃ₗ[R] (T →ₗ[R] R)) :
    LinearMap.toMatrix₂ (e.dualBasis.map b.symm) e b.toLinearMap = 1 := by
  ext m r
  simp [LinearMap.toMatrix₂_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]

/-- If `f : T' →ₗ[R] T'` and `g : T →ₗ[R] T` satisfy
`b (f (w m)) (g (e l)) = r • b (w m) (e l)` on the dual basis `w = e.dualBasis.map b.symm` and `e`
for a perfect pairing `b : T' ≃ₗ[R] (T →ₗ[R] R)`, then their matrices satisfy
`(f.toMatrix w w)ᵀ * g.toMatrix e e = r • 1`. -/
theorem transpose_toMatrix_mul_toMatrix_of_pairing (e : Basis ι R T) (b : T' ≃ₗ[R] (T →ₗ[R] R))
    {f : T' →ₗ[R] T'} {g : T →ₗ[R] T} {r : R}
    (h : ∀ m l, b (f (e.dualBasis.map b.symm m)) (g (e l)) =
      r • b (e.dualBasis.map b.symm m) (e l)) :
    (f.toMatrix (e.dualBasis.map b.symm) (e.dualBasis.map b.symm))ᵀ * g.toMatrix e e = r • 1 := by
  let w : Basis ι R T' := e.dualBasis.map b.symm
  have hB : LinearMap.toMatrix₂ w e b.toLinearMap = 1 := e.toMatrix₂_dualBasis_map_symm b
  have hcomp := LinearMap.toMatrix₂_compl₁₂ w e w e b.toLinearMap f g
  rw [hB, Matrix.mul_one] at hcomp
  rw [← hcomp, ← hB]
  ext m l
  simp only [LinearMap.toMatrix₂_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap,
    Matrix.smul_apply, w, h]

end Module.Basis
