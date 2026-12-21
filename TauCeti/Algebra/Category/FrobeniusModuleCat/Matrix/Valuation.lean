/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Basic
public import TauCeti.Algebra.Order.AddGroupWithTop
import Mathlib.LinearAlgebra.Determinant

/-!
# Valuation of a Frobenius system matrix determinant

When the coefficient endomorphism preserves a valuation, the valuation of the determinant of a
Frobenius system matrix is independent of the chosen basis.
-/

public section

open Module

namespace TauCeti.FrobeniusModuleCat

universe u

/-- A valuation invariant under the coefficient endomorphism takes the same value on the
system-matrix determinant in any two bases. -/
theorem val_det_systemMatrix_eq {K : Type u} [CommRing K] [Nontrivial K] {σ : K →+* K}
    {v : AddValuation K (WithTop ℝ)} (hv : ∀ x, v (σ x) = v x)
    (M : FrobeniusModuleCat σ) {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (b : Basis ι K M.carrier) (b' : Basis κ K M.carrier) :
    v (M.systemMatrix b).val.det = v (M.systemMatrix b').val.det := by
  let e := b'.indexEquiv b
  rw [← det_systemMatrix_reindex (M := M) b' e]
  have hdet := congrArg v (det_systemMatrix_mul_det_basis_toMatrix (b'.reindex e) b)
  rw [v.map_mul, v.map_mul, hv] at hdet
  have hu : IsUnit (b.toMatrix (b'.reindex e)).det := by
    simpa only [Basis.det_apply] using b.isUnit_det (b'.reindex e)
  have hne : v (b.toMatrix (b'.reindex e)).det ≠ ⊤ := by
    change v.toValuation (b.toMatrix (b'.reindex e)).det ≠ 0
    exact (hu.map v.toValuation.toMonoidHom).ne_zero
  exact WithTop.add_right_cancel hne (by simpa only [add_comm] using hdet)

end TauCeti.FrobeniusModuleCat
