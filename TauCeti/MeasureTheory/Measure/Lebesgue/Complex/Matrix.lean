/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.LinearAlgebra.Complex.Orientation.Basic
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import TauCeti.Analysis.InnerProductSpace.Euclidean.Basis
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Lebesgue measure on complex matrices in real coordinates

The complex `m × n` matrices form a real vector space with the basis
`(Matrix.stdBasis ℂ m n).complexToReal` of the matrix units `E_ab` and their multiples `i E_ab`.
In its coordinates `x`, a matrix has the entries `x ((a, b), 0) + x ((a, b), 1) i`, and reading a
matrix in these coordinates preserves Lebesgue measure.

## Main results

* `Matrix.volume_preserving_stdBasis_complexToReal_equivFun_symm`: the coordinates preserve
  Lebesgue measure.

## Provenance

Adapted from the coordinates `e` in the proof of `New.RealPlace.exists_real_coordinates` in
`src/New/Spanning/Bessel/SobolevBound.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright
2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), for rectangular matrices
of any finite index types, with the measure computed from the Haar measure of a product basis.
-/

public section

open MeasureTheory TauCeti

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Reading the complex matrices in the coordinates of the real basis
`(Matrix.stdBasis ℂ m n).complexToReal` preserves Lebesgue measure. -/
theorem volume_preserving_stdBasis_complexToReal_equivFun_symm :
    MeasurePreserving (stdBasis ℂ m n).complexToReal.equivFun.symm volume volume := by
  classical
  -- Up to reindexing, the coordinates are those of the product basis of `m → n → ℂ` built from
  -- `Complex.basisOneI`, whose Haar measure is Lebesgue measure, read as a matrix.
  let b : Module.Basis (Σ _ : m, Σ _ : n, Fin 2) ℝ (m → n → ℂ) :=
    Pi.basis fun _ ↦ Pi.basis fun _ ↦ Complex.basisOneI
  let σ : (Σ _ : m, Σ _ : n, Fin 2) ≃ (m × n) × Fin 2 :=
    { toFun x := ((x.1, x.2.1), x.2.2)
      invFun y := ⟨y.1.1, y.1.2, y.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  -- `equivFunL` is `equivFun` together with its continuity, so their inverses agree as functions.
  have h : MeasurePreserving (b.reindex σ).equivFun.symm volume (b.reindex σ).addHaar :=
    (b.reindex σ).measurePreserving_equivFunL_symm
  rw [Module.Basis.addHaar_reindex] at h
  simp only [b, Module.Basis.addHaar_pi, Complex.addHaar_basisOneI, ← volume_pi] at h
  refine ((volume_preserving_ofMeasurableEquiv m n ℂ).comp h).congr ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (LinearMap.continuous_of_finiteDimensional
      (stdBasis ℂ m n).complexToReal.equivFun.symm.toLinearMap).measurable
  · ext a c
    simp [σ, Module.Basis.equivFun_symm_apply, Fintype.sum_prod_type, stdBasis_eq_single,
      single_apply, Pi.single_apply, ite_and, Finset.sum_add_distrib]

end Matrix
