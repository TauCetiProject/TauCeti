/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.StdBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.LinearAlgebra.Complex.Orientation
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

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
of any finite index types and with the measure preserved by a product decomposition.
-/

public section

open MeasureTheory TauCeti

namespace Matrix

variable {m n : Type*} [Fintype m] [Fintype n]

/-- Reading the complex matrices in the coordinates of the real basis
`(Matrix.stdBasis ℂ m n).complexToReal` preserves Lebesgue measure. -/
theorem volume_preserving_stdBasis_complexToReal_equivFun_symm :
    MeasurePreserving (stdBasis ℂ m n).complexToReal.equivFun.symm volume volume := by
  -- The index `((a, b), k)` goes to `inl (a, b)` for `k = 0` and to `inr (a, b)` for `k = 1`.
  let e : (m × n) × Fin 2 ≃ (m × n) ⊕ (m × n) :=
    (Equiv.prodComm _ _).trans ((finTwoEquiv.prodCongr (.refl _)).trans (Equiv.boolProdEquivSum _))
  have h₁ := volume_measurePreserving_piCongrLeft (fun _ ↦ ℝ) e
  have h₂ := (volume_preserving_complexToRealPi (ι := m × n)).symm
    (complexToRealPi (m × n)).toHomeomorph.toMeasurableEquiv
  have h₃ := measurePreserving_curry fun (_ : m) (_ : n) ↦ (volume : Measure ℂ)
  simp only [← volume_pi] at h₃
  refine ((volume_preserving_ofMeasurableEquiv m n ℂ).comp
    (h₃.comp (h₂.comp h₁))).congr ?_ (ae_of_all _ fun x ↦ ?_)
  · exact (LinearMap.continuous_of_finiteDimensional
      (stdBasis ℂ m n).complexToReal.equivFun.symm.toLinearMap).measurable
  · classical
    ext a b
    simp [e, Fintype.sum_prod_type, stdBasis_eq_single, single_apply, ite_and,
      Finset.sum_add_distrib, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply_eq_cast,
      finTwoEquiv]

end Matrix
