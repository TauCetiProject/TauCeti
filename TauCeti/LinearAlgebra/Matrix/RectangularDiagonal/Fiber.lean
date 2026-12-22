/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.LinearAlgebra.Matrix.RectangularDiagonal.Certificate

/-!
# Integer kernels and solution sets from a checked certificate

A `TauCeti.RawIntegerCertificate` valid for an integer matrix `M` parameterizes all integer
solutions of `M *ᵥ x = 0`, and of `M *ᵥ x = t` for a target `t` that passes its row checks, by
integer parameters on the free coordinates of `D`: the columns `j` with
`rectangularDiagonal Dᵀ j = 0`, that is, the columns without a diagonal entry or with diagonal
entry `0`. A parameter vector `p` is extended by `0` to all columns and mapped by `V`.

The parameterizations are obtained by composing `Matrix.GLFactorization.solutionEquiv` with
`Matrix.IsRectangularDiagonal.kerEquiv`.

## Main definitions

* `TauCeti.RawIntegerCertificate.integerKernelEquiv`: the integer kernel of `M` as the integer
  vectors on the free coordinates.
* `TauCeti.RawIntegerCertificate.integerSolutionEquiv`: the integer solutions of `M *ᵥ x = t` as
  the translates of `integerSolutionVector t` by the kernel.
-/

public section

open Matrix

namespace TauCeti.RawIntegerCertificate

variable {m n : ℕ} (r : RawIntegerCertificate m n) {M : Matrix (Fin m) (Fin n) ℤ}

/-- For a certificate valid for `M`, the integer vectors `p` on the free coordinates of `D`
correspond to the integer solutions of `M *ᵥ x = 0`: `p` maps to `V *ᵥ y`, where `y` extends `p`
by `0`, and `x` maps to the restriction of `Vi *ᵥ x` to the free coordinates. -/
def integerKernelEquiv (hv : r.Valid M) :
    ({j : Fin n // r.Dᵀ.rectangularDiagonal j = 0} → ℤ) ≃ {x : Fin n → ℤ // M *ᵥ x = 0} :=
  (hv.isRectangularDiagonal.kerEquiv.symm.trans
    (Equiv.subtypeEquivRight fun y ↦ by simp)).trans
      ((r.toGLFactorization M hv).solutionEquiv 0).symm

/-- The kernel vector given by the free parameters `p` is `V *ᵥ y`, where `y` extends `p` by `0`. -/
@[simp]
theorem coe_integerKernelEquiv_apply (hv : r.Valid M)
    (p : {j : Fin n // r.Dᵀ.rectangularDiagonal j = 0} → ℤ) :
    (r.integerKernelEquiv hv p : Fin n → ℤ) =
      r.V *ᵥ fun j ↦ if h : r.Dᵀ.rectangularDiagonal j = 0 then p ⟨j, h⟩ else 0 := by
  simp [integerKernelEquiv]

/-- The free parameters of a kernel vector `x` are the entries of `Vi *ᵥ x` at the free
coordinates. -/
@[simp]
theorem integerKernelEquiv_symm_apply (hv : r.Valid M) (x : {x : Fin n → ℤ // M *ᵥ x = 0})
    (j : {j : Fin n // r.Dᵀ.rectangularDiagonal j = 0}) :
    (r.integerKernelEquiv hv).symm x j = (r.Vi *ᵥ x.val) j := by
  simp [integerKernelEquiv, hv.inv_V]

/-- For a certificate valid for `M` and a target `t` passing its row checks, the integer vectors
`p` on the free coordinates of `D` correspond to the integer solutions of `M *ᵥ x = t`: `p` maps to
the kernel vector given by `p` plus `r.integerSolutionVector t`. -/
def integerSolutionEquiv (hv : r.Valid M) {t : Fin m → ℤ} (ht : r.Compatible t) :
    ({j : Fin n // r.Dᵀ.rectangularDiagonal j = 0} → ℤ) ≃ {x : Fin n → ℤ // M *ᵥ x = t} :=
  (r.integerKernelEquiv hv).trans ((Equiv.subRight (r.integerSolutionVector t)).subtypeEquiv
    fun x ↦ by simp [mulVec_sub, mulVec_integerSolutionVector hv ht, sub_eq_zero]).symm

/-- The solution given by the free parameters `p` is the kernel vector given by `p` plus
`r.integerSolutionVector t`. -/
@[simp]
theorem coe_integerSolutionEquiv_apply (hv : r.Valid M) {t : Fin m → ℤ} (ht : r.Compatible t)
    (p : {j : Fin n // r.Dᵀ.rectangularDiagonal j = 0} → ℤ) :
    (r.integerSolutionEquiv hv ht p : Fin n → ℤ) =
      (r.integerKernelEquiv hv p : Fin n → ℤ) + r.integerSolutionVector t := by
  simp [integerSolutionEquiv]

/-- The free parameters of a solution `x` are the entries of `Vi *ᵥ (x - integerSolutionVector t)`
at the free coordinates. -/
@[simp]
theorem integerSolutionEquiv_symm_apply (hv : r.Valid M) {t : Fin m → ℤ} (ht : r.Compatible t)
    (x : {x : Fin n → ℤ // M *ᵥ x = t}) (j : {j : Fin n // r.Dᵀ.rectangularDiagonal j = 0}) :
    (r.integerSolutionEquiv hv ht).symm x j = (r.Vi *ᵥ (x.val - r.integerSolutionVector t)) j := by
  simp [integerSolutionEquiv, integerKernelEquiv, hv.inv_V]

end TauCeti.RawIntegerCertificate
