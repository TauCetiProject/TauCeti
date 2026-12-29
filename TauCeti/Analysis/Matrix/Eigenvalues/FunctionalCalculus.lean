/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Sorted eigenvalues of a monotone function of a Hermitian matrix

A function which is monotone on the spectrum of a Hermitian matrix `A` preserves the decreasing
order of the eigenvalues, so the sorted eigenvalues of `f(A)` are the values of `f` at the sorted
eigenvalues of `A`. This applies to the nonnegative real powers of a positive semidefinite matrix.

## Main results

* `Matrix.IsHermitian.eigenvalues₀_cfc`: the sorted eigenvalues of `cfc f A` for `f` monotone on
  the spectrum of `A`.
* `Matrix.PosSemidef.eigenvalues₀_rpow`: the sorted eigenvalues of `A ^ s` for `0 ≤ s`.
-/

public section

open scoped MatrixOrder ComplexOrder

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- If `f` is monotone on the spectrum of a Hermitian matrix `A`, then the sorted eigenvalues of
`cfc f A` are the values of `f` at the sorted eigenvalues of `A`. -/
theorem IsHermitian.eigenvalues₀_cfc (hA : A.IsHermitian) {f : ℝ → ℝ}
    (hf : MonotoneOn f (spectrum ℝ A)) (h : (cfc f A).IsHermitian) :
    h.eigenvalues₀ = f ∘ hA.eigenvalues₀ := by
  refine h.eigenvalues₀_eq_of_charpoly_eq (fun i j hij ↦ hf (hA.eigenvalues₀_mem_spectrum_real j)
    (hA.eigenvalues₀_mem_spectrum_real i) (hA.eigenvalues₀_antitone hij)) ?_
  rw [hA.charpoly_cfc_eq]
  exact hA.prod_comp_eigenvalues fun x ↦ Polynomial.X - Polynomial.C (f x : 𝕜)

/-- The sorted eigenvalues of a nonnegative real power `A ^ s` of a positive semidefinite matrix
are the `s`-th powers of the sorted eigenvalues of `A`. -/
theorem PosSemidef.eigenvalues₀_rpow (hA : A.PosSemidef) {s : ℝ} (hs : 0 ≤ s)
    (h : (A ^ s).IsHermitian) (i : Fin (Fintype.card n)) :
    h.eigenvalues₀ i = hA.isHermitian.eigenvalues₀ i ^ s := by
  have hA0 := hA.nonneg
  have h' : (cfc (fun x : ℝ ↦ x ^ s) A).IsHermitian := by
    rwa [← CFC.rpow_eq_cfc_real hA0]
  rw [IsHermitian.eigenvalues₀_congr (CFC.rpow_eq_cfc_real hA0) h h',
    hA.isHermitian.eigenvalues₀_cfc, Function.comp_apply]
  exact (Real.monotoneOn_rpow_Ici_of_exponent_nonneg hs).mono fun x hx ↦
    spectrum_nonneg_of_nonneg hA0 hx

end Matrix
