/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import TauCeti.Analysis.Matrix.PosSemidef.PowerSeries

/-!
# Entrywise exponentials of positive-semidefinite matrices

A matrix, read as a kernel on its (possibly infinite) index type, stays positive semidefinite
after applying the complex exponential to every entry. The entrywise exponential is the sum of
the Schur powers `K ^ k / k!`, so this is the case of `Matrix.PosSemidef.of_hasSum_mul_pow` with
the coefficients `1 / k!`. This is the analytic input to Schoenberg's theorem on conditionally
negative semidefinite kernels.

## Main declarations

* `Matrix.PosSemidef.map_cexp`: the entrywise exponential of a positive-semidefinite kernel is
  positive semidefinite.

## References

* C. Berg, J. P. R. Christensen, P. Ressel, *Harmonic Analysis on Semigroups* (GTM 100, 1984),
  Chapter 3, §1.
-/

public section

open scoped ComplexOrder Nat

namespace Matrix

variable {n : Type*}

/-- The entrywise exponential of a positive-semidefinite kernel is positive semidefinite: it is
the sum of the Schur powers `K ^ k / k!`. -/
theorem PosSemidef.map_cexp {K : Matrix n n ℂ} (hK : K.PosSemidef) :
    (K.map Complex.exp).PosSemidef :=
  hK.of_hasSum_mul_pow (c := fun k ↦ (k ! : ℂ)⁻¹) (fun k ↦ by positivity) fun a b ↦ by
    simpa [Complex.exp_eq_exp_ℂ, div_eq_inv_mul] using NormedSpace.expSeries_div_hasSum_exp (K a b)

end Matrix
