/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import TauCeti.Algebra.Star.RootQuotient
import TauCeti.Algebra.Polynomial.Star
import TauCeti.LinearAlgebra.Charpoly.Aeval.Comp

/-!
# Characteristic-polynomial divisibility for matrix root quotients

For a square matrix `γ` over a commutative star ring `R` satisfying `γ * γᴴ = 1` and admitting a
polynomial left inverse `aeval γ v * γ = 1`, if `γ` is a root quotient of `N` at `γ`, then the
polynomial `X * (N.map (starRingEnd R)).comp v - N` vanishes at `γ`, so `γ.charpoly` divides its
`Fintype.card n`-th power.

## Main results

* `Polynomial.IsRootQuotient.charpoly_dvd_pow`: if a square matrix `γ` satisfies `γ * γᴴ = 1`,
  `aeval γ v * γ = 1`, and `IsRootQuotient N γ γ`, then `γ.charpoly` divides
  `(X * (N.map (starRingEnd R)).comp v - N) ^ Fintype.card n`.

## Provenance

Adapted from `New.IsRootQuotient.charpoly_dvd_pow` in `src/Lib/GaloisRep/BaseChange/GlobalRoot.lean`
of `grh-lean` (<https://github.com/lsernau/grh-lean>, commit
`647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`, Apache 2.0, Copyright 2026 Anthropic, PBC), with the
unitary hypothesis `γ ∈ U 1` weakened to `γ * γᴴ = 1`.
-/

public section

open Matrix Polynomial

namespace Polynomial.IsRootQuotient

/-- If a matrix `γ` satisfies `γ * γᴴ = 1`, `aeval γ v * γ = 1`, and `IsRootQuotient N γ γ`, then
`γ.charpoly` divides `(X * (N.map (starRingEnd R)).comp v - N) ^ Fintype.card n`. -/
theorem charpoly_dvd_pow {R n : Type*} [CommRing R] [StarRing R]
    [Fintype n] [DecidableEq n] {γ : Matrix n n R} {v N : R[X]}
    (hγ : γ * γᴴ = 1) (hv : aeval γ v * γ = 1) (hN : IsRootQuotient N γ γ) :
    γ.charpoly ∣ (X * (N.map (starRingEnd R)).comp v - N) ^ Fintype.card n := by
  let D : R[X] := X * (N.map (starRingEnd R)).comp v - N
  have h_vanish : aeval γ D = 0 := by
    rw [map_sub, map_mul, aeval_X, ← star_aeval_eq_aeval_comp hγ hv,
      isRootQuotient_iff.mp hN, sub_self]
  have h_dvd : γ.charpoly ∣ (aeval γ D).charpoly.comp D := γ.charpoly_dvd_charpoly_aeval_comp D
  rwa [h_vanish, Matrix.charpoly_zero, X_pow_comp] at h_dvd

end Polynomial.IsRootQuotient
