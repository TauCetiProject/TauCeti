/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
import TauCeti.Analysis.OrthogonalPolynomials.Gaussian
import TauCeti.Analysis.OrthogonalPolynomials.Zeros

/-!
# Zeros of the Hermite polynomials

Mathlib's probabilists' Hermite polynomials are monic for the standard Gaussian
measure. Their roots in `ℝ` therefore give distinct Gauss–Hermite nodes for this
normalization (DLMF §§18.2(vi), 18.3).
-/

public section

open TauCeti.OrthogonalPolynomials

namespace Polynomial

/-- The probabilists' Hermite polynomial `Heₙ`, mapped from `ℤ[X]` to `ℝ[X]`, has
`n` simple real roots. -/
theorem roots_hermite (n : ℕ) :
    ((hermite n).map (Int.castRingHom ℝ)).roots.Nodup ∧
      ((hermite n).map (Int.castRingHom ℝ)).roots.card = n := by
  have hμ := isOrthogonalityMeasure_gaussianReal 0 one_ne_zero
  rw [← monic_gaussianReal]
  exact ⟨hμ.nodup_roots_monic n, hμ.card_roots_monic n⟩

end Polynomial
