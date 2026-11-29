/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import TauCeti.Analysis.Normed.Algebra.GelfandRadius.Basic

/-!
# Spectral radius and topological nilpotence

In a complex Banach algebra, powers tend to zero exactly when the spectral radius is less
than one. This follows from the seminormed-ring Gelfand-radius criterion and Mathlib's
Gelfand formula, `spectrum.spectralRadius_eq_gelfandRadius`, and includes the zero algebra.
-/

public section

namespace TauCeti

/-- In a complex Banach algebra, powers tend to zero exactly when the spectral radius is
strictly less than one, by Mathlib's `spectrum.spectralRadius_eq_gelfandRadius` and the
seminormed-ring Gelfand-radius criterion. -/
theorem isTopologicallyNilpotent_iff_spectralRadius_lt_one {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] (a : A) :
    IsTopologicallyNilpotent a ↔ spectralRadius ℂ a < 1 := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_one]
  exact isTopologicallyNilpotent_iff_gelfandRadius_lt_one a

end TauCeti
