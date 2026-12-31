/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.CStarAlgebra.Extreme
import Mathlib.Analysis.Convex.KreinMilman

/-!
# Finite-dimensional C⋆-algebras are unital

A C⋆-algebra has a unit if its closed unit ball has an extreme point (`CStarAlgebra.isUnital_iff`).
In finite dimension the ball is compact, so an extreme point exists by the Krein–Milman lemma
(`TauCeti.CStarAlgebra.isUnital_of_finiteDimensional`).
-/

public section

namespace TauCeti.CStarAlgebra

/-- A finite-dimensional C⋆-algebra has a unit. Use `IsUnital.toCStarAlgebra` for the structure of
a unital C⋆-algebra. -/
theorem isUnital_of_finiteDimensional (A : Type*) [NonUnitalCStarAlgebra A]
    [FiniteDimensional ℂ A] : IsUnital A := by
  have : ProperSpace A := FiniteDimensional.proper_rclike ℂ A
  exact _root_.CStarAlgebra.isUnital_iff.2 <|
    (isCompact_closedBall (0 : A) 1).extremePoints_nonempty ⟨0, by simp⟩

end TauCeti.CStarAlgebra
