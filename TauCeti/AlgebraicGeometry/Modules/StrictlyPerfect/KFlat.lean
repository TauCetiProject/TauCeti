/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
public import TauCeti.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
import TauCeti.Algebra.Homology.Monoidal.KFlat.Total
import TauCeti.AlgebraicGeometry.VectorBundle.Flat

/-!
# Strictly perfect complexes are K-flat

A strictly perfect complex of `𝒪_X`-modules is bounded, and its terms are finite locally free,
hence flat, so it is K-flat (`AlgebraicGeometry.Scheme.Modules.isKFlat_of_isStrictlyPerfect`).
-/

public section

open CategoryTheory Limits MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A strictly perfect complex is K-flat: it is bounded, and its terms are finite locally free,
hence flat. -/
theorem isKFlat_of_isStrictlyPerfect {X : Scheme.{u}} {P : CochainComplex X.Modules ℤ}
    (hP : isStrictlyPerfect X P) : P.IsKFlat := by
  obtain ⟨a, b, _, _⟩ := (CochainComplex.bounded_iff _ P).1 ((isStrictlyPerfect_iff P).1 hP).1
  have (i : ℤ) : PreservesFiniteLimits (tensorLeft (P.X i)) :=
    preservesFiniteLimits_tensorLeft_of_isFiniteLocallyFree (((isStrictlyPerfect_iff P).1 hP).2 i)
  exact P.isKFlat_of_bounded_flat a b

end AlgebraicGeometry.Scheme.Modules
