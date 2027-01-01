/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Semireal.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import TauCeti.RingTheory.Localization.FormallyReal
import TauCeti.RingTheory.RegularLocalRing.FormallyReal

/-!
# Formally real function fields from regular points

At a regular point with formally real residue field, the local ring is formally real.
Its fraction field is the function field of the integral scheme.
-/

public section

namespace AlgebraicGeometry.Scheme

/-- An integral scheme with a regular point whose residue field is formally real has a
formally real function field. -/
theorem isSemireal_functionField_of_mem_regularLocus (X : Scheme.{u}) [IsIntegral X]
    {x : X} (hx : x ∈ X.regularLocus) [h : IsSemireal (X.residueField x)] :
    IsSemireal X.functionField := by
  have : IsRegularLocalRing (X.presheaf.stalk x) := mem_regularLocus.mp hx
  have : IsSemireal (IsLocalRing.ResidueField (X.presheaf.stalk x)) := h
  exact isFormallyReal_iff_isSemireal.mp <|
    (IsFractionRing.isFormallyReal_iff (X.presheaf.stalk x) X.functionField).mp
      (TauCeti.IsRegularLocalRing.isFormallyReal_of_residueField (X.presheaf.stalk x))

end AlgebraicGeometry.Scheme
