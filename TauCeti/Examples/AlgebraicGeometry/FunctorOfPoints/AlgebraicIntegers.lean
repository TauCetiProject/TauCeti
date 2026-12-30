/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.AlgebraicGeometry.Normalization.SpecIntegralClosure

import Mathlib.NumberTheory.Padics.PadicNumbers
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Comparison.PointsFunctor.Proper
import TauCeti.FieldTheory.IsAlgClosed.InfiniteDegree

/-!
# Properness of the functor of points of the algebraic integers

The spectrum of the algebraic integers has a proper functor of points over `ℤ`, by
`AlgebraicGeometry.Scheme.Hom.isProperOver_ringPointsToBase` for its integral structure
morphism. The structure morphism fails to be locally of finite type, so the scheme is not
proper over `ℤ`.
-/

public section

open AlgebraicGeometry

namespace TauCeti

/-- The structure morphism of the spectrum of the algebraic integers over `ℤ` is not locally of
finite type. -/
theorem not_locallyOfFiniteType_spec_algebraMap_algebraicIntegers :
    ¬ LocallyOfFiniteType (Spec.algebraMap ℤ (integralClosure ℤ (AlgebraicClosure ℚ))) := by
  refine AlgebraicGeometry.not_locallyOfFiniteType_spec_algebraMap_integralClosure_of_not_finite
    ℤ (AlgebraicClosure ℚ) ℚ ?_
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (Rat.padicValuation 2).not_finite_of_isAlgClosed (x := ((2 : ℕ) : ℚ))
    (by rw [Rat.padicValuation_self]; exact WithZero.exp_ne_zero)
    (by
      rw [Rat.padicValuation_self]
      exact fun h ↦ (by decide : (-1 : ℤ) ≠ 0) (WithZero.exp_eq_one.mp h))

example :
    (Spec (CommRingCat.of (integralClosure ℤ (AlgebraicClosure ℚ)))).ringPoints.IsProperOver
        (Spec.algebraMap ℤ (integralClosure ℤ (AlgebraicClosure ℚ))).ringPointsToBase ∧
      ¬ LocallyOfFiniteType (Spec.algebraMap ℤ (integralClosure ℤ (AlgebraicClosure ℚ))) :=
  ⟨Scheme.Hom.isProperOver_ringPointsToBase _,
    not_locallyOfFiniteType_spec_algebraMap_algebraicIntegers⟩

end TauCeti
