/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Unital
import TauCeti.Analysis.CStarAlgebra.Projection.KZero.BoundedOperator
import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.FiniteDimensional
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.SwindleK1

/-!
# `K₁` of bounded operators

For an infinite-dimensional real or complex Hilbert space `H`, the algebraic `K₁` of the ring of
bounded operators on `H` is trivial (`TauCeti.AlgebraicK1.subsingleton_continuousLinearMap`), by the
Eilenberg swindle: the countable amplification of operators is the direct sum of the identity and of
itself. The stable component group is a quotient of algebraic `K₁`. For a complex Hilbert space of
finite dimension it is trivial too, so `K₁(B(H)) = 0` for every complex Hilbert space `H`, unlike
`K₀(B(H))`, which vanishes only when `H` is zero or infinite-dimensional
(`TauCeti.UnitizationKZero.subsingleton_continuousLinearMap_iff`).

## Main statements

* `TauCeti.AlgebraicK1.subsingleton_continuousLinearMap`: the algebraic `K₁` of bounded operators
  on a zero or infinite-dimensional Hilbert space is trivial.
* `TauCeti.StableComponentGroup.subsingleton_continuousLinearMap`,
  `TauCeti.UnitizationKOne.subsingleton_continuousLinearMap`: `K₁(B(H)) = 0` for every complex
  Hilbert space `H`, for the stable component group and for `K₁` through the unitization.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Section 12.2.
-/

public section

namespace TauCeti

/-- The algebraic `K₁` of the bounded operators on a zero or infinite-dimensional Hilbert space is
trivial. In positive finite dimension `n` it is `K₁(Mₙ(𝕜)) = 𝕜ˣ`. -/
theorem AlgebraicK1.subsingleton_continuousLinearMap {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    (hH : Subsingleton H ∨ ¬ FiniteDimensional 𝕜 H) : Subsingleton (AlgebraicK1 (H →L[𝕜] H)) := by
  obtain ⟨φ, s, t, hs, ht, -, hφ⟩ := exists_starAlgHom_continuousLinearMap_eq_add hH
  exact subsingleton_of_eq_add (φ := (φ : (H →L[𝕜] H) →+* (H →L[𝕜] H))) hs ht hφ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **`K₁(B(H)) = 0`**: the stable component group of the bounded operators on a complex Hilbert
space is trivial. -/
instance StableComponentGroup.subsingleton_continuousLinearMap :
    Subsingleton (StableComponentGroup (H →L[ℂ] H)) := by
  by_cases hH : FiniteDimensional ℂ H
  · have : FiniteDimensional ℂ (H →L[ℂ] H) :=
      (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := H) (F' := H)).finiteDimensional
    exact subsingleton_of_finiteDimensional
  · have := AlgebraicK1.subsingleton_continuousLinearMap (𝕜 := ℂ) (.inr hH)
    exact AlgebraicK1.toStableComponentGroup_surjective.subsingleton

/-- **`K₁(B(H)) = 0`** for a complex Hilbert space `H`, with `K₁` defined through the
unitization. -/
instance UnitizationKOne.subsingleton_continuousLinearMap :
    Subsingleton (UnitizationKOne ℂ (H →L[ℂ] H)) :=
  (unitalEquiv ℂ (H →L[ℂ] H)).toEquiv.subsingleton

end TauCeti
