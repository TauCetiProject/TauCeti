/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Curves.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.VectorBundle

/-!
# Vanishing above degree one for vector bundles on a singular curve

On a proper integral curve `X` over a field `k`, possibly singular, every vector bundle `E` of
constant rank has `Hⁿ(X, E) = 0` for all `n ≥ 2`. The normalization `ν : X^ν ⟶ X` is a finite
modification by a regular curve
(`AlgebraicGeometry.Scheme.exists_isRegular_isModification_of_isCurveOver`), on which
quasi-coherent cohomology vanishes above degree one
(`AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_of_two_le_of_isCurveOver`), and
`Hⁿ(X, E)` vanishes as soon as `Hⁿ(X^ν, ν^* E)` does
(`FiniteLocallyFreeSheaf.FixedRank.subsingleton_cohomology_iff_of_two_le_of_isModification`).
For the structure sheaf this is
`AlgebraicGeometry.Scheme.Modules.subsingleton_cohomology_trivial_of_two_le_of_isCurveOver`.

Together with finiteness of coherent cohomology on proper schemes
(`AlgebraicGeometry.Scheme.Modules.finite_cohomology_of_isProper`), this makes the truncated Euler
characteristic `χ(X, E) = dim H⁰(X, E) - dim H¹(X, E)` additive in short exact sequences of
vector bundles on every proper integral curve.

## Main results

* `FiniteLocallyFreeSheaf.FixedRank.subsingleton_cohomology_of_two_le_of_isCurveOver`:
  `Hⁿ(X, E) = 0` for `n ≥ 2` and a vector bundle `E` of constant rank on a curve over `k`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Chapter III, Theorem 2.7 (Grothendieck vanishing).
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

open Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] {r : ℕ}

/-- **Grothendieck vanishing for vector bundles on a singular curve.** On every proper integral
curve `X` over a field `k`, with no regularity or smoothness hypothesis, a vector bundle `E` of
constant rank has `Hⁿ(X, E) = 0` for all `n ≥ 2`. -/
theorem subsingleton_cohomology_of_two_le_of_isCurveOver [X.IsCurveOver k] (E : FixedRank X r)
    (n : ℕ) (hn : 2 ≤ n) : Subsingleton (Cohomology E.obj.obj n) := by
  obtain ⟨Y, _, _, _, ν, _, _, _, _⟩ :=
    Scheme.exists_isRegular_isModification_of_isCurveOver k (X := X)
  have := Scheme.IsCurveOver.isNoetherian k X
  rw [subsingleton_cohomology_iff_of_two_le_of_isModification E
    (Scheme.IsCurveOver.topologicalKrullDim_eq_one k).le ν n hn]
  exact Scheme.Modules.subsingleton_cohomology_of_two_le_of_isCurveOver k _ n hn

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

end
