/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.Node.Basic
import TauCeti.RingTheory.Node.Normal

/-!
# Normality of the smoothings of a node

Let `R` be an integrally closed domain and `a ∈ R` nonzero. The scheme `xy = a` over `R`, the
spectrum of `TauCeti.NodeAlgebra R a`, is normal, since its coordinate ring is a normal domain
(`TauCeti.NodeAlgebra.isIntegrallyClosed`).

When `R` is a discrete valuation ring and `a` is not a unit, this is a normal surface whose special
fibre is the node `xy = 0`, which is not normal. For a uniformizer `π` the ring
`R[x, y] ⧸ (xy - πⁿ)` is thus normal for every `n`, although for `n ≥ 2` it is not regular at the
origin. Such rings arise from the case `n = 1` by base change to a ramified extension of discrete
valuation rings, which turns `π` into a power of a uniformizer times a unit.

## Main results

* `TauCeti.NodeAlgebra.isNormalScheme_Spec`: over an integrally closed domain, the scheme `xy = a`
  is normal for `a ≠ 0`.

## References

* [Stacks Project, Example 55.14.1](https://stacks.math.columbia.edu/tag/0CDC), the local model
  `xy = πⁿ` of a node over a discrete valuation ring.
-/

public section

universe u

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.NodeAlgebra

/-- **The smoothings of a node are normal.** Over an integrally closed domain `R`, the scheme
`xy = a` is normal for every nonzero `a ∈ R`. -/
theorem isNormalScheme_Spec {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {a : R}
    (ha : a ≠ 0) : IsNormalScheme (Spec (.of (NodeAlgebra R a))) :=
  have := isDomain ha
  have := isIntegrallyClosed ha
  inferInstance

end TauCeti.NodeAlgebra
