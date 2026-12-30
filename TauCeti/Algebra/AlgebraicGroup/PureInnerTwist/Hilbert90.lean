/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Basic
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.Hilbert90
import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Cohomology

/-!
# The groups `GLₙ` and `SLₙ` have no nontrivial pure inner twists

By Hilbert 90, each pure inner twist of `GLₙ` or of `SLₙ` over a field `k`, split by an
extension `L/k` with fixed field `k`, is isomorphic to the trivial one. For a central division
algebra `D` of degree `n > 1`, if `GL₁(D)` and `SL₁(D)` are nontrivial inner forms, the results
exclude them as pure inner forms.

## Main results

* `TauCeti.PureInnerTwist.nonempty_iso_trivial_generalLinear`: pure inner twists of `GLₙ` are
  trivial.
* `TauCeti.PureInnerTwist.nonempty_iso_trivial_specialLinear`: pure inner twists of `SLₙ` are
  trivial.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §1.
-/

public section

open CategoryTheory

namespace TauCeti.PureInnerTwist

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  [Algebra.IsInvariant k L (L ≃ₐ[k] L)] {n : ℕ}

/-- **Each pure inner twist of `GLₙ` is trivial**, for an extension `L/k` with fixed field `k`. -/
theorem nonempty_iso_trivial_generalLinear
    (P : PureInnerTwist (GeneralLinear.coordinateHopfAlgebra k n) L) :
    Nonempty (P ≅ trivial (GeneralLinear.coordinateHopfAlgebra k n) L) :=
  nonempty_iso_trivial_iff.2 (Subsingleton.elim _ _)

/-- **Each pure inner twist of `SLₙ` is trivial**, for an extension `L/k` with fixed field `k`. -/
theorem nonempty_iso_trivial_specialLinear
    (P : PureInnerTwist (SpecialLinear.coordinateHopfAlgebra k n) L) :
    Nonempty (P ≅ trivial (SpecialLinear.coordinateHopfAlgebra k n) L) :=
  nonempty_iso_trivial_iff.2 (Subsingleton.elim _ _)

end TauCeti.PureInnerTwist
