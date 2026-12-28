/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Basic
public import TauCeti.Algebra.AlgebraicGroup.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.DiagonalizableGroup
import TauCeti.Algebra.AlgebraicGroup.PureInnerTwist.Cohomology

/-!
# Split tori have no nontrivial pure inner twists

By Hilbert 90, each pure inner twist of a split torus over a field `k`, split by a Galois extension
`L/k`, is isomorphic to the trivial one.

## Main results

* `TauCeti.PureInnerTwist.nonempty_iso_trivial_of_splitTorus`: for a Galois extension `L/k`, pure
  inner twists of a split torus of finite rank over `k` that are split by `L` are trivial.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.1.
-/

public section

open CategoryTheory

namespace TauCeti.PureInnerTwist

universe u

/-- **Each pure inner twist of a split torus is trivial**, for a Galois extension `L/k`. -/
theorem nonempty_iso_trivial_of_splitTorus {k L : Type u} [Field k] [Field L] [Algebra k L]
    [IsGalois k L] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (P : PureInnerTwist H.obj L) (hH : splitTorusCommHopfAlgProperty k H) :
    Nonempty (P ≅ trivial H.obj L) :=
  have := hH.subsingleton_nonabelianH1 L
  nonempty_iso_trivial_iff.2 (Subsingleton.elim _ _)

end TauCeti.PureInnerTwist
