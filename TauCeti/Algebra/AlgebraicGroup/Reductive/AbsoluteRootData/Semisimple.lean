/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.FundamentalGroup
public import TauCeti.Algebra.AlgebraicGroup.Semisimple.Basic
import TauCeti.Algebra.AlgebraicGroup.Semisimple.AbsoluteRoot
import TauCeti.LinearAlgebra.RootSystem.CoweightLattice

/-!
# Semisimplicity of a reductive group in terms of its absolute root datum

Let `G` be a reductive group over a field `k`, not necessarily split, with an absolute root datum
with character lattice `X = X^*(T)` and cocharacter lattice `Y = X_*(T)`. This file proves that `G`
is semisimple exactly when the roots generate a subgroup of finite index in `X`, and exactly when
the coroots generate a subgroup of finite index in `Y`, that is, when the algebraic fundamental
group `π₁(G) = Y ⧸ ℤΦ^∨` is finite. This holds in every characteristic.

## Main results

* `TauCeti.AbsoluteRootData.semisimple_iff_finite_quotient_rootSpan`: `G` is semisimple exactly when
  `X ⧸ ℤΦ` is finite.
* `TauCeti.AbsoluteRootData.semisimple_iff_finite_fundamentalGroup`: `G` is semisimple exactly when
  `π₁(G)` is finite.
* `TauCeti.AbsoluteRootData.semisimple_of_subsingleton_fundamentalGroup`: `G` is semisimple if
  `π₁(G)` is trivial.

## References

* T. A. Springer, *Reductive groups*, in *Automorphic forms, representations and L-functions*
  (1979), 2.15.
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998), §1.
-/

public section

namespace TauCeti.AbsoluteRootData

universe u

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData H ι X Y)

/-- **A reductive group is semisimple exactly when its absolute root lattice has finite index** in
the characters of the maximal torus. -/
theorem semisimple_iff_finite_quotient_rootSpan :
    semisimpleCommHopfAlgProperty k H ↔ Finite (X ⧸ D.rootDatum.rootSpan ℤ) :=
  D.reductive.semisimple_iff_finite_quotient_span D.isMaximalTorus_baseChange D.characterEquiv
    D.image_range_root

/-- **A reductive group is semisimple exactly when its algebraic fundamental group is finite**, in
every characteristic. -/
theorem semisimple_iff_finite_fundamentalGroup :
    semisimpleCommHopfAlgProperty k H ↔ Finite D.fundamentalGroup :=
  have := D.finite_index
  D.semisimple_iff_finite_quotient_rootSpan.trans
    D.rootDatum.finite_quotient_rootSpan_iff_finite_quotient_corootSpan

/-- **A reductive group with trivial algebraic fundamental group is semisimple**, in every
characteristic. -/
theorem semisimple_of_subsingleton_fundamentalGroup [Subsingleton D.fundamentalGroup] :
    semisimpleCommHopfAlgProperty k H :=
  D.semisimple_iff_finite_fundamentalGroup.mpr inferInstance

end TauCeti.AbsoluteRootData
