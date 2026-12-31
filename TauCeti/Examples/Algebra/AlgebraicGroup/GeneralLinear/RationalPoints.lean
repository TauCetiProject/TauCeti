/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.RootGroups
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RationalPoints

/-!
# Density of rational points of `GL_n` from its root groups

Over an infinite field `k`, the diagonal matrices and the matrices `1 + a e_ij` with `i ≠ j` in
`GL_n(k)` generate a Zariski dense subgroup of `GL_n`. This is the density theorem for groups with
root groups, applied to `TauCeti.GeneralLinear.rootGroups`.

That all of `GL_n(k)` is Zariski dense has a direct proof by polynomials in the matrix entries, see
`TauCeti.GeneralLinear.eq_of_forall_generalLinearToPoint_apply_eq`.
-/

public section

open TauCeti.HopfIdeal WithConv

namespace TauCeti.GeneralLinear

universe u

/-- Over an infinite field, the diagonal torus and the root groups of `GL_n` generate a Zariski
dense subgroup. -/
example (k : Type u) [Field k] [Infinite k] (n : ℕ) :
    vanishingIdeal (((splitMaximalTorus k n).coordinateMap.hom.mapDomain (A := k)).range ⊔
      ⨆ i, ((rootGroups k n).rootPoints (A := k) i).range) = ⊥ :=
  (rootGroups k n).vanishingIdeal_range_sup_iSup_range_eq_bot

end TauCeti.GeneralLinear
