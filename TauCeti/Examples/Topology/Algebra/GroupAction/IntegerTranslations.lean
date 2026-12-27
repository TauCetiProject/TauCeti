/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.AddCircle
public import TauCeti.Topology.Algebra.GroupAction.Convergence.GeometricallyFinite
public import TauCeti.Topology.Algebra.GroupAction.OnePoint

/-!
# Integer translations of the line and the point at infinity

The group `ℤ` acts on `ℝ` by translations by the multiples of a number `p > 0`, and on the one-point
compactification of `ℝ` with the point `∞` fixed. The action on `ℝ` is properly discontinuous and
its orbit space is a circle. So `∞` is a bounded parabolic point. Its stabilizer is the whole group,
so the action on the compactification is not geometrically finite.
-/

public section

open scoped OnePoint

namespace TauCeti.PeriodLine

variable (p : ℝ) [Fact (0 < p)]

/-- The point at infinity is a bounded parabolic point for the translations of the line by the
multiples of `p`. -/
theorem isBoundedParabolicPoint_infty :
    IsBoundedParabolicPoint (Multiplicative ℤ) (∞ : OnePoint (PeriodLine p)) :=
  isBoundedParabolicPoint_infty_iff.2
    ⟨inferInstance, inferInstance, (quotientHomeomorph p).symm.compactSpace⟩

/-- This action has a peripheral subgroup, the stabilizer of the point at infinity. -/
theorem peripheralSubgroups_onePoint_nonempty :
    (peripheralSubgroups (Multiplicative ℤ) (OnePoint (PeriodLine p))).Nonempty :=
  ⟨_, (isBoundedParabolicPoint_infty p).stabilizer_mem_peripheralSubgroups⟩

omit [Fact (0 < p)] in
/-- All peripheral subgroups of this action are finitely generated. -/
theorem hasFinitelyGeneratedMembers_peripheralSubgroups_onePoint :
    (peripheralSubgroups (Multiplicative ℤ)
      (OnePoint (PeriodLine p))).HasFinitelyGeneratedMembers :=
  Set.hasFinitelyGeneratedMembers_of_commGroup _

/-- The translations of the line by the multiples of `p` do not act geometrically finitely on its
one-point compactification. -/
theorem not_isGeometricallyFiniteAction_onePoint :
    ¬ IsGeometricallyFiniteAction (Multiplicative ℤ) (OnePoint (PeriodLine p)) :=
  TauCeti.not_isGeometricallyFiniteAction_onePoint

end TauCeti.PeriodLine
