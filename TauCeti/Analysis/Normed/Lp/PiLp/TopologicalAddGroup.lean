/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Continuous addition on `Lᵖ` products for every exponent

For every exponent `p`, including `p < 1` where `PiLp p β` carries no normed structure, the
topology and the additive group of `PiLp p β` are those of `Π i, β i`. So `PiLp p β` has
continuous addition, and is a topological additive group, as soon as every factor is. Both
instances are pulled back along `PiLp.continuousLinearEquiv p ℤ β`, a continuous additive
equivalence with `Π i, β i`.

Both classes are propositions, so for `1 ≤ p` and normed factors these instances form no diamond
with the ones coming from the normed group structure on `PiLp p β`.
-/

public section

open scoped ENNReal

namespace PiLp

variable {p : ℝ≥0∞} {ι : Type*} {β : ι → Type*} [∀ i, AddCommGroup (β i)]
  [∀ i, TopologicalSpace (β i)]

/-- For every exponent, a product `PiLp p β` of spaces with continuous addition has continuous
addition. -/
instance instContinuousAdd [∀ i, ContinuousAdd (β i)] : ContinuousAdd (PiLp p β) :=
  (PiLp.continuousLinearEquiv p ℤ β).toHomeomorph.isInducing.continuousAdd
    (PiLp.continuousLinearEquiv p ℤ β)

/-- For every exponent, a product `PiLp p β` of topological additive groups is a topological
additive group. -/
instance instIsTopologicalAddGroup [∀ i, IsTopologicalAddGroup (β i)] :
    IsTopologicalAddGroup (PiLp p β) :=
  (PiLp.continuousLinearEquiv p ℤ β).toHomeomorph.isInducing.isTopologicalAddGroup
    (PiLp.continuousLinearEquiv p ℤ β)

end PiLp
