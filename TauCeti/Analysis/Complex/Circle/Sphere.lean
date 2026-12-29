/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.UnitBall
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.Analysis.Complex.Circle.Basic

/-!
# The unit circle as the topological group of unit complex numbers

Mathlib has two models of the circle group: `Circle`, and the unit sphere `sphere (0 : ℂ) 1` with
the multiplication of `ℂ`. The homeomorphism `Circle.homeomorphSphere` between them is the identity
on underlying complex numbers, hence an isomorphism of topological groups.

## Main definitions

* `Circle.continuousMulEquivSphere`: the isomorphism `Circle ≃ₜ* sphere (0 : ℂ) 1`.
-/

public section

noncomputable section

open Metric

namespace Circle

/-- The topological groups `Circle` and `sphere (0 : ℂ) 1` are isomorphic, by the identity on
underlying complex numbers. -/
def continuousMulEquivSphere : Circle ≃ₜ* sphere (0 : ℂ) 1 where
  __ := homeomorphSphere
  map_mul' z w := Subtype.ext (by simp)

@[simp]
theorem coe_continuousMulEquivSphere_apply (z : Circle) :
    (continuousMulEquivSphere z : ℂ) = z :=
  coe_homeomorphSphere_apply z

@[simp]
theorem coe_continuousMulEquivSphere_symm_apply (z : sphere (0 : ℂ) 1) :
    (continuousMulEquivSphere.symm z : ℂ) = z :=
  coe_homeomorphSphere_symm_apply z

end Circle
