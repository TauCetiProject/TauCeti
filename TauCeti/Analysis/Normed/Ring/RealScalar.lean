/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Scalar compatibility in real normed rings

By `map_real_smul`, continuous multiplication on a real normed ring is compatible with
scalar multiplication in each slot: `NonUnitalNormedRing.isScalarTower_real` and
`NonUnitalNormedRing.smulCommClass_real`.
-/

public section

namespace NonUnitalNormedRing

variable (A : Type*) [NonUnitalNormedRing A] [NormedSpace ℝ A]

/-- Right multiplication in a real normed ring commutes with real scalar multiplication. -/
theorem isScalarTower_real : IsScalarTower ℝ A A :=
  ⟨fun r a b ↦ map_real_smul (AddMonoidHom.mulRight b) (continuous_mul_const b) r a⟩

/-- Left multiplication in a real normed ring commutes with real scalar multiplication. -/
theorem smulCommClass_real : SMulCommClass ℝ A A :=
  ⟨fun r a b ↦ (map_real_smul (AddMonoidHom.mulLeft a) (continuous_const_mul a) r b).symm⟩

end NonUnitalNormedRing
