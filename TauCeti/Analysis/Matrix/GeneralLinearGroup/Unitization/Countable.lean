/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.GeneralLinearGroup.StableComponent.Countable
public import TauCeti.Analysis.Matrix.GeneralLinearGroup.Unitization.Basic
public import TauCeti.Analysis.Normed.Algebra.Unitization.Separable

/-!
# `K₁` of a separable C⋆-algebra is countable

The unitization of a separable C⋆-algebra `A` is a separable Banach algebra, so its stable
component group is countable (`TauCeti.StableComponentGroup.instCountableOfSeparableSpace`).
Hence so is the `K₁`-group `TauCeti.UnitizationKOne ℂ A`, a subgroup of that stable component
group.

## Main declarations

* `TauCeti.UnitizationKOne.instCountableOfSeparableSpace`: `K₁(A)` is countable for separable `A`.
-/

public section

namespace TauCeti.UnitizationKOne

variable {A : Type*} [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A]

/-- **`K₁` of a separable C⋆-algebra is countable.** -/
instance instCountableOfSeparableSpace : Countable (UnitizationKOne ℂ A) :=
  inferInstance

end TauCeti.UnitizationKOne
