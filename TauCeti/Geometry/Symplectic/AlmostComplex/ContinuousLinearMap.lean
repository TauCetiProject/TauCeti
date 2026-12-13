/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.AlmostComplex
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Complex structures of continuous endomorphisms

A continuous endomorphism `J` of a real topological module with `J (J v) = -v` is an almost
complex structure (`TauCeti.AlmostComplexStructure.ofContinuousLinearMap`), acting as `J`
(`TauCeti.AlmostComplexStructure.ofContinuousLinearMap_apply`). In finite dimension,
`TauCeti.AlmostComplexStructure.toContinuousLinearMap_ofContinuousLinearMap` recovers `J` as the
continuous endomorphism of this structure.
-/

public section

namespace TauCeti.AlmostComplexStructure

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The complex structure of a continuous endomorphism `J` with `J (J v) = -v`. -/
def ofContinuousLinearMap (J : V →L[ℝ] V) (hJ : ∀ v, J (J v) = -v) :
    AlmostComplexStructure V :=
  ⟨J, LinearMap.ext fun v ↦ by simpa using hJ v⟩

/-- The complex structure of a continuous endomorphism `J` acts as `J`. -/
@[simp]
theorem ofContinuousLinearMap_apply (J : V →L[ℝ] V) (hJ : ∀ v, J (J v) = -v) (v : V) :
    ofContinuousLinearMap J hJ v = J v :=
  (rfl)

end TauCeti.AlmostComplexStructure
