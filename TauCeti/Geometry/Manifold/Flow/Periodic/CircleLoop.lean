/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Topology.Instances.AddCircle.Coe

/-!
# Contractible periodic solutions as points of the free loop space

A contractible `T`-periodic solution of a time-dependent vector field is a curve `γ : ℝ → M` with
`γ (t + T) = γ t`. This file regards it as a point of the free loop space `C(AddCircle T, M)`
(`TauCeti.orbitCircleLoop`). For `T = 1`, `TauCeti.orbitLoop` is the same loop as a path based at
`γ 0`.

## Main definitions

* `TauCeti.orbitCircleLoop`: the point of the free loop space of a contractible periodic solution.

## Main results

* `TauCeti.injective_orbitCircleLoop`: different solutions are different loops.
* `TauCeti.nullhomotopic_orbitCircleLoop`: the loop is null-homotopic.
-/

public section

open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {X : ℝ → (x : M) → TangentSpace I x} {T : ℝ}

/-- **The point of the free loop space of a contractible periodic solution** `γ` of period `T`: the
loop `t ↦ γ t` on `AddCircle T`. -/
def orbitCircleLoop (γ : contractiblePeriodicSolutions X T) : C(AddCircle T, M) :=
  (periodic_of_mem_periodicSolutions
    (contractiblePeriodicSolutions_subset γ.property)).liftContinuousMap
      (continuous_of_mem_periodicSolutions (contractiblePeriodicSolutions_subset γ.property))

/-- The loop of `γ` sends the class of `t` to `γ t`. -/
@[simp]
theorem orbitCircleLoop_coe (γ : contractiblePeriodicSolutions X T) (t : ℝ) :
    orbitCircleLoop γ t = γ.val t :=
  Function.Periodic.liftContinuousMap_apply ..

/-- A contractible periodic solution is determined by its point of the free loop space. -/
theorem injective_orbitCircleLoop :
    Function.Injective (orbitCircleLoop : contractiblePeriodicSolutions X T → _) :=
  fun γ γ' h ↦ Subtype.ext <| funext fun t ↦ by
    simpa using congr($h (t : AddCircle T))

/-- The loop of a contractible periodic solution is null-homotopic. -/
theorem nullhomotopic_orbitCircleLoop (γ : contractiblePeriodicSolutions X T) :
    (orbitCircleLoop γ).Nullhomotopic := by
  obtain ⟨-, g, hg, hgγ⟩ := mem_contractiblePeriodicSolutions.1 γ.property
  rwa [AddCircle.continuousMap_ext_coe (g := orbitCircleLoop γ) (g' := g) fun t ↦ by simp [hgγ]]

end TauCeti
