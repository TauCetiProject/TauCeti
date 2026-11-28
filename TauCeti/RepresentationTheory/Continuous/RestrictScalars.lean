/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars

/-!
# Restricting the scalars of a continuous representation

A continuous representation of a monoid `G` on a topological `A`-module `V` is also a continuous
representation over any ring `R` acting on `V` compatibly with `A`, in the sense of
`LinearMap.CompatibleSMul V V R A`: every continuous `A`-linear operator restricts to a continuous
`R`-linear operator. `ContRepresentation.restrictScalars` and
`ContIntertwiningMap.restrictScalars` package this restriction at the unbundled level of
`ContRepresentation` and `ContIntertwiningMap`.

## Main definitions

* `ContRepresentation.restrictScalars`: a continuous representation over `A`, read as a
  continuous representation over a compatible ring `R` with the same operators.
* `ContIntertwiningMap.restrictScalars`: a continuous intertwining map between representations
  over `A`, read as a continuous intertwining map over `R`.
-/

public section

open ContRepresentation

namespace ContRepresentation

section RestrictScalars

variable {A : Type*} [Ring A] {G : Type*} [Monoid G] {V W : Type*}
  [AddCommGroup V] [Module A V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [AddCommGroup W] [Module A W] [TopologicalSpace W] [IsTopologicalAddGroup W]

/-- A continuous representation on a topological `A`-module, read as a continuous representation
over a ring `R` acting compatibly with `A`: each operator is restricted to a continuous
`R`-linear map. Its operators are those of `π` (`ContRepresentation.restrictScalars_apply`). -/
def restrictScalars (R : Type*) [Ring R] [Module R V]
    [LinearMap.CompatibleSMul V V R A] (π : ContRepresentation A G V) :
    ContRepresentation R G V :=
  ofMonoidHom
    { toFun g := (π g).restrictScalars R
      map_one' := ContinuousLinearMap.ext fun v ↦ by simp
      map_mul' g h := ContinuousLinearMap.ext fun v ↦ by simp }

/-- Restricting the scalars of a continuous representation does not change its action on
vectors. -/
@[simp]
theorem restrictScalars_apply {R : Type*} [Ring R] [Module R V]
    [LinearMap.CompatibleSMul V V R A] (π : ContRepresentation A G V) (g : G) (v : V) :
    π.restrictScalars R g v = π g v :=
  (rfl)

variable {π₁ : ContRepresentation A G V} {π₂ : ContRepresentation A G W}

/-- A continuous intertwining map between representations on topological `A`-modules, read as a
continuous intertwining map between the scalar-restricted representations over `R`. -/
def _root_.ContIntertwiningMap.restrictScalars (R : Type*) [Ring R]
    [Module R V] [Module R W]
    [LinearMap.CompatibleSMul V V R A] [LinearMap.CompatibleSMul W W R A]
    [LinearMap.CompatibleSMul V W R A] (f : π₁ →ⁱL π₂) :
    π₁.restrictScalars R →ⁱL π₂.restrictScalars R where
  __ := f.toContinuousLinearMap.restrictScalars R
  isIntertwining' g :=
    ContinuousLinearMap.ext fun v ↦ DFunLike.congr_fun (f.isIntertwining' g) v

/-- Restricting the scalars of a continuous intertwining map does not change its underlying
function. -/
@[simp]
theorem _root_.ContIntertwiningMap.restrictScalars_apply {R : Type*} [Ring R]
    [Module R V] [Module R W]
    [LinearMap.CompatibleSMul V V R A] [LinearMap.CompatibleSMul W W R A]
    [LinearMap.CompatibleSMul V W R A] (f : π₁ →ⁱL π₂) (v : V) :
    f.restrictScalars R v = f v :=
  (rfl)

end RestrictScalars

end ContRepresentation
