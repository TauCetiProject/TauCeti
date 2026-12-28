/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Module.Right.ZeroDifferential
public import TauCeti.AlgebraicTopology.DGLocalSystem.Classical.Basic

/-!
# The cohomology of a classical local system

A classical local system `L` on `X`, read at `x` as a DG local system
(`TauCeti.classicalDGLocalSystem`), has fibre `L(x)` with zero differential. So the cohomology of
the DG module is `L(x)` itself (`TauCeti.classicalDGLocalSystemCohomologyEquiv`).

## Main definitions

* `TauCeti.classicalDGLocalSystemCohomologyEquiv`: the fibre `L(x)` is the cohomology of the DG
  local system of `L`.
-/

public section

namespace TauCeti

universe u w

variable {R : Type u} [CommRing R] {X : TopCat.{u}} (x : X)

/-- **The cohomology of a classical local system is its fibre**: the linear equivalence sending an
element of `L(x)` to its class. -/
noncomputable def classicalDGLocalSystemCohomologyEquiv (L : LocalCoefficientSystem.{u, u, w} R X) :
    L.obj (FundamentalGroupoid.mk x) ≃ₗ[R]
      (classicalDGLocalSystem x L).isDGRightModule.Cohomology :=
  (isDGRightModule_fiber L).cohomologyEquivOfEqZero rfl

/-- The equivalence of the fibre `L(x)` with the cohomology of the DG local system of `L` sends an
element to its class. -/
theorem classicalDGLocalSystemCohomologyEquiv_apply (L : LocalCoefficientSystem.{u, u, w} R X)
    (a : L.obj (FundamentalGroupoid.mk x)) :
    classicalDGLocalSystemCohomologyEquiv x L a =
      Submodule.Quotient.mk (⟨a, (isDGRightModule_fiber L).mem_cycles.2 (LinearMap.zero_apply a)⟩ :
        (isDGRightModule_fiber L).cycles) :=
  (isDGRightModule_fiber L).cohomologyEquivOfEqZero_apply rfl a

/-- The equivalence of the fibre `L(x)` with the cohomology of the DG local system of `L` sends the
class of a cycle to the cycle. -/
@[simp]
theorem classicalDGLocalSystemCohomologyEquiv_symm_mk (L : LocalCoefficientSystem.{u, u, w} R X)
    (z : (isDGRightModule_fiber L).cycles) :
    (classicalDGLocalSystemCohomologyEquiv x L).symm (Submodule.Quotient.mk z) = z :=
  (isDGRightModule_fiber L).cohomologyEquivOfEqZero_symm_mk rfl z

end TauCeti
