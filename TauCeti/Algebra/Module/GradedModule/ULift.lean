/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.ChangeScalars

/-!
# Universe lifts of graded modules

A decomposition `𝓜` of an `S`-module `M` transports to one of `ULift M` over `ULift S`: restrict
the scalars of the internal grading along `ULift S → S` (`TauCeti.InternalGrading.restrictScalars`)
and map it along `ULift.moduleEquiv`. Membership is membership of the lowered element.

## Main definitions

* `TauCeti.uliftGrading`: the lifted grading.
* `TauCeti.mem_uliftGrading_iff`: membership in the lifted grading.
-/

public section

namespace TauCeti

universe uR uA uLift uι

variable {S : Type uR} {M : Type uA} [CommSemiring S] {ι : Type uι} [DecidableEq ι]
  [AddCommMonoid M] [Module S M]

/-- Transport a grading to the lifted carrier over the lifted scalars: restrict the scalars of
its internal grading and map it along `ULift.moduleEquiv`. -/
noncomputable abbrev uliftGrading (𝓜 : ι → Submodule S M) [DirectSum.Decomposition 𝓜] :
    ι → Submodule (ULift.{uLift} S) (ULift.{uLift} M) :=
  (((InternalGrading.ofDecomposition 𝓜).restrictScalars (ULift.{uLift} S)).map
    (ULift.moduleEquiv : ULift.{uLift} M ≃ₗ[ULift.{uLift} S] M).symm).piece

/-- Membership in the lifted grading is membership of the underlying element. -/
theorem mem_uliftGrading_iff (𝓜 : ι → Submodule S M) [DirectSum.Decomposition 𝓜]
    (p : ι) (x : ULift.{uLift} M) :
    x ∈ uliftGrading.{uR, uA, uLift} 𝓜 p ↔ x.down ∈ 𝓜 p := by
  rw [uliftGrading, InternalGrading.mem_map_ulift_piece_iff,
    InternalGrading.mem_restrictScalars_piece, InternalGrading.ofDecomposition_piece]

end TauCeti
