/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyWithCentralizers.Basic
public import TauCeti.NumberTheory.Height.RationalSubspace.Basic

/-!
# Integer vectors with full centralizers

Integer vectors with full centralizers form the family `FamilyWithCentralizers.integral`.
The members of `(FamilyWithCentralizers.integral ι).subspaces` are exactly the nonzero
finite-dimensional rational subspaces.
-/

public section

namespace TauCeti

namespace FamilyWithCentralizers

/-- Integer vectors form a family in which all vectors commute. -/
noncomputable def integral (ι : Type*) : FamilyWithCentralizers ι where
  vectors := {x | IsIntegralVector x}
  centralizer _ := ⊤
  refl _ := Submodule.mem_top
  symm _ _ _ := Submodule.mem_top
  group W _ := by
    let L := Submodule.integralVectors ℤ
      (fun i : ι ↦ (LinearMap.proj i : (ι → ℝ) →ₗ[ℤ] ℝ))
    refine ⟨L ⊓ W.restrictScalars ℤ, ?_⟩
    ext x
    simp only [Submodule.coe_inf, Set.mem_inter_iff, SetLike.mem_coe,
      Submodule.restrictScalars_mem, Set.mem_ofPred_eq, isIntegralVector_def, L]

@[simp] theorem integral_vectors (ι : Type*) :
    (integral ι).vectors = {x | IsIntegralVector x} := (rfl)

@[simp] theorem integral_centralizer {ι : Type*} (x : ι → ℝ) :
    (integral ι).centralizer x = ⊤ := (rfl)

/-- The members of `(integral ι).subspaces` are exactly the nonzero finite-dimensional
rational subspaces. -/
@[simp] theorem integral_subspaces (ι : Type*) :
    (integral ι).subspaces = rationalSubspaces ι := by
  ext W
  simp only [mem_subspaces_iff, integral_centralizer, le_top, implies_true, integral_vectors,
    true_and, mem_rationalSubspaces_iff]

end FamilyWithCentralizers

end TauCeti
