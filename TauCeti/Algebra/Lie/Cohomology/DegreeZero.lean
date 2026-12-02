/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.ConcreteCategory
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Degree-zero Lie algebra cohomology

Mathlib's `AlternatingMap.constLinearEquivOfIsEmpty` identifies the degree-zero cochains of
the Chevalley–Eilenberg complex with the coefficient module.
The equivalence `TauCeti.LieModule.Cohomology.cohomologyZeroEquiv` identifies its degree-zero
cohomology with the Lie-invariant vectors `LieModule.maxTrivSubmodule`.
-/

public section

open CategoryTheory

namespace TauCeti.LieModule.Cohomology

variable (R L M : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]

/-- Degree-zero Chevalley–Eilenberg cohomology with coefficients in `M` is the submodule of
`M` annihilated by `L`. -/
noncomputable def cohomologyZeroEquiv : cohomology R L M 0 ≃ₗ[R] LieModule.maxTrivSubmodule R L M :=
  let e : (cochainComplex R L M).X 0 ≃ₗ[R] M :=
    AlternatingMap.constLinearEquivOfIsEmpty.symm
  (cochainComplex R L M).homologyEquivOfIncomingDEqZero (i := 0) (k := 1) (by simp) (by simp) e
    ((cochainComplex R L M).shape 0 0 (by simp))
    (Submodule.ext fun m ↦ by
      rw [Submodule.mem_map_equiv, LinearMap.mem_ker, cochainComplex_d_succ]
      have hvalue :
          (AlternatingMap.constLinearEquivOfIsEmpty m : L [⋀^Fin 0]→ₗ[R] M) ![] = m := by
        simp only [AlternatingMap.constLinearEquivOfIsEmpty_apply,
          AlternatingMap.constOfIsEmpty_apply, Function.const_apply]
      refine (d_zero_eq_zero_iff (e.symm m)).trans ?_
      exact iff_of_eq (congrArg (fun v : M ↦ v ∈ LieModule.maxTrivSubmodule R L M) hvalue))

/-- Under `cohomologyZeroEquiv`, the class of a degree-zero cocycle `z` corresponds to its value
on the empty tuple. -/
@[simp]
theorem coe_cohomologyZeroEquiv_homologyπ (z : (cochainComplex R L M).cycles 0) :
    (cohomologyZeroEquiv R L M ((cochainComplex R L M).homologyπ 0 z) : M) =
      DFunLike.coe (F := L [⋀^Fin 0]→ₗ[R] M) ((cochainComplex R L M).iCycles 0 z) ![] := by
  rw [cohomologyZeroEquiv]
  refine (HomologicalComplex.coe_homologyEquivOfIncomingDEqZero_homologyπ _ _ _ _ _ _ z).trans ?_
  let ω : L [⋀^Fin 0]→ₗ[R] M := (cochainComplex R L M).iCycles 0 z
  calc
    AlternatingMap.constLinearEquivOfIsEmpty.symm ω = ω 0 :=
      AlternatingMap.constLinearEquivOfIsEmpty_symm_apply ω
    _ = ω ![] := congrArg (fun v : Fin 0 → L ↦ ω v) (Subsingleton.elim 0 ![])

/-- Under `cohomologyZeroEquiv`, the invariant vector `m` represents the class of `z` exactly
when it is the value of `z` on the empty tuple. -/
@[simp]
theorem cohomologyZeroEquiv_symm_apply_eq_homologyπ_iff
    {m : LieModule.maxTrivSubmodule R L M} (z : (cochainComplex R L M).cycles 0) :
    (cohomologyZeroEquiv R L M).symm m = (cochainComplex R L M).homologyπ 0 z ↔
      (m : M) =
        DFunLike.coe (F := L [⋀^Fin 0]→ₗ[R] M) ((cochainComplex R L M).iCycles 0 z) ![] := by
  rw [LinearEquiv.symm_apply_eq, ← Subtype.coe_inj, coe_cohomologyZeroEquiv_homologyπ]

end TauCeti.LieModule.Cohomology
