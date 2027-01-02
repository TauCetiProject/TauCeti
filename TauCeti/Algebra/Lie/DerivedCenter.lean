/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.TraceForm

/-!
# Eigenvalues of central elements in the derived algebra

A central element acts on each of its eigenspaces by a scalar, and each eigenspace
is itself a representation. If the element belongs to the derived algebra, its trace
on that representation vanishes. Over a characteristic-zero domain,
this forces every finite free eigenspace for a nonzero scalar to vanish.

This gives the obstruction to finite-dimensional representations of affine Lie
algebras at nonzero level.
-/

public section

namespace LieModule

open LieAlgebra Module

/-- For a central element of the derived algebra and a nonzero scalar, a
finite free eigenspace over a characteristic-zero domain must vanish. -/
theorem eigenspace_toEnd_eq_bot_of_mem_center_of_mem_derivedSeries
    {K L : Type*} [CommRing K] [IsDomain K] [CharZero K] [LieRing L] [LieAlgebra K L]
    (M : Type*) [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    {z : L} (hz : z ∈ center K L) (hd : z ∈ derivedSeries K L 1)
    {a : K} (ha : a ≠ 0)
    [Module.Free K ((toEnd K L M z).eigenspace a)]
    [Module.Finite K ((toEnd K L M z).eigenspace a)] :
    (toEnd K L M z).eigenspace a = ⊥ := by
  let E : LieSubmodule K L M :=
    { (toEnd K L M z).eigenspace a with
      lie_mem := fun {x m} hm ↦
        End.mapsTo_genEigenspace_of_comm (commute_toEnd_of_mem_center_left M hz x) a 1 hm }
  have hscalar : toEnd K L E z = a • LinearMap.id := by
    rw [← E.toEnd_restrict_eq_toEnd]
    exact End.restrict_eigenspace _ _
  have ht := trace_toEnd_eq_zero_of_mem_lcs K L E le_rfl
    (derivedSeries_le_lowerCentralSeries K L 1 hd)
  rw [hscalar, map_smul, LinearMap.trace_id, smul_eq_mul] at ht
  have hdim : finrank K E = 0 := Nat.cast_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left ha)
  exact Submodule.subsingleton_iff_eq_bot.mp (finrank_zero_iff.mp hdim)

end LieModule
