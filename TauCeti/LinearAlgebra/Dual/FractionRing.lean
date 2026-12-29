/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.FreeModule.FullRank
import TauCeti.LinearAlgebra.Dual.Transpose
import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Duals over the fraction field

Scalar extension to the fraction field commutes with the dual of any finite module over a
domain. This applies to integral cohomology with torsion, where finite projectivity need
not hold. The comparison is the same evaluation map as for finite projective modules.
-/

public section

namespace TauCeti.Module.Dual

open LinearMap

/-- Rationalizing a finite module and its dual gives dual vector spaces. A free submodule
of full rank gives the comparison without a finite presentation assumption. -/
theorem baseChangeEvaluation_bijective_of_isFractionRing {R : Type*} [CommRing R] [IsDomain R]
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    Function.Bijective (baseChangeEvaluation (R := R) (M := M) (A := K)) := by
  obtain ⟨F, f, a, hfree, hfin, ha, hf, hg⟩ :=
    TauCeti.exists_finite_free_submodule_comp_eq_smul (R := R) (M := M)
  have hu := IsLocalization.map_units K (⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩ :
    nonZeroDivisors R)
  have hb := baseChange_bijective_of_comp_eq_smul hf hg K hu hu
  have hd : Function.Bijective (f.dualMap.baseChange K) := by
    refine baseChange_bijective_of_comp_eq_smul (g := F.subtype.dualMap) ?_ ?_ K hu hu
    · rw [dualMap_comp_dualMap, hg, dualMap_smul, dualMap_id]
    · rw [dualMap_comp_dualMap, hf, dualMap_smul, dualMap_id]
  -- Use naturality to replace evaluation on M by evaluation on F.
  apply (Function.Bijective.of_comp_iff _ hd).mp
  rw [← LinearMap.coe_comp, baseChangeEvaluation_comp_baseChange_dualMap,
    ← baseChangeEvaluationEquiv_toLinearMap, LinearMap.coe_comp]
  exact (LinearEquiv.ofBijective _ hb).dualMap.bijective.comp
    baseChangeEvaluationEquiv.bijective

end TauCeti.Module.Dual
