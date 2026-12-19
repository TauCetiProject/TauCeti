/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.LadderModule.Basic
public import TauCeti.QuantumGroups.UqSl2.LadderModule.HighestWeightTwo.Field.Matrices

import Mathlib.Tactic

/-!
# Native complex ladder action and field tables

These equations identify the existing native positive highest-weight-two ladder
representation over ℂ with the field-valued E/F/K tables. The final consumers
apply the table centralizer to an arbitrary actual native intertwiner.
-/

public noncomputable section

namespace TauCeti.UqSl2

variable (q : ℂ) [Fact (q ≠ 0)]

/-- The native E action has the canonical field table in the ladder basis. -/
theorem nativeLadderTwo_toMatrix_e :
    LinearMap.toMatrix (LadderModule.basis q 2 1) (LadderModule.basis q 2 1)
      (LadderModule.rep q 2 1 (e q)) = highestWeightTwoFieldE q := by
  ext i j
  rw [LinearMap.toMatrix_apply, ← LadderModule.smul_def, LadderModule.e_smul_basis]
  fin_cases i <;> fin_cases j <;>
    norm_num [highestWeightTwoFieldE, map_smul, LadderModule.basis_repr_vec]

/-- The native F action has the canonical field table in the ladder basis. -/
theorem nativeLadderTwo_toMatrix_f :
    LinearMap.toMatrix (LadderModule.basis q 2 1) (LadderModule.basis q 2 1)
      (LadderModule.rep q 2 1 (f q)) = highestWeightTwoFieldF q := by
  ext i j
  rw [LinearMap.toMatrix_apply, ← LadderModule.smul_def, LadderModule.f_smul_basis]
  fin_cases i <;> fin_cases j <;>
    norm_num [highestWeightTwoFieldF, map_smul, LadderModule.basis_repr_vec]

/-- The native K action has the canonical field table in the ladder basis. -/
theorem nativeLadderTwo_toMatrix_k :
    LinearMap.toMatrix (LadderModule.basis q 2 1) (LadderModule.basis q 2 1)
      (LadderModule.rep q 2 1 (k q)) = highestWeightTwoFieldK q := by
  ext i j
  rw [LinearMap.toMatrix_apply, ← LadderModule.smul_def, LadderModule.k_smul_basis]
  fin_cases i <;> fin_cases j <;>
    norm_num [highestWeightTwoFieldK, map_smul, Module.Basis.repr_self,
      Finsupp.single_apply, inv_pow]

/-- The native inverse-K action is the same K table at the inverse parameter. -/
theorem nativeLadderTwo_toMatrix_kInv :
    LinearMap.toMatrix (LadderModule.basis q 2 1) (LadderModule.basis q 2 1)
      (LadderModule.rep q 2 1 (kInv q)) = highestWeightTwoFieldK q⁻¹ := by
  ext i j
  rw [LinearMap.toMatrix_apply, ← LadderModule.smul_def, LadderModule.kInv_smul_basis]
  fin_cases i <;> fin_cases j <;>
    norm_num [highestWeightTwoFieldK, map_smul, Module.Basis.repr_self,
      Finsupp.single_apply, inv_pow]

end TauCeti.UqSl2
