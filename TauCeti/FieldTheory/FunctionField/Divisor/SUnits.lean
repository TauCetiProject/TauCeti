/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Unit

/-!
# Principal divisors of S-units

`TauCeti.Divisor.mem_range_unitsMap_holomorphyRing_compl_iff_support_principal_subset`
identifies the units of `holomorphyRing Sᶜ` in the function field with the functions
whose principal divisors are supported on `S`. It uses the order descriptions of
holomorphy-ring units and principal divisor support.
-/

public section

namespace TauCeti.Divisor

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- A nonzero function is an `S`-unit, i.e. comes from a unit of `holomorphyRing Sᶜ`,
if and only if its principal divisor is supported on `S`. This is the kernel condition
in the `S`-unit sequence (Milne, *Arithmetic Duality Theorems*, I §4, Lemma 4.1). -/
theorem mem_range_unitsMap_holomorphyRing_compl_iff_support_principal_subset
    (hF : IsFunctionField k F) {S : Set (Place k F)} {u : Fˣ} :
    u ∈ (Units.map ((holomorphyRing Sᶜ).val : holomorphyRing Sᶜ →* F)).range ↔
      (↑(principal hF u).support : Set (Place k F)) ⊆ S := by
  rw [mem_range_unitsMap_holomorphyRing_iff]
  simp only [Set.mem_compl_iff, Set.subset_def, Finset.mem_coe, mem_support_principal_iff]
  exact forall_congr' fun P ↦ not_imp_comm

end TauCeti.Divisor
