/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.NarrowClassGroup.Finite
public import TauCeti.NumberTheory.NumberField.Units.ElementaryTwoQuotient
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.NumberTheory.NumberField.Global.RayClass.Narrow.Basic

/-!
# Totally positive units modulo squares and the narrow class group

For a number field with signature $(r₁,r₂)$, the index of the squares in the totally
positive units is $2^{r₂}$ times the order of the kernel of the map from narrow to
ordinary ideal classes. In particular, over a totally real field this index is precisely
the factor by which passing to narrow classes increases the class number.

We combine the narrow ray class number formula
`TauCeti.GlobalNumberFields.card_rayClassGroup_narrowModulus_mul_index` with the
Dirichlet unit count `NumberField.units_sq_index_eq`.
-/

public section

open NumberField NumberField.InfinitePlace NumberField.NarrowClassGroup
open TauCeti.GlobalNumberFields

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- The squares of integer units are totally positive integer units. -/
theorem square_le_totallyPositiveIntegerUnits :
    Subgroup.square (𝓞 K)ˣ ≤ totallyPositiveIntegerUnits := by
  intro u hu
  obtain ⟨v, rfl⟩ := Subgroup.mem_square.mp hu
  simpa only [sq] using sq_mem_totallyPositiveIntegerUnits v

/-- Each complex place contributes a factor of two to the positive unit square index
beyond the contribution of the narrow class kernel. -/
theorem square_relIndex_totallyPositiveIntegerUnits :
    (Subgroup.square (𝓞 K)ˣ).relIndex totallyPositiveIntegerUnits =
      Nat.card (toClassGroup (K := K)).ker * 2 ^ nrComplexPlaces K := by
  have hle := square_le_totallyPositiveIntegerUnits (K := K)
  have h := card_rayClassGroup_narrowModulus_mul_index (K := K)
  rw [Nat.card_congr (narrowEquivNarrowClassGroup (K := K)).toEquiv,
    card_eq_card_classGroup_mul_card_ker, mul_assoc] at h
  have hsign := Nat.eq_of_mul_eq_mul_left Nat.card_pos h
  apply Nat.eq_of_mul_eq_mul_right (totallyPositiveIntegerUnits (K := K)).index_pos
  rw [Subgroup.relIndex_mul_index hle, units_sq_index_eq,
    NumberField.Units.rank_add_one_eq_nrRealPlaces_add_nrComplexPlaces, pow_add,
    mul_right_comm, hsign]

/-- Over a totally real field, multiplying the ordinary class number by the positive
unit square index gives the narrow class number. -/
theorem card_narrowClassGroup_eq_card_classGroup_mul_square_relIndex [IsTotallyReal K] :
    Nat.card (NarrowClassGroup K) = Nat.card (ClassGroup (𝓞 K)) *
      (Subgroup.square (𝓞 K)ˣ).relIndex totallyPositiveIntegerUnits := by
  rw [card_eq_card_classGroup_mul_card_ker, square_relIndex_totallyPositiveIntegerUnits,
    IsTotallyReal.nrComplexPlaces_eq_zero, pow_zero, mul_one]

end TauCeti.NumberField
