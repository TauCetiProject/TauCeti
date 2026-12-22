/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.GroupTheory.Commensurable

/-!
# The index ratio of two subgroups

For subgroups `U` and `V` of a group, `U.indexRatio V` is the nonnegative rational number
`[U : U ∩ V] / [V : U ∩ V]`. It is positive exactly when `U` and `V` are commensurable, and it
compares their sizes: if both have finite index in a third subgroup, it is the inverse ratio of
their indices. Neither subgroup has to contain the other or to be normal.

On a commensurability class the index ratio is a cocycle, `r(U, V) r(V, W) = r(U, W)`, and it is
invariant under injective homomorphisms. Hence the ratio `r(f(U), U)` for an injective
endomorphism `f` depends only on the commensurability class of `U`. For the compact open subgroups
of a locally profinite group, which form one class, this ratio is the factor by which an
automorphism scales a Haar measure.

## Main definitions

* `Subgroup.indexRatio`: the ratio `[U : U ∩ V] / [V : U ∩ V]`.

## Main results

* `Subgroup.indexRatio_pos_iff`: the ratio is positive exactly for commensurable subgroups.
* `Subgroup.indexRatio_eq_relIndex_div_of_le`: the ratio may be computed with any subgroup of
  finite index in the intersection.
* `Subgroup.Commensurable.indexRatio_mul_indexRatio`: the cocycle law.
* `Subgroup.indexRatio_map_map_of_injective`: invariance under injective homomorphisms.
* `Subgroup.Commensurable.indexRatio_map_self_eq`: the ratio `r(f(U), U)` is the same for
  commensurable subgroups.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups*, draft of 1995, §1.5, p. 16.
-/

public section

namespace Subgroup

variable {G G' : Type*} [Group G] [Group G'] {I U V W : Subgroup G}

/-- The index ratio `[U : U ∩ V] / [V : U ∩ V]` of two subgroups, as a nonnegative rational
number. It is zero when `U` and `V` are not commensurable. -/
noncomputable def indexRatio (U V : Subgroup G) : ℚ≥0 :=
  V.relIndex U / U.relIndex V

/-- The index ratio in terms of relative indices: `V.relIndex U` is `[U : U ∩ V]`. -/
theorem indexRatio_eq_div (U V : Subgroup G) :
    U.indexRatio V = (V.relIndex U : ℚ≥0) / U.relIndex V :=
  (rfl)

@[simp]
theorem indexRatio_self (U : Subgroup G) : U.indexRatio U = 1 := by
  simp [indexRatio_eq_div]

/-- Exchanging the two subgroups inverts the index ratio. -/
@[simp]
theorem inv_indexRatio (U V : Subgroup G) : (U.indexRatio V)⁻¹ = V.indexRatio U := by
  simp [indexRatio_eq_div]

/-- The index ratio of two subgroups is positive exactly when they are commensurable. -/
@[simp]
theorem indexRatio_pos_iff : 0 < U.indexRatio V ↔ U.Commensurable V := by
  simp [indexRatio_eq_div, pos_iff_ne_zero, Commensurable, isFiniteRelIndex_iff_relIndex_ne_zero,
    and_comm]

/-- The index ratio of two subgroups is zero exactly when they are not commensurable. -/
theorem indexRatio_eq_zero_iff : U.indexRatio V = 0 ↔ ¬U.Commensurable V := by
  rw [← indexRatio_pos_iff, not_lt, nonpos_iff_eq_zero]

/-- If `V ≤ U`, then the index ratio is the index of `V` in `U`. -/
theorem indexRatio_of_le (h : V ≤ U) : U.indexRatio V = V.relIndex U := by
  simp [indexRatio_eq_div, relIndex_eq_one.2 h]

/-- The index ratio of `U` and `V` is `[U : I] / [V : I]` for every subgroup `I` of finite index
in `U ∩ V`. -/
theorem indexRatio_eq_relIndex_div_of_le (h : I ≤ U ⊓ V) [I.IsFiniteRelIndex (U ⊓ V)] :
    U.indexRatio V = (I.relIndex U : ℚ≥0) / I.relIndex V := by
  rw [← relIndex_mul_relIndex _ _ _ h inf_le_left, ← relIndex_mul_relIndex _ _ _ h inf_le_right,
    inf_relIndex_left, inf_relIndex_right, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.2 relIndex_ne_zero), indexRatio_eq_div]

/-- **The cocycle law.** For commensurable subgroups the index ratios multiply. -/
theorem Commensurable.indexRatio_mul_indexRatio (hUV : U.Commensurable V)
    (hVW : V.Commensurable W) : U.indexRatio V * V.indexRatio W = U.indexRatio W := by
  have hUV' := hUV.1
  have hVU := hUV.2
  have hWV := hVW.2
  -- All three ratios are computed with the common intersection.
  have h₁ : (U ⊓ V ⊓ W).IsFiniteRelIndex (U ⊓ V) :=
    ⟨by
      rw [inf_relIndex_left]
      exact (isFiniteRelIndex_of_le_right W inf_le_right).relIndex_ne_zero⟩
  have h₂ : (U ⊓ V ⊓ W).IsFiniteRelIndex (V ⊓ W) :=
    ⟨by
      rw [inf_assoc, inf_relIndex_right]
      exact (isFiniteRelIndex_of_le_right U inf_le_left).relIndex_ne_zero⟩
  have h₃ : (U ⊓ V ⊓ W).IsFiniteRelIndex (U ⊓ W) :=
    ⟨by
      rw [inf_right_comm, inf_relIndex_left]
      exact (isFiniteRelIndex_of_le_right V inf_le_left).relIndex_ne_zero⟩
  have hV : (U ⊓ V ⊓ W).relIndex V ≠ 0 := by
    rw [← relIndex_mul_relIndex _ _ _ inf_le_left (inf_le_right : U ⊓ V ≤ V), inf_relIndex_right]
    exact mul_ne_zero relIndex_ne_zero relIndex_ne_zero
  rw [indexRatio_eq_relIndex_div_of_le (inf_le_left : U ⊓ V ⊓ W ≤ U ⊓ V),
    indexRatio_eq_relIndex_div_of_le (I := U ⊓ V ⊓ W) (inf_le_inf_right W inf_le_right),
    indexRatio_eq_relIndex_div_of_le (I := U ⊓ V ⊓ W) (inf_le_inf_right W inf_le_left),
    div_mul_div_cancel₀ (Nat.cast_ne_zero.2 hV)]

/-- An injective homomorphism preserves index ratios. -/
theorem indexRatio_map_map_of_injective {f : G →* G'} (U V : Subgroup G)
    (hf : Function.Injective f) : (U.map f).indexRatio (V.map f) = U.indexRatio V := by
  simp [indexRatio_eq_div, relIndex_map_map_of_injective _ _ hf]

/-- For an injective endomorphism `f`, the index ratio of `f(U)` and `U` depends only on the
commensurability class of `U`. -/
theorem Commensurable.indexRatio_map_self_eq (hUV : U.Commensurable V) {f : G →* G}
    (hf : Function.Injective f) : (U.map f).indexRatio U = (V.map f).indexRatio V := by
  by_cases hU : (U.map f).Commensurable U
  · have hV : (V.map f).Commensurable V := ((hUV.map f).symm.trans hU).trans hUV
    have h := (hU.indexRatio_mul_indexRatio hUV).trans
      ((hUV.map f).indexRatio_mul_indexRatio hV).symm
    rw [indexRatio_map_map_of_injective _ _ hf, mul_comm] at h
    exact mul_left_cancel₀ (indexRatio_pos_iff.2 hUV).ne' h
  · have hV : ¬(V.map f).Commensurable V := fun hV ↦
      hU (((hUV.map f).trans hV).trans hUV.symm)
    rw [indexRatio_eq_zero_iff.2 hU, indexRatio_eq_zero_iff.2 hV]

end Subgroup
