/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.GroupTheory.Commensurable
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# The ratio of the indices of two commensurable subgroups

For commensurable subgroups `H` and `K` of a group, the **index ratio** is the positive rational
number `[H : H ∩ K] / [K : H ∩ K]`. It is the index `[H : K]` if `K ≤ H`, and it is multiplicative,
`(H : K) (K : L) = (H : L)`, so that it behaves as a quotient of volumes. For compact open subgroups
of a locally compact group it is the quotient of their Haar measures.

## Main definitions

* `Subgroup.indexRatio`: the ratio `[H : H ∩ K] / [K : H ∩ K]`.

## Main results

* `Subgroup.indexRatio_eq_div_of_le`: the ratio can be computed with any subgroup of finite index in
  both `H` and `K` in place of `H ∩ K`.
* `Subgroup.indexRatio_mul_indexRatio`: the ratio is multiplicative.
* `Subgroup.indexRatio_map_map_of_injective`: the ratio is invariant under injective homomorphisms.

Each declaration has an additive version for `AddSubgroup`.
-/

public section

namespace Subgroup

variable {G G' : Type*} [Group G] [Group G'] {H K L : Subgroup G}

/-- The **index ratio** `[H : H ∩ K] / [K : H ∩ K]` of two subgroups. It is meaningful for
commensurable subgroups; otherwise it is zero. -/
@[to_additive /-- The **index ratio** `[H : H ∩ K] / [K : H ∩ K]` of two additive subgroups. It is
meaningful for commensurable additive subgroups; otherwise it is zero. -/]
noncomputable def indexRatio (H K : Subgroup G) : ℚ≥0 :=
  K.relIndex H / H.relIndex K

@[to_additive]
theorem indexRatio_def (H K : Subgroup G) :
    indexRatio H K = (K.relIndex H : ℚ≥0) / H.relIndex K :=
  (rfl)

/-- The index ratio of commensurable subgroups is positive. -/
@[to_additive /-- The index ratio of commensurable additive subgroups is positive. -/]
theorem Commensurable.indexRatio_pos (h : H.Commensurable K) : 0 < indexRatio H K :=
  div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero h.2.relIndex_ne_zero))
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero h.1.relIndex_ne_zero))

@[to_additive (attr := simp)]
theorem indexRatio_self (H : Subgroup G) : indexRatio H H = 1 := by
  simp [indexRatio]

/-- If `K ≤ H`, the index ratio is the index `[H : K]`. -/
@[to_additive /-- If `K ≤ H`, the index ratio is the index `[H : K]`. -/]
theorem indexRatio_eq_relIndex_of_le (h : K ≤ H) : indexRatio H K = K.relIndex H := by
  rw [indexRatio, relIndex_eq_one.2 h, Nat.cast_one, div_one]

/-- Exchanging the two subgroups inverts the index ratio. -/
@[to_additive (attr := simp) AddSubgroup.inv_indexRatio
/-- Exchanging the two additive subgroups inverts the index ratio. -/]
theorem inv_indexRatio (H K : Subgroup G) : (indexRatio H K)⁻¹ = indexRatio K H :=
  inv_div _ _

/-- The index ratio can be computed with any subgroup `L` of `H ∩ K` of finite index in `H` in place
of `H ∩ K`. -/
@[to_additive AddSubgroup.indexRatio_eq_div_of_le
/-- The index ratio can be computed with any additive subgroup `L` of `H ∩ K` of finite index in `H`
in place of `H ∩ K`. -/]
theorem indexRatio_eq_div_of_le (hH : L ≤ H) (hK : L ≤ K) (h : L.relIndex H ≠ 0) :
    indexRatio H K = (L.relIndex H : ℚ≥0) / L.relIndex K := by
  have eH := relIndex_mul_relIndex L (H ⊓ K) H (le_inf hH hK) inf_le_left
  have eK := relIndex_mul_relIndex L (H ⊓ K) K (le_inf hH hK) inf_le_right
  rw [inf_relIndex_left] at eH
  rw [inf_relIndex_right] at eK
  have h₀ : (L.relIndex (H ⊓ K) : ℚ≥0) ≠ 0 :=
    Nat.cast_ne_zero.2 (left_ne_zero_of_mul (eH.trans_ne h))
  rw [← eH, ← eK, indexRatio, Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ h₀]

/-- **The index ratio is multiplicative** on commensurable subgroups. -/
@[to_additive AddSubgroup.indexRatio_mul_indexRatio
/-- **The index ratio is multiplicative** on commensurable additive subgroups. -/]
theorem indexRatio_mul_indexRatio (hHK : H.Commensurable K) (hKL : K.Commensurable L) :
    indexRatio H K * indexRatio K L = indexRatio H L := by
  let M := H ⊓ K ⊓ L
  have hMH : M ≤ H := inf_le_left.trans inf_le_left
  have hMK : M ≤ K := inf_le_left.trans inf_le_right
  have hML : M ≤ L := inf_le_right
  have hH : M.relIndex H ≠ 0 := relIndex_inf_ne_zero
    (relIndex_inf_ne_zero (by simp) hHK.2.relIndex_ne_zero) (hHK.trans hKL).2.relIndex_ne_zero
  have hK : M.relIndex K ≠ 0 := relIndex_inf_ne_zero
    (relIndex_inf_ne_zero hHK.1.relIndex_ne_zero (by simp)) hKL.2.relIndex_ne_zero
  rw [indexRatio_eq_div_of_le hMH hMK hH, indexRatio_eq_div_of_le hMK hML hK,
    indexRatio_eq_div_of_le hMH hML hH, div_mul_div_cancel₀ (Nat.cast_ne_zero.2 hK)]

/-- The index ratio is invariant under injective homomorphisms. -/
@[to_additive /-- The index ratio is invariant under injective additive homomorphisms. -/]
theorem indexRatio_map_map_of_injective {f : G →* G'} (hf : Function.Injective f)
    (H K : Subgroup G) :
    indexRatio (H.map f) (K.map f) = indexRatio H K := by
  rw [indexRatio, indexRatio, relIndex_map_map_of_injective _ _ hf,
    relIndex_map_map_of_injective _ _ hf]

end Subgroup
