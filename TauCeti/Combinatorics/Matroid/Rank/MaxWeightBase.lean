/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.MaxWeightBase

/-!
# Ranks of weight thresholds through a base of maximum weight

Let `B` be a base of maximum weight of a matroid `M` of finite rank, for weights `w : α → R` with
values in an ordered cancellative commutative monoid. For every upper set `U` of weights, the
number of elements of `B` with weight in `U` is the rank of the set of elements with weight in
`U`. So the number of elements of `B` of weight `r` is the rank of the elements of weight at least
`r` minus the rank of the elements of weight greater than `r`.

## Main declarations

* `Matroid.IsMaxWeightBase.encard_inter_preimage_eq_eRk`: the number of elements of `B` with
  weight in an upper set `U` is `M.eRk (w ⁻¹' U)`.
* `Matroid.IsMaxWeightBase.encard_inter_preimage_singleton_add_eRk_preimage_Ioi`: the number of
  elements of `B` of weight `r`, plus the rank of the elements of weight greater than `r`, is the
  rank of the elements of weight at least `r`.
-/

public section

open Set

namespace Matroid

variable {α R : Type*} [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]
  {M : Matroid α} [M.RankFinite] {w : α → R} {B : Set α}

/-- In a matroid of finite rank, for a base `B` of maximum weight and an upper set `U` of weights,
the number of elements of `B` with weight in `U` is the rank of the set of elements with weight
in `U`. -/
theorem IsMaxWeightBase.encard_inter_preimage_eq_eRk (hB : M.IsMaxWeightBase w B) {U : Set R}
    (hU : IsUpperSet U) : (B ∩ w ⁻¹' U).encard = M.eRk (w ⁻¹' U) := by
  rw [(hB.isBasis_inter_preimage hU).encard_eq_eRk, eRk_ground_inter]

/-- In a matroid of finite rank, for a base `B` of maximum weight and a weight `r`, the number of
elements of `B` of weight `r`, plus the rank of the elements of weight greater than `r`, is the
rank of the elements of weight at least `r`. -/
theorem IsMaxWeightBase.encard_inter_preimage_singleton_add_eRk_preimage_Ioi
    (hB : M.IsMaxWeightBase w B) (r : R) :
    (B ∩ w ⁻¹' {r}).encard + M.eRk (w ⁻¹' Ioi r) = M.eRk (w ⁻¹' Ici r) := by
  have hdisj : Disjoint (B ∩ w ⁻¹' Ioi r) (B ∩ w ⁻¹' {r}) :=
    disjoint_left.2 fun _ hx hx' ↦ hx.2.ne' hx'.2
  rw [← hB.encard_inter_preimage_eq_eRk (IsUpperSet.Ioi r),
    ← hB.encard_inter_preimage_eq_eRk (IsUpperSet.Ici r), ← Ioi_union_left, preimage_union,
    inter_union_distrib_left, encard_union_eq hdisj, add_comm]

end Matroid
