/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Index.Ratio
import TauCeti.GroupTheory.Index.Map

/-!
# Indices of subgroups of an extension

Let `i : K → N` be an injective homomorphism of groups with range the kernel of `f : N → Q`. The
index of one subgroup of `N` in another is the product of the index of their images in `Q` and the
index of their preimages in `K`. The same holds for the index ratio of commensurable subgroups.

## Main results

* `Subgroup.relIndex_eq_relIndex_map_mul_relIndex_comap`: the index in an extension.
* `Subgroup.Commensurable.indexRatio_eq_mul`: the index ratio in an extension.

Both have additive versions for `AddSubgroup`.
-/

public section

namespace Subgroup

variable {K N Q : Type*} [Group K] [Group N] [Group Q] {i : K →* N} {f : N →* Q}

/-- **The index in an extension.** Let `i : K → N` be injective with range the kernel of
`f : N → Q`. For subgroups `L ≤ H` of `N`, the index `[H : L]` is the product of the index of the
images in `Q` and the index of the preimages in `K`. Infinite indices have the usual value zero. -/
@[to_additive relIndex_eq_relIndex_map_mul_relIndex_comap
/-- **The index in an extension.** Let `i : K → N` be injective with range the kernel of
`f : N → Q`. For additive subgroups `L ≤ H` of `N`, the index `[H : L]` is the product of the index
of the images in `Q` and the index of the preimages in `K`. Infinite indices have the usual value
zero. -/]
theorem relIndex_eq_relIndex_map_mul_relIndex_comap (hi : Function.Injective i)
    (hif : i.range = f.ker) {L H : Subgroup N} (h : L ≤ H) :
    L.relIndex H = (L.map f).relIndex (H.map f) * (L.comap i).relIndex (H.comap i) := by
  have hker : (L.comap i).relIndex (H.comap i) = L.relIndex (H ⊓ f.ker) := by
    have hL : L ⊓ f.ker = L ⊓ (H ⊓ f.ker) := by rw [← inf_assoc, inf_eq_left.2 h]
    rw [← relIndex_map_map_of_injective _ _ hi, map_comap_eq, map_comap_eq, hif, inf_comm _ L,
      inf_comm _ H, hL, inf_relIndex_right]
  have key := index_map_mul_relIndex_ker (L.subgroupOf H) (f.subgroupMap H)
    (f.subgroupMap_surjective H)
  have hmap : (L.subgroupOf H).map (f.subgroupMap H) = (L.map f).subgroupOf (H.map f) := by
    refine map_injective (H.map f).subtype_injective ?_
    rw [map_map, map_subgroupOf_eq_of_le (map_mono h)]
    exact (map_map _ f H.subtype).symm.trans (congrArg (map f) (map_subgroupOf_eq_of_le h))
  have hker' : (f.subgroupMap H).ker = f.ker.subgroupOf H := by
    ext x
    simp [mem_subgroupOf, MonoidHom.mem_ker, Subtype.ext_iff]
  rw [hker, relIndex, relIndex, ← key, hmap, hker', ← relIndex_map_map_of_injective
    (L.subgroupOf H) _ H.subtype_injective, map_subgroupOf_eq_of_le h, subgroupOf_map_subtype,
    inf_comm]

/-- **The index ratio in an extension.** Let `i : K → N` be injective with range the kernel of
`f : N → Q`. The index ratio of commensurable subgroups of `N` is the product of the index ratio of
the images in `Q` and the index ratio of the preimages in `K`. -/
@[to_additive AddSubgroup.Commensurable.indexRatio_eq_mul
/-- **The index ratio in an extension.** Let `i : K → N` be injective with range the kernel of
`f : N → Q`. The index ratio of commensurable additive subgroups of `N` is the product of the
index ratio of the images in `Q` and the index ratio of the preimages in `K`. -/]
theorem Commensurable.indexRatio_eq_mul (hi : Function.Injective i) (hif : i.range = f.ker)
    {H H' : Subgroup N} (h : H.Commensurable H') :
    H.indexRatio H' = (H.map f).indexRatio (H'.map f) * (H.comap i).indexRatio (H'.comap i) := by
  have hL : (H ⊓ H').relIndex H ≠ 0 := by
    rw [inf_relIndex_left]
    exact h.2.relIndex_ne_zero
  have e := relIndex_eq_relIndex_map_mul_relIndex_comap hi hif (inf_le_left : H ⊓ H' ≤ H)
  have e' := relIndex_eq_relIndex_map_mul_relIndex_comap hi hif (inf_le_right : H ⊓ H' ≤ H')
  rw [indexRatio_eq_div_of_le inf_le_left inf_le_right hL,
    indexRatio_eq_div_of_le (map_mono inf_le_left) (map_mono inf_le_right)
      (left_ne_zero_of_mul (e ▸ hL)),
    indexRatio_eq_div_of_le (comap_mono inf_le_left) (comap_mono inf_le_right)
      (right_ne_zero_of_mul (e ▸ hL)), e, e', Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

end Subgroup
