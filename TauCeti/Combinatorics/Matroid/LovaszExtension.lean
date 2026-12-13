/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Matroid.MaxWeightBase
public import TauCeti.Combinatorics.Optimization.LovaszExtension
import TauCeti.Combinatorics.Matroid.Rank.MaxWeightBase

/-!
# The weight of a base of maximum weight as a Lovász extension

For a matroid `M` on a finite type `α` and real weights `w : α → ℝ`, the weight `∑ᶠ e ∈ B, w e`
of a base `B` of maximum weight is the Lovász extension at `w` of the rank function
`S ↦ ((M.eRk S).toNat : ℝ)` of `M`. In the sum that defines the extension, each value `t` of `w`
has as coefficient the rank of `{i | t ≤ w i}` minus the rank of `{i | t < w i}`, and this
difference is the number of elements of `B` of weight `t`.

## Main declarations

* `Matroid.IsMaxWeightBase.finsum_eq_lovaszExtension`: the weight of a base of maximum weight is
  the Lovász extension of the rank function at the weight.
-/

public section

open Finset

namespace Matroid

variable {α : Type*} [Fintype α] {M : Matroid α} {w : α → ℝ} {B : Set α}

/-- For a matroid `M` on a finite type and real weights `w`, the weight `∑ᶠ e ∈ B, w e` of a base
`B` of maximum weight is the Lovász extension at `w` of the rank function of `M`, read as a
real-valued function on finsets. -/
theorem IsMaxWeightBase.finsum_eq_lovaszExtension (hB : M.IsMaxWeightBase w B) :
    ∑ᶠ e ∈ B, w e =
      TauCeti.lovaszExtension (fun S : Finset α ↦ ((M.eRk (S : Set α)).toNat : ℝ)) w := by
  classical
  have hBfin := hB.isBase.finite
  -- the number of elements of `B` of weight `t` is the difference of the ranks at `t`
  have hcount (t : ℝ) : ((hBfin.toFinset.filter fun e ↦ w e = t).card : ℝ) =
      ((M.eRk {i | t ≤ w i}).toNat : ℝ) - ((M.eRk {i | t < w i}).toNat : ℝ) := by
    have hfilter : ((hBfin.toFinset.filter fun e ↦ w e = t : Finset α) : Set α) =
        B ∩ w ⁻¹' {t} := by
      ext
      simp
    have hIci : w ⁻¹' Set.Ici t = {i | t ≤ w i} := by
      ext
      simp
    have hIoi : w ⁻¹' Set.Ioi t = {i | t < w i} := by
      ext
      simp
    have h := congrArg ENat.toNat (hB.encard_inter_preimage_singleton_add_eRk_preimage_Ioi t)
    rw [ENat.toNat_add (hBfin.subset Set.inter_subset_left).encard_lt_top.ne
      (eRk_lt_top_iff.2 (RankFinite.isRkFinite _)).ne, hIci, hIoi] at h
    rw [← Set.ncard_coe_finset, hfilter, Set.ncard_def, ← h, Nat.cast_add, add_sub_cancel_right]
  rw [finsum_mem_eq_finite_toFinset_sum _ hBfin,
    ← sum_fiberwise_of_maps_to (g := w) (t := univ.image w) fun e _ ↦
      mem_image_of_mem w (mem_univ e)]
  simp only [TauCeti.lovaszExtension_def, coe_filter_univ]
  refine sum_congr rfl fun t _ ↦ ?_
  have hconst : ∀ e ∈ hBfin.toFinset.filter fun e ↦ w e = t, w e = t :=
    fun e he ↦ (mem_filter.1 he).2
  rw [sum_eq_card_nsmul hconst, nsmul_eq_mul, mul_comm, hcount]

end Matroid
