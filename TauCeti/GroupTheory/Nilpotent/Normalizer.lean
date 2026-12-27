/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent

/-!
# Proper subgroups of nilpotent groups lie in proper normal subgroups

A proper subgroup `Q` of a nilpotent group `G` lies in a proper normal subgroup. If `γ_i` is the
lower central series and `i` is maximal with `Q γ_i = G`, then `Q γ_{i+1}` is such a subgroup. No
finiteness is needed, although `Q` need not lie in a maximal subgroup when `G` is infinite.

The version for subgroups `Q < K` of an ambient group states normality in `K` as containment of `K`
in the normalizer. It is the step used to climb from `Q` to `K` by normal subgroups.

## Main results

* `Subgroup.exists_normal_le_ne_top_of_isNilpotent`: a proper subgroup of a nilpotent group lies
  in a proper normal subgroup.
* `Subgroup.exists_le_lt_le_normalizer`: for `Q < K` with `K` nilpotent there is `M` with
  `Q ≤ M < K` that `K` normalizes.
-/

public section

namespace Subgroup

variable {G : Type*} [Group G]

/-- **A proper subgroup of a nilpotent group lies in a proper normal subgroup.** -/
theorem exists_normal_le_ne_top_of_isNilpotent [Group.IsNilpotent G] {Q : Subgroup G}
    (hQ : Q ≠ ⊤) : ∃ M : Subgroup G, M.Normal ∧ Q ≤ M ∧ M ≠ ⊤ := by
  obtain ⟨n, hn⟩ := nilpotent_iff_lowerCentralSeries.1 ‹Group.IsNilpotent G›
  obtain ⟨i, hi, hi'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists
    (p := fun i => Q ⊔ (⊤ : Subgroup G).lowerCentralSeries i ≠ ⊤)
    (by simp [lowerCentralSeries_zero]) ⟨n, by simpa [hn] using hQ⟩
  refine ⟨Q ⊔ (⊤ : Subgroup G).lowerCentralSeries (i + 1), normalizer_eq_top_iff.1
    (top_le_iff.1 ((not_not.1 hi).ge.trans (sup_le (le_sup_left.trans le_normalizer) ?_))),
    le_sup_left, hi'⟩
  -- `γ_i` normalizes `Q γ_{i+1}`, as `[γ_i, G] = γ_{i+1}`.
  refine le_normalizer_iff_commutator_le_right.2 (le_trans ?_ le_sup_right)
  rw [lowerCentralSeries_succ]
  exact commutator_mono_right le_top

/-- For subgroups `Q < K` of `G` with `K` nilpotent there is `M` with `Q ≤ M < K` normalized by
`K`. -/
theorem exists_le_lt_le_normalizer {Q K : Subgroup G} [Group.IsNilpotent K] (h : Q < K) :
    ∃ M : Subgroup G, Q ≤ M ∧ M < K ∧ K ≤ normalizer (M : Set G) := by
  obtain ⟨M, hM, hQM, hMK⟩ := exists_normal_le_ne_top_of_isNilpotent (Q := Q.subgroupOf K)
    fun h' => h.not_ge (subgroupOf_eq_top.1 h')
  have hMM : (M.map K.subtype).subgroupOf K = M :=
    comap_map_eq_self_of_injective K.subtype_injective M
  have hMle : M.map K.subtype ≤ K := map_subtype_le M
  refine ⟨M.map K.subtype, ?_, hMle.lt_of_ne fun h' => hMK ?_,
    (normal_subgroupOf_iff_le_normalizer hMle).1 (hMM.symm ▸ hM)⟩
  · rw [← map_subgroupOf_eq_of_le h.le]
    exact map_mono hQM
  · rw [← hMM, h', subgroupOf_self]

end Subgroup
