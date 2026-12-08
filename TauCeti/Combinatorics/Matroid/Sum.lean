/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Sum
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Ranks in sums of matroids

For a family `M : ι → Matroid α` of matroids on one type, Mathlib's `Matroid.sum' M` is the
matroid on `ι × α` in which a set is independent when its fibre over each `i` is independent in
`M i`. When `ι` is finite, the rank of a set in this sum is the sum of the ranks of its fibres.
Matroid union arguments use this to compute ranks in the sum of a family of matroids.

## Main declarations

* `Matroid.eRk_sum'`: the rank function of the sum of finitely many matroids on one type.
* `Matroid.eRank_sum'`: the rank of that sum.
-/

public section

open Set
open scoped Function

namespace Matroid

variable {α ι : Type*}

/-- The rank of a set `X` in the sum of finitely many matroids `M i` on one type is the sum over
`i` of the rank in `M i` of the fibre of `X` over `i`. -/
lemma eRk_sum' [Fintype ι] (M : ι → Matroid α) (X : Set (ι × α)) :
    (Matroid.sum' M).eRk X = ∑ i, (M i).eRk (Prod.mk i ⁻¹' X) := by
  obtain ⟨I, hI⟩ := (Matroid.sum' M).exists_isBasis (X ∩ (Matroid.sum' M).E)
  rw [← eRk_inter_ground, hI.eRk_eq_encard]
  -- a set in `ι × α` is the disjoint union of the copies of its fibres
  have hI_eq : I = ⋃ i, Prod.mk i '' (Prod.mk i ⁻¹' I) := by
    ext ⟨i, x⟩
    simp
  have hdisj : Pairwise (Disjoint on fun i ↦ Prod.mk i '' (Prod.mk i ⁻¹' I)) := by
    refine fun i j hij ↦ disjoint_left.2 ?_
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
    exact hij (Prod.ext_iff.1 h).1.symm
  rw [hI_eq, encard_iUnion_of_finite hdisj, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := sum'_isBasis_iff.1 hI i
  have hfib : Prod.mk i ⁻¹' (X ∩ (Matroid.sum' M).E) = Prod.mk i ⁻¹' X ∩ (M i).E := by
    ext x
    simp
  rw [(Prod.mk_right_injective i).encard_image, ← hi.eRk_eq_encard, hfib, eRk_inter_ground]

/-- The rank of the sum of finitely many matroids `M i` on one type is the sum of their ranks. -/
lemma eRank_sum' [Fintype ι] (M : ι → Matroid α) :
    (Matroid.sum' M).eRank = ∑ i, (M i).eRank := by
  rw [← eRk_ground, eRk_sum']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← eRk_ground]
  congr 1
  ext x
  simp

end Matroid
