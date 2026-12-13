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

For a family `M : (i : ι) → Matroid (α i)` of matroids, Mathlib's `Matroid.sigma M` is the
matroid on `(i : ι) × α i` in which a set is independent when its fibre over each `i` is
independent in `M i`. When `ι` is finite, the rank of a set in this sum is the sum of the ranks of
its fibres. The same holds for `Matroid.sum' M`, the sum of a family `M : ι → Matroid α` of
matroids on one type, viewed as a matroid on `ι × α`.
Matroid union arguments use this to compute ranks in the sum of a family of matroids.

## Main declarations

* `Matroid.eRk_sigma`: the rank function of the sum of finitely many matroids.
* `Matroid.eRank_sigma`: the rank of that sum.
* `Matroid.eRk_sum'`, `Matroid.eRank_sum'`: the same for the sum of finitely many matroids on one
  type.
-/

public section

open Set
open scoped Function

namespace Matroid

variable {ι : Type*}

/-- The rank of a set `X` in the sum of finitely many matroids `M i` is the sum over `i` of the
rank in `M i` of the fibre of `X` over `i`. -/
@[simp]
lemma eRk_sigma [Fintype ι] {α : ι → Type*} (M : (i : ι) → Matroid (α i))
    (X : Set ((i : ι) × α i)) :
    (Matroid.sigma M).eRk X = ∑ i, (M i).eRk (Sigma.mk i ⁻¹' X) := by
  obtain ⟨I, hI⟩ := (Matroid.sigma M).exists_isBasis (X ∩ (Matroid.sigma M).E)
  rw [← eRk_inter_ground, hI.eRk_eq_encard]
  -- a set in `(i : ι) × α i` is the disjoint union of the copies of its fibres
  have hI_eq : I = ⋃ i, Sigma.mk i '' (Sigma.mk i ⁻¹' I) :=
    (iUnion_image_preimage_sigma_mk_eq_self I).symm
  have hdisj : Pairwise (Disjoint on fun i ↦ Sigma.mk i '' (Sigma.mk i ⁻¹' I)) := by
    refine fun i j hij ↦ disjoint_left.2 ?_
    rintro _ ⟨x, -, rfl⟩ ⟨y, -, h⟩
    exact hij (congrArg Sigma.fst h).symm
  rw [hI_eq, encard_iUnion_of_finite hdisj, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := sigma_isBasis_iff.1 hI i
  have hfib : Sigma.mk i ⁻¹' (X ∩ (Matroid.sigma M).E) = Sigma.mk i ⁻¹' X ∩ (M i).E := by
    ext x
    simp
  rw [sigma_mk_injective.encard_image, ← hi.eRk_eq_encard, hfib, eRk_inter_ground]

/-- The rank of the sum of finitely many matroids `M i` is the sum of their ranks. -/
@[simp]
lemma eRank_sigma [Fintype ι] {α : ι → Type*} (M : (i : ι) → Matroid (α i)) :
    (Matroid.sigma M).eRank = ∑ i, (M i).eRank := by
  rw [← eRk_univ_eq, eRk_sigma]
  simp

variable {α : Type*}

/-- The rank of a set `X` in the sum of finitely many matroids `M i` on one type is the sum over
`i` of the rank in `M i` of the fibre of `X` over `i`. -/
@[simp]
lemma eRk_sum' [Fintype ι] (M : ι → Matroid α) (X : Set (ι × α)) :
    (Matroid.sum' M).eRk X = ∑ i, (M i).eRk (Prod.mk i ⁻¹' X) := by
  set e := Equiv.sigmaEquivProd ι α
  -- `Matroid.sum' M` is the image of `Matroid.sigma M` under `e`
  have hX : X ∩ (Matroid.sum' M).E = e '' (e.symm '' X ∩ (Matroid.sigma M).E) := by
    rw [image_inter e.injective, Equiv.image_symm_image, Matroid.sum', mapEquiv_ground_eq]
  rw [← eRk_inter_ground, hX, Matroid.sum', mapEquiv_eq_map, eRk_map _ _ inter_subset_right,
    eRk_inter_ground, eRk_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  ext x
  simp [e]

/-- The rank of the sum of finitely many matroids `M i` on one type is the sum of their ranks. -/
@[simp]
lemma eRank_sum' [Fintype ι] (M : ι → Matroid α) :
    (Matroid.sum' M).eRank = ∑ i, (M i).eRank := by
  rw [Matroid.sum', mapEquiv_eq_map, eRank_map, eRank_sigma]

end Matroid
