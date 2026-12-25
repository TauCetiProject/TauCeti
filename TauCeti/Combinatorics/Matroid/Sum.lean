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
# Ranks, closures and flats in sums of matroids

For a family `M : (i : ι) → Matroid (α i)` of matroids, Mathlib's `Matroid.sigma M` is the
matroid on `(i : ι) × α i` in which a set is independent when its fibre over each `i` is
independent in `M i`. When `ι` is finite, the rank of a set in this sum is the sum of the ranks of
its fibres. The same holds for `Matroid.sum' M`, the sum of a family `M : ι → Matroid α` of
matroids on one type, viewed as a matroid on `ι × α`.
The rank in the internal direct sum `Matroid.disjointSigma M` of matroids with disjoint ground sets
is again the sum of the ranks.
Matroid union arguments use this to compute ranks in the sum of a family of matroids.

For a binary sum `M.sum N`, Mathlib's `Matroid.sum_isBasis_iff` describes bases by their
preimages under the two injections. The same description holds for `Matroid.IsBasis'`, which
takes a basis of the intersection with the ground set. Thus ranks add and closures split
even for sets containing elements outside the ground set. A set is a flat exactly when
both preimages are flats. If both ground sets are finite, so is the ground set of the sum.

## Main declarations

* `Matroid.eRk_sigma`: the rank function of the sum of finitely many matroids.
* `Matroid.eRank_sigma`: the rank of that sum.
* `Matroid.eRk_sum'`, `Matroid.eRank_sum'`: the same for the sum of finitely many matroids on one
  type.
* `Matroid.eRk_disjointSigma`, `Matroid.eRank_disjointSigma`: the same for the internal direct sum
  `Matroid.disjointSigma M` of finitely many matroids on one type with disjoint ground sets.
* `Matroid.disjointSigma_finite`: an internal direct sum of finitely many finite matroids is finite.
* `Matroid.sum_finite`: the binary sum of finite matroids is finite.
* `Matroid.sum_isBasis'_iff`: bases split in a binary sum.
* `Matroid.eRk_sum`, `Matroid.eRank_sum`: subset ranks and total ranks add in a binary sum.
* `Matroid.sum_closure_eq`, `Matroid.sum_isFlat_iff`: closure and flatness in a binary sum
  are computed componentwise.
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

/-- The rank of a set `X` in the internal direct sum of finitely many matroids `M i` with disjoint
ground sets is the sum over `i` of the rank of `X` in `M i`. -/
@[simp]
lemma eRk_disjointSigma [Fintype ι] (M : ι → Matroid α)
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)) (X : Set α) :
    (Matroid.disjointSigma M h).eRk X = ∑ i, (M i).eRk X := by
  obtain ⟨I, hI⟩ := (Matroid.disjointSigma M h).exists_isBasis
    (X ∩ (Matroid.disjointSigma M h).E)
  rw [← eRk_inter_ground, hI.eRk_eq_encard]
  obtain ⟨hIi, -, -⟩ := disjointSigma_isBasis_iff.1 hI
  have hIE : I = ⋃ i, I ∩ (M i).E := by
    rw [← inter_iUnion, ← disjointSigma_ground_eq (h := h),
      inter_eq_self_of_subset_left hI.indep.subset_ground]
  rw [hIE, encard_iUnion_of_finite
    fun i j hij ↦ (h hij).mono inter_subset_right inter_subset_right, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hX : X ∩ (Matroid.disjointSigma M h).E ∩ (M i).E = X ∩ (M i).E := by
    rw [inter_assoc, disjointSigma_ground_eq, inter_eq_self_of_subset_right (subset_iUnion _ i)]
  rw [← (hIi i).eRk_eq_encard, hX, eRk_inter_ground]

/-- The rank of the internal direct sum of finitely many matroids with disjoint ground sets is the
sum of their ranks. -/
@[simp]
lemma eRank_disjointSigma [Fintype ι] (M : ι → Matroid α)
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    (Matroid.disjointSigma M h).eRank = ∑ i, (M i).eRank := by
  rw [← eRk_univ_eq, eRk_disjointSigma]
  simp

/-- The internal direct sum of finitely many finite matroids is finite. -/
instance disjointSigma_finite [Finite ι] (M : ι → Matroid α) [∀ i, (M i).Finite]
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)) : (Matroid.disjointSigma M h).Finite where
  ground_finite := by
    rw [disjointSigma_ground_eq]
    exact finite_iUnion fun i ↦ (M i).ground_finite

variable {β : Type*} {M : Matroid α} {N : Matroid β} {I X : Set (α ⊕ β)}

/-- The binary sum of two finite matroids is finite. -/
instance sum_finite [M.Finite] [N.Finite] : (M.sum N).Finite where
  ground_finite := by
    rw [sum_ground]
    exact (M.ground_finite.image _).union (N.ground_finite.image _)

/-- A basis of the part of `X` on the ground of a binary sum is a pair of bases of the
corresponding parts in the summands. -/
@[simp]
lemma sum_isBasis'_iff : (M.sum N).IsBasis' I X ↔
    M.IsBasis' (Sum.inl ⁻¹' I) (Sum.inl ⁻¹' X) ∧ N.IsBasis' (Sum.inr ⁻¹' I) (Sum.inr ⁻¹' X) := by
  simp [isBasis'_iff_isBasis_inter_ground, preimage_image_eq _ Sum.inl_injective,
    preimage_image_eq _ Sum.inr_injective]

section

variable (M N X)

/-- The rank of a set in a binary sum is the sum of the ranks of its two preimages. -/
@[simp]
lemma eRk_sum :
    (M.sum N).eRk X = M.eRk (Sum.inl ⁻¹' X) + N.eRk (Sum.inr ⁻¹' X) := by
  obtain ⟨I, hI⟩ := (M.sum N).exists_isBasis' X
  obtain ⟨hL, hR⟩ := sum_isBasis'_iff.mp hI
  rw [hI.eRk_eq_encard, ← image_preimage_inl_union_image_preimage_inr I,
    encard_union_eq disjoint_image_inl_image_inr]
  simp only [Sum.inl_injective.encard_image, Sum.inr_injective.encard_image,
    hL.eRk_eq_encard, hR.eRk_eq_encard]

/-- The rank of a binary sum is the sum of the ranks of its summands. -/
@[simp]
lemma eRank_sum : (M.sum N).eRank = M.eRank + N.eRank := by
  rw [← eRk_univ_eq, eRk_sum]
  simp

/-- The closure of `X` in a binary sum is the union of the images of the closures of its
two preimages. -/
lemma sum_closure_eq :
    (M.sum N).closure X =
      Sum.inl '' M.closure (Sum.inl ⁻¹' X) ∪ Sum.inr '' N.closure (Sum.inr ⁻¹' X) := by
  obtain ⟨I, hI⟩ := (M.sum N).exists_isBasis' X
  obtain ⟨hL, hR⟩ := sum_isBasis'_iff.mp hI
  rw [← hI.closure_eq_closure, ← hL.closure_eq_closure, ← hR.closure_eq_closure]
  refine eq_of_forall_le_iff fun Y ↦ ?_
  rw [← Set.sumEquiv_symm_apply (s := (_, _)), Set.sumEquiv.le_symm_apply,
    Set.sumEquiv_apply, Prod.mk_le_mk]
  -- The three inclusions say precisely that adjoining the test set preserves each basis.
  simpa only [preimage_union, isBasis_union_iff_indep_closure, hI.indep, hL.indep, hR.indep,
    true_and] using (sum_isBasis_iff (M := M) (N := N) (I := I) (X := I ∪ Y))

end

/-- A set is a flat of a binary sum exactly when both preimages are flats. -/
@[simp]
lemma sum_isFlat_iff : (M.sum N).IsFlat X ↔
    M.IsFlat (Sum.inl ⁻¹' X) ∧ N.IsFlat (Sum.inr ⁻¹' X) := by
  simp only [isFlat_iff_closure_eq, sum_closure_eq]
  rw [← Set.sumEquiv_symm_apply (s := (_, _)), Set.sumEquiv.symm_apply_eq,
    Set.sumEquiv_apply, Prod.mk.injEq]

end Matroid
