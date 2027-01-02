/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Loop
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
Matroid union arguments use this to compute ranks in the sum of a family of matroids.

For a binary sum `M.sum N`, Mathlib's `Matroid.sum_isBasis_iff` describes bases by their
preimages under the two injections. The same description holds for `Matroid.IsBasis'`, which
takes a basis of the intersection with the ground set. Thus ranks add and closures split
even for sets containing elements outside the ground set. A set is a flat exactly when
both preimages are flats. If both ground sets are finite, so is the ground set of the sum.

For a family `M : ι → Matroid α` of matroids on one type with pairwise disjoint ground sets,
Mathlib's `Matroid.disjointSigma M h` is their direct sum on the union of the ground sets. For
finitely many summands, the rank of a set in it is the sum of the ranks of that set in the
summands, and the direct sum of finitely many finite matroids is finite. A direct sum of loopless
matroids is loopless. The direct sum can be computed one summand at a time, and the direct sum
`M.disjointSum N h` of two matroids is a relabelling of the binary sum `M.sum N`.

## Main declarations

* `Matroid.eRk_sigma`: the rank function of the sum of finitely many matroids.
* `Matroid.eRank_sigma`: the rank of that sum.
* `Matroid.eRk_sum'`, `Matroid.eRank_sum'`: the same for the sum of finitely many matroids on one
  type.
* `Matroid.sum_finite`: the binary sum of finite matroids is finite.
* `Matroid.sum_isBasis'_iff`: bases split in a binary sum.
* `Matroid.eRk_sum`, `Matroid.eRank_sum`: subset ranks and total ranks add in a binary sum.
* `Matroid.sum_closure_eq`, `Matroid.sum_isFlat_iff`: closure and flatness in a binary sum
  are computed componentwise.
* `Matroid.loopless_sum_iff`: a binary sum is loopless exactly when both matroids are.
* `Matroid.disjointSum_eq_map_sum`: the direct sum of two matroids on one type with disjoint ground
  sets is the image of their binary sum.
* `Matroid.disjointSigma_comp_equiv`, `Matroid.disjointSigma_option`: reindexing a direct sum, and
  splitting off one summand.
* `Matroid.apply_disjointSigma_eq_prod`: an invariant that is multiplicative over direct sums of two
  matroids is multiplicative over finite direct sums.
* `Matroid.freeOn_union`: the free matroid on a disjoint union is a direct sum of free matroids.
* `Matroid.freeOn_insert`: adding an element to the ground set of a free matroid adds a free summand
  on that element.
* `Matroid.eRk_disjointSigma`, `Matroid.eRank_disjointSigma`: ranks add in the direct sum of
  finitely many matroids with disjoint ground sets.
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

/-- A binary sum of matroids is loopless exactly when both matroids are loopless. -/
@[simp]
lemma loopless_sum_iff {M : Matroid α} {N : Matroid β} :
    (M.sum N).Loopless ↔ M.Loopless ∧ N.Loopless := by
  simp [loopless_iff, loops, sum_closure_eq]

/-- The binary sum of two loopless matroids is loopless. -/
instance sum_loopless [M.Loopless] [N.Loopless] : (M.sum N).Loopless :=
  loopless_sum_iff.2 ⟨‹_›, ‹_›⟩

end

/-- A set is a flat of a binary sum exactly when both preimages are flats. -/
@[simp]
lemma sum_isFlat_iff : (M.sum N).IsFlat X ↔
    M.IsFlat (Sum.inl ⁻¹' X) ∧ N.IsFlat (Sum.inr ⁻¹' X) := by
  simp only [isFlat_iff_closure_eq, sum_closure_eq]
  rw [← Set.sumEquiv_symm_apply (s := (_, _)), Set.sumEquiv.symm_apply_eq,
    Set.sumEquiv_apply, Prod.mk.injEq]

section disjointSum

variable {M N : Matroid α} {h : Disjoint M.E N.E}

/-- The two injections of the summands of `M.sum N` into the common type combine to a map that is
injective on the ground set when the ground sets of `M` and `N` are disjoint. -/
lemma injOn_sumElim_id_id_sum_ground (h : Disjoint M.E N.E) :
    InjOn (Sum.elim id id) (M.sum N).E := by
  rw [sum_ground, ← Set.sumEquiv_symm_apply (s := (M.E, N.E))]
  exact (injOn_id _).sumElim (injOn_id _) fun x hx y hy ↦ h.ne_of_mem hx hy

/-- The direct sum of two matroids on one type with disjoint ground sets is the image of their sum
on the disjoint union of two copies of the type. -/
lemma disjointSum_eq_map_sum (h : Disjoint M.E N.E) :
    M.disjointSum N h = (M.sum N).map (Sum.elim id id) (injOn_sumElim_id_id_sum_ground h) := by
  have hpre (I : Set α) : Sum.elim id id '' (Sum.inl '' (I ∩ M.E) ∪ Sum.inr '' (I ∩ N.E)) =
      I ∩ (M.E ∪ N.E) := by
    simp [image_union, image_image, inter_union_distrib_left]
  refine ext_indep (by simp [image_union, image_image]) fun I hI ↦ ?_
  rw [disjointSum_ground_eq] at hI
  rw [disjointSum_indep_iff, map_indep_iff]
  refine ⟨fun ⟨hM, hN, _⟩ ↦ ⟨Sum.inl '' (I ∩ M.E) ∪ Sum.inr '' (I ∩ N.E), ?_, ?_⟩, ?_⟩
  · simpa [preimage_image_eq _ Sum.inl_injective, preimage_image_eq _ Sum.inr_injective]
      using ⟨hM, hN⟩
  · rw [hpre, inter_eq_left.2 hI]
  · rintro ⟨J, hJ, rfl⟩
    rw [sum_indep_iff] at hJ
    refine ⟨?_, ?_, hI⟩
    · refine hJ.1.subset ?_
      rintro x ⟨⟨y | y, hy, rfl⟩, hx⟩
      · exact hy
      · exact (h.notMem_of_mem_left hx (hJ.2.subset_ground hy)).elim
    · refine hJ.2.subset ?_
      rintro x ⟨⟨y | y, hy, rfl⟩, hx⟩
      · exact (h.notMem_of_mem_left (hJ.1.subset_ground hy) hx).elim
      · exact hy

/-- The direct sum of two finite matroids with disjoint ground sets is finite. -/
instance disjointSum_finite [M.Finite] [N.Finite] : (M.disjointSum N h).Finite where
  ground_finite := by
    rw [disjointSum_ground_eq]
    exact M.ground_finite.union N.ground_finite

/-- The direct sum of two loopless matroids with disjoint ground sets is loopless. -/
instance disjointSum_loopless [M.Loopless] [N.Loopless] : (M.disjointSum N h).Loopless := by
  refine loopless_iff_forall_isNonloop.2 fun e he ↦ ?_
  rw [disjointSum_ground_eq] at he
  rw [← indep_singleton, disjointSum_indep_iff]
  exact ⟨M.subsingleton_indep (subsingleton_singleton.anti inter_subset_left) inter_subset_right,
    N.subsingleton_indep (subsingleton_singleton.anti inter_subset_left) inter_subset_right,
    singleton_subset_iff.2 he⟩

/-- The free matroid on the union of two disjoint sets `A` and `B` is the direct sum of the free
matroids on `A` and on `B`. -/
lemma freeOn_union {A B : Set α} (h : Disjoint A B) :
    freeOn (A ∪ B) = (freeOn A).disjointSum (freeOn B) (by simpa using h) :=
  ext_indep (by simp) fun I _ ↦ by simp

/-- The free matroid on `insert e E`, for `e ∉ E`, is the direct sum of the free matroids on `{e}`
and on `E`. -/
lemma freeOn_insert {e : α} {E : Set α} (he : e ∉ E) :
    freeOn (insert e E) = (freeOn {e}).disjointSum (freeOn E) (by simpa using he) :=
  freeOn_union (disjoint_singleton_left.2 he)

end disjointSum

section disjointSigma

variable {M : ι → Matroid α} {h : Pairwise (Disjoint on fun i ↦ (M i).E)}

/-- The direct sum of finitely many finite matroids with disjoint ground sets is finite. -/
instance disjointSigma_finite [Finite ι] [∀ i, (M i).Finite] :
    (Matroid.disjointSigma M h).Finite where
  ground_finite := by
    rw [disjointSigma_ground_eq]
    exact finite_iUnion fun i ↦ (M i).ground_finite

/-- The direct sum of loopless matroids with disjoint ground sets is loopless. -/
instance disjointSigma_loopless [∀ i, (M i).Loopless] : (Matroid.disjointSigma M h).Loopless := by
  refine loopless_iff_forall_isNonloop.2 fun e he ↦ ?_
  rw [disjointSigma_ground_eq] at he
  rw [← indep_singleton, disjointSigma_indep_iff]
  exact ⟨fun i ↦ (M i).subsingleton_indep (subsingleton_singleton.anti inter_subset_left)
    inter_subset_right, singleton_subset_iff.2 he⟩

/-- Reindexing the summands does not change a direct sum of matroids with disjoint ground sets. -/
lemma disjointSigma_comp_equiv {κ : Type*} (e : κ ≃ ι) :
    Matroid.disjointSigma (M ∘ e) (h.comp_of_injective e.injective) =
      Matroid.disjointSigma M h := by
  refine ext_indep ?_ fun I _ ↦ ?_
  · simpa using e.surjective.iUnion_comp fun i ↦ (M i).E
  · simp only [disjointSigma_indep_iff, Function.comp_apply,
      e.surjective.iUnion_comp fun i ↦ (M i).E, e.surjective.forall]

/-- The direct sum of matroids indexed by `Option ι` is the direct sum of the matroid at `none`
and the direct sum of the others. -/
lemma disjointSigma_option {M : Option ι → Matroid α}
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    Matroid.disjointSigma M h =
      (M none).disjointSum
        (Matroid.disjointSigma (fun i ↦ M (some i))
          (h.comp_of_injective (Option.some_injective ι)))
        (by simpa using fun i ↦ h (Option.some_ne_none i).symm) := by
  have hE : ⋃ i, (M i).E = (M none).E ∪ ⋃ i, (M (some i)).E := iUnion_option _
  refine ext_indep (by simpa using hE) fun I _ ↦ ?_
  have hsub (i : ι) : (M (some i)).E ⊆ ⋃ i, (M (some i)).E :=
    subset_iUnion (fun i ↦ (M (some i)).E) i
  simp only [disjointSum_indep_iff, disjointSigma_indep_iff, disjointSigma_ground_eq, Option.forall,
    inter_assoc, inter_eq_right.2 (hsub _), inter_subset_right, and_true, hE, and_assoc]

/-- Let `p` be a property of matroids that holds for the empty matroid and is inherited by direct
sums of two matroids. If `f` takes the value `1` at the empty matroid and is multiplicative over
direct sums of two matroids satisfying `p`, then it is multiplicative over direct sums of finitely
many matroids satisfying `p`. -/
lemma apply_disjointSigma_eq_prod {R : Type*} [CommMonoid R] [Fintype ι] (p : Matroid α → Prop)
    (f : Matroid α → R) (hp_empty : p (emptyOn α))
    (hp_sum : ∀ (M N : Matroid α) (h : Disjoint M.E N.E), p M → p N → p (M.disjointSum N h))
    (hf_empty : f (emptyOn α) = 1)
    (hf_sum : ∀ (M N : Matroid α) (h : Disjoint M.E N.E), p M → p N →
      f (M.disjointSum N h) = f M * f N)
    {M : ι → Matroid α} (h : Pairwise (Disjoint on fun i ↦ (M i).E)) (hM : ∀ i, p (M i)) :
    f (Matroid.disjointSigma M h) = ∏ i, f (M i) := by
  -- The induction also carries that the direct sum satisfies `p`.
  refine (Fintype.induction_empty_option (P := fun ι _ ↦ ∀ (M : ι → Matroid α)
    (h : Pairwise (Disjoint on fun i ↦ (M i).E)), (∀ i, p (M i)) →
      p (Matroid.disjointSigma M h) ∧ f (Matroid.disjointSigma M h) = ∏ i, f (M i))
    (fun κ ι _ e ih M h hM ↦ ?_) (fun M h _ ↦ ?_) (fun ι _ ih M h hM ↦ ?_) ι M h hM).2
  · let := Fintype.ofEquiv ι e.symm
    rw [← disjointSigma_comp_equiv e, ← e.prod_comp]
    exact ih (M ∘ e) _ fun i ↦ hM (e i)
  · have hE : Matroid.disjointSigma M h = emptyOn α := ground_eq_empty_iff.1 (by simp)
    simpa [hE] using ⟨hp_empty, hf_empty⟩
  · obtain ⟨hp, hf⟩ := ih _ (h.comp_of_injective (Option.some_injective ι)) fun i ↦ hM (some i)
    rw [disjointSigma_option h, hf_sum _ _ _ (hM none) hp, hf, Fintype.prod_option]
    exact ⟨hp_sum _ _ _ (hM none) hp, rfl⟩

/-- The rank of a set `X` in the direct sum of finitely many matroids `M i` with disjoint ground
sets is the sum over `i` of the ranks of `X` in `M i`. -/
@[simp]
lemma eRk_disjointSigma [Fintype ι] (X : Set α) :
    (Matroid.disjointSigma M h).eRk X = ∑ i, (M i).eRk X := by
  obtain ⟨I, hI⟩ := (Matroid.disjointSigma M h).exists_isBasis' X
  obtain ⟨hIi, hIX, hXE⟩ := disjointSigma_isBasis_iff.1 hI.isBasis_inter_ground
  have hIE : I = ⋃ i, I ∩ (M i).E := by
    rw [← inter_iUnion, inter_eq_left.2 (hIX.trans hXE)]
  rw [hI.eRk_eq_encard, hIE, encard_iUnion_of_finite fun i j hij ↦ (h hij).mono inter_subset_right
    inter_subset_right, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← (hIi i).eRk_eq_encard, disjointSigma_ground_eq, inter_assoc,
    inter_eq_right.2 (subset_iUnion (fun j ↦ (M j).E) i), eRk_inter_ground]

/-- The rank of the direct sum of finitely many matroids with disjoint ground sets is the sum of
their ranks. -/
@[simp]
lemma eRank_disjointSigma [Fintype ι] :
    (Matroid.disjointSigma M h).eRank = ∑ i, (M i).eRank := by
  simp [← eRk_univ_eq]

end disjointSigma

end Matroid
