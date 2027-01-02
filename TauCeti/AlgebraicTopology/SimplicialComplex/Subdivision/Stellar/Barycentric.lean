/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Equivalence
public import TauCeti.Data.Finset.Sum
import Mathlib.Data.Fintype.Sort
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Fin.Basic

/-!
# Barycentric subdivision as a sequence of stellar moves

For a complex with finitely many faces, this file stars every original face once, in any order
in which strict cofaces occur first.  Original vertices and face codes live in the common type
`ι ⊕ SetLike.Face K`; in particular, even an original singleton is starred at a genuinely fresh
face-code vertex.  The intermediate face description keeps both the old residual and the chain
of already processed face codes, and the final equality with the native barycentric subdivision
is literal on this common vertex type.

The construction is the native fresh-vertex version of Kozlov, *Combinatorial Algebraic
Topology*, Proposition 2.23.  Kozlov leaves a singleton vertex unchanged, whereas the native
stellar subdivision introduces a fresh vertex; the right summand below is the explicit final
relabeling which accounts for that convention difference.
-/

public section

open Finset Set

namespace TauCeti.PreAbstractSimplicialComplex

variable {ι : Type*} (K : PreAbstractSimplicialComplex ι)

abbrev BarycentricVertex := ι ⊕ SetLike.Face K

/-- A listing of every original face, encoded by its position.  Strict cofaces have smaller
positions, so they are processed before their proper subfaces. -/
structure ReverseFaceOrder where
  length : ℕ
  rank : SetLike.Face K ≃ Fin length
  coface_before : ∀ {σ τ : SetLike.Face K}, σ < τ → (rank τ).val < (rank σ).val

namespace ReverseFaceOrder

variable {K}

/-- Faces whose positions lie in the first `k` entries of the listing. -/
def Processed (o : ReverseFaceOrder K) (k : ℕ) (σ : SetLike.Face K) : Prop :=
  (o.rank σ).val < k

theorem processed_mono (o : ReverseFaceOrder K) {k l : ℕ} (hkl : k ≤ l) :
    Processed o k ≤ Processed o l :=
  fun _ h ↦ h.trans_le hkl

/-- Every processed coface-closed prefix is upward closed among original faces. -/
theorem processed_of_le (o : ReverseFaceOrder K) {k : ℕ} {σ τ : SetLike.Face K}
    (hσ : Processed o k σ) (hστ : σ ≤ τ) : Processed o k τ := by
  rcases hστ.eq_or_lt with rfl | hστ
  · exact hσ
  · exact (o.coface_before hστ).trans hσ

/-- The face at position `k` is not yet processed. -/
theorem not_processed_symm (o : ReverseFaceOrder K) {k : ℕ} (hk : k < o.length) :
    ¬ Processed o k (o.rank.symm ⟨k, hk⟩) := by
  simp [Processed]

/-- The next face is maximal among unprocessed faces. -/
theorem eq_of_next_le (o : ReverseFaceOrder K) {k : ℕ} (hk : k < o.length)
    {τ : SetLike.Face K} (hτ : ¬ Processed o k τ)
    (hsub : o.rank.symm ⟨k, hk⟩ ≤ τ) : τ = o.rank.symm ⟨k, hk⟩ := by
  rcases hsub.eq_or_lt with h | h
  · exact h.symm
  · have hkr : k ≤ (o.rank τ).val := Nat.le_of_not_gt (by simpa [Processed] using hτ)
    exact False.elim (not_lt_of_ge hkr (by simpa using o.coface_before h))

@[simp]
theorem processed_next_iff (o : ReverseFaceOrder K) {k : ℕ} (hk : k < o.length) :
    Processed o (k + 1) (o.rank.symm ⟨k, hk⟩) := by
  simp [Processed]

theorem processed_succ_iff_of_ne (o : ReverseFaceOrder K) {k : ℕ} (hk : k < o.length)
    {σ : SetLike.Face K} (hσ : σ ≠ o.rank.symm ⟨k, hk⟩) :
    Processed o (k + 1) σ ↔ Processed o k σ := by
  have hrank : (o.rank σ).val ≠ k := by
    intro h
    apply hσ
    apply o.rank.injective
    apply Fin.ext
    simpa using h
  simp only [Processed]
  omega

/-- Every face has been processed at the end of the listing. -/
theorem processed_length (o : ReverseFaceOrder K) (σ : SetLike.Face K) :
    Processed o o.length σ :=
  (o.rank σ).isLt

end ReverseFaceOrder

/-- A finite face collection admits a reverse-inclusion-compatible listing.  The construction
linearly extends face inclusion, enumerates that finite linear order, and reverses the indices. -/
noncomputable def reverseFaceOrderOfFinite {K : PreAbstractSimplicialComplex ι}
    (hfaces : K.faces.Finite) : ReverseFaceOrder K := by
  classical
  letI : Fintype (SetLike.Face K) := hfaces.fintype
  letI : Fintype (LinearExtension (SetLike.Face K)) :=
    Fintype.ofEquiv (SetLike.Face K) (Equiv.refl _)
  let e : OrderIso (Fin (Fintype.card (LinearExtension (SetLike.Face K))))
      (LinearExtension (SetLike.Face K)) :=
    monoEquivOfFin _ rfl
  let toLinear : SetLike.Face K ≃ LinearExtension (SetLike.Face K) := Equiv.refl _
  let increasing : SetLike.Face K ≃ Fin (Fintype.card (LinearExtension (SetLike.Face K))) :=
    toLinear.trans e.symm.toEquiv
  exact
    { length := Fintype.card (LinearExtension (SetLike.Face K))
      rank := increasing.trans Fin.revPerm
      coface_before := by
        intro σ τ hστ
        have hlinear : (toLinearExtension σ : LinearExtension (SetLike.Face K)) <
            toLinearExtension τ := by
          apply lt_of_le_of_ne (toLinearExtension.monotone hστ.le)
          intro h
          exact hστ.ne h
        have hincreasing : increasing σ < increasing τ := e.symm.strictMono hlinear
        change (Fin.rev (increasing τ)).val < (Fin.rev (increasing σ)).val
        exact Fin.rev_lt_rev.mpr hincreasing }

variable [DecidableEq ι]
variable {K}

/-- The old-vertex copy of an original face in the common vertex type. -/
def oldFace (σ : SetLike.Face K) : Finset (BarycentricVertex K) :=
  σ.val.map ⟨Sum.inl, Sum.inl_injective⟩

omit [DecidableEq ι] in
@[simp]
theorem toLeft_oldFace (σ : SetLike.Face K) : (oldFace σ).toLeft = σ.val := by
  ext x
  simp [oldFace]

omit [DecidableEq ι] in
@[simp]
theorem toRight_oldFace (σ : SetLike.Face K) :
    (oldFace σ).toRight = ∅ := by
  ext x
  simp [oldFace]

omit [DecidableEq ι] in
theorem oldFace_subset_iff {σ : SetLike.Face K} {τ : Finset (BarycentricVertex K)} :
    oldFace σ ⊆ τ ↔ σ.val ⊆ τ.toLeft := by
  rw [← Finset.map_inl_subset_iff_subset_toLeft]
  rfl

omit [DecidableEq ι] in
@[simp]
theorem inr_mem_iff {σ : SetLike.Face K} {τ : Finset (BarycentricVertex K)} :
    Sum.inr σ ∈ τ ↔ σ ∈ τ.toRight :=
  Finset.mem_toRight.symm

@[simp]
theorem toLeft_image_inr (ρ : Finset (SetLike.Face K)) :
    (ρ.image Sum.inr : Finset (BarycentricVertex K)).toLeft = ∅ := by
  ext x
  simp

@[simp]
theorem toRight_image_inr (ρ : Finset (SetLike.Face K)) :
    (ρ.image Sum.inr : Finset (BarycentricVertex K)).toRight = ρ := by
  ext x
  simp

/-- The exact mixed-face description after the first `k` entries have been processed.

A face is either a still-unprocessed pure old face, or consists of a nonempty chain of processed
face codes together with an old residual.  The residual is properly contained in every code and
is either empty or itself an unprocessed original face. -/
def IsMixedFace (o : ReverseFaceOrder K) (k : ℕ)
    (τ : Finset (BarycentricVertex K)) : Prop :=
  τ.Nonempty ∧
    ((τ.toRight = ∅ ∧
        ∃ σ : SetLike.Face K, ¬ o.Processed k σ ∧ τ.toLeft = σ.val) ∨
      (τ.toRight.Nonempty ∧
        (∀ σ ∈ τ.toRight, o.Processed k σ) ∧
        IsChain (· ≤ ·) (↑τ.toRight : Set (SetLike.Face K)) ∧
        (∀ σ ∈ τ.toRight, τ.toLeft ⊂ σ.val) ∧
        (τ.toLeft = ∅ ∨
          ∃ δ : SetLike.Face K, ¬ o.Processed k δ ∧ τ.toLeft = δ.val)))

/-- The initial old-vertex image has exactly the mixed faces for the empty processed prefix. -/
theorem mem_map_inl_iff_isMixedFace_zero (o : ReverseFaceOrder K)
    (τ : Finset (BarycentricVertex K)) :
    τ ∈ K.map Sum.inl ↔ IsMixedFace o 0 τ := by
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have hσne := K.isRelLowerSet_faces.prop_of_mem hσ
    refine ⟨hσne.image _, Or.inl ⟨?_, ?_⟩⟩
    · ext x
      simp
    · refine ⟨⟨σ, hσ⟩, by simp [ReverseFaceOrder.Processed], ?_⟩
      ext x
      simp
  · rintro ⟨-, h | h⟩
    · obtain ⟨hr, σ, -, hl⟩ := h
      refine _root_.PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨σ.val, σ.property, ?_⟩
      rw [← Finset.toLeft_disjSum_toRight (u := τ), hr, hl]
      ext x
      simp
    · obtain ⟨hr, hproc, -⟩ := h
      obtain ⟨σ, hσ⟩ := hr
      exact False.elim (by simpa [ReverseFaceOrder.Processed] using hproc σ hσ)

/-- Apply one native fresh stellar move at an original face. -/
@[expose] def stellarStep (L : PreAbstractSimplicialComplex (BarycentricVertex K))
    (σ : SetLike.Face K) : PreAbstractSimplicialComplex (BarycentricVertex K) :=
  L.stellarSubdivision (oldFace σ) (Sum.inr σ)

omit [DecidableEq ι] in
/-- The next original face remains present before it is starred. -/
theorem oldFace_mem_of_mixed (o : ReverseFaceOrder K) {k : ℕ} (hk : k < o.length)
    {L : PreAbstractSimplicialComplex (BarycentricVertex K)}
    (hL : ∀ τ, τ ∈ L ↔ IsMixedFace o k τ) :
    oldFace (o.rank.symm ⟨k, hk⟩) ∈ L := by
  classical
  rw [hL, IsMixedFace]
  refine ⟨(K.isRelLowerSet_faces.prop_of_mem (o.rank.symm ⟨k, hk⟩).property).map,
    Or.inl ⟨by simp, ?_⟩⟩
  exact ⟨o.rank.symm ⟨k, hk⟩, o.not_processed_symm hk, by simp⟩

omit [DecidableEq ι] in
/-- The face code at the next position is genuinely fresh. -/
theorem singleton_inr_notMem_of_mixed (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k < o.length) {L : PreAbstractSimplicialComplex (BarycentricVertex K)}
    (hL : ∀ τ, τ ∈ L ↔ IsMixedFace o k τ) :
    ({Sum.inr (o.rank.symm ⟨k, hk⟩)} : Finset (BarycentricVertex K)) ∉ L := by
  classical
  intro h
  rw [hL, IsMixedFace] at h
  rcases h.2 with h | h
  · have hmem : o.rank.symm ⟨k, hk⟩ ∈
        ({Sum.inr (o.rank.symm ⟨k, hk⟩)} : Finset (BarycentricVertex K)).toRight := by
      simp
    rw [h.1] at hmem
    simp at hmem
  · exact o.not_processed_symm hk (h.2.1 _ (by simp))

/-- Under the mixed invariant, the next native operation is an actual stellar move. -/
theorem isStellarMove_stellarStep_of_mixed (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k < o.length) {L : PreAbstractSimplicialComplex (BarycentricVertex K)}
    (hL : ∀ τ, τ ∈ L ↔ IsMixedFace o k τ) :
    L.IsStellarMove (stellarStep L (o.rank.symm ⟨k, hk⟩)) :=
  _root_.PreAbstractSimplicialComplex.isStellarMove_stellarSubdivision
    (oldFace_mem_of_mixed o hk hL) (singleton_inr_notMem_of_mixed o hk hL)

omit [DecidableEq ι] in
/-- A mixed face that avoids containing the next old face remains a mixed face after advancing
the processed prefix. -/
theorem isMixedFace_succ_of_not_oldFace_subset (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k < o.length) {τ : Finset (BarycentricVertex K)}
    (hτ : IsMixedFace o k τ)
    (hsub : ¬ oldFace (o.rank.symm ⟨k, hk⟩) ⊆ τ) :
    IsMixedFace o (k + 1) τ := by
  rcases hτ with ⟨hne, hpure | hmixed⟩
  · obtain ⟨hright, δ, hδ, hleft⟩ := hpure
    have hδne : δ ≠ o.rank.symm ⟨k, hk⟩ := by
      rintro rfl
      apply hsub
      exact oldFace_subset_iff.mpr (by simp [hleft])
    refine ⟨hne, Or.inl ⟨hright, δ, ?_, hleft⟩⟩
    exact fun hprocessed ↦ hδ ((o.processed_succ_iff_of_ne hk hδne).mp hprocessed)
  · obtain ⟨hright, hprocessed, hchain, hstrict, hresidual⟩ := hmixed
    refine ⟨hne, Or.inr ⟨hright, ?_, hchain, hstrict, ?_⟩⟩
    · exact fun σ hσ ↦ Nat.lt_succ_of_lt (hprocessed σ hσ)
    · rcases hresidual with hempty | ⟨δ, hδ, hleft⟩
      · exact Or.inl hempty
      · have hδne : δ ≠ o.rank.symm ⟨k, hk⟩ := by
          rintro rfl
          apply hsub
          exact oldFace_subset_iff.mpr (by simp [hleft])
        exact Or.inr ⟨δ,
          fun hprocessed ↦ hδ ((o.processed_succ_iff_of_ne hk hδne).mp hprocessed), hleft⟩

omit [DecidableEq ι] in
private theorem mixedResidual_of_lt_next (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k < o.length) {ρ : Finset (BarycentricVertex K)}
    (hleft : ρ.toLeft ⊂ (o.rank.symm ⟨k, hk⟩).val) :
    ρ.toLeft = ∅ ∨ ∃ δ : SetLike.Face K,
      ¬ o.Processed (k + 1) δ ∧ ρ.toLeft = δ.val := by
  classical
  let σ := o.rank.symm ⟨k, hk⟩
  change ρ.toLeft ⊂ σ.val at hleft
  by_cases hempty : ρ.toLeft = ∅
  · exact Or.inl hempty
  · have hne : ρ.toLeft.Nonempty := Finset.ne_empty_iff_nonempty.mp hempty
    let δ : SetLike.Face K :=
      ⟨ρ.toLeft, (K.isRelLowerSet_faces σ.property).2 hleft.1 hne⟩
    refine Or.inr ⟨δ, ?_, rfl⟩
    have hrank := o.coface_before (show δ < σ from hleft)
    intro hprocessed
    exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt (by simpa [σ] using hrank))) hprocessed

private theorem isMixedFace_succ_insert_next_of_pure (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k < o.length) {ρ : Finset (BarycentricVertex K)}
    (hnotSubset : ¬ oldFace (o.rank.symm ⟨k, hk⟩) ⊆ ρ)
    (hpure : (ρ ∪ oldFace (o.rank.symm ⟨k, hk⟩)).toRight = ∅ ∧
      ∃ δ : SetLike.Face K, ¬ o.Processed k δ ∧
        (ρ ∪ oldFace (o.rank.symm ⟨k, hk⟩)).toLeft = δ.val) :
    IsMixedFace o (k + 1) (insert (Sum.inr (o.rank.symm ⟨k, hk⟩)) ρ) := by
  classical
  let σ := o.rank.symm ⟨k, hk⟩
  change ¬ oldFace σ ⊆ ρ at hnotSubset
  change IsMixedFace o (k + 1) (insert (Sum.inr σ) ρ)
  simp only [IsMixedFace, Finset.toLeft_insert_inr, Finset.toRight_insert_inr]
  obtain ⟨hright, δ, hδ, hleft⟩ := hpure
  have hunionLeft : (ρ ∪ oldFace σ).toLeft = ρ.toLeft ∪ σ.val := by
    rw [Finset.toLeft_union, toLeft_oldFace]
  have hunionRight : (ρ ∪ oldFace σ).toRight = ρ.toRight := by
    rw [Finset.toRight_union, toRight_oldFace, Finset.union_empty]
  have hσδ : σ ≤ δ := by
    change σ.val ⊆ δ.val
    rw [← hleft, hunionLeft]
    exact Finset.subset_union_right
  have hδeq : δ = σ := o.eq_of_next_le hk hδ hσδ
  subst δ
  have hunion : ρ.toLeft ∪ σ.val = σ.val := hunionLeft.symm.trans hleft
  have hleftSub : ρ.toLeft ⊂ σ.val := by
    refine ⟨Finset.union_eq_right.mp hunion, fun hreverse ↦ hnotSubset ?_⟩
    exact oldFace_subset_iff.mpr hreverse
  have hρright : ρ.toRight = ∅ := hunionRight.symm.trans hright
  refine ⟨Finset.insert_nonempty _ _, Or.inr
    ⟨Finset.insert_nonempty _ _, ?_, ?_, ?_, mixedResidual_of_lt_next o hk hleftSub⟩⟩
  · intro δ hδmem
    rw [hρright] at hδmem
    rcases Finset.mem_insert.mp hδmem with rfl | hδmem
    · exact o.processed_next_iff hk
    · simp at hδmem
  · simp [hρright]
  · intro δ hδmem
    rw [hρright] at hδmem
    rcases Finset.mem_insert.mp hδmem with rfl | hδmem
    · exact hleftSub
    · simp at hδmem

private theorem isMixedFace_succ_insert_next_of_mixed (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k < o.length) {ρ : Finset (BarycentricVertex K)}
    (hnotSubset : ¬ oldFace (o.rank.symm ⟨k, hk⟩) ⊆ ρ)
    (hmixed : (ρ ∪ oldFace (o.rank.symm ⟨k, hk⟩)).toRight.Nonempty ∧
      (∀ δ ∈ (ρ ∪ oldFace (o.rank.symm ⟨k, hk⟩)).toRight, o.Processed k δ) ∧
      IsChain (· ≤ ·)
        (↑((ρ ∪ oldFace (o.rank.symm ⟨k, hk⟩)).toRight) : Set (SetLike.Face K)) ∧
      (∀ δ ∈ (ρ ∪ oldFace (o.rank.symm ⟨k, hk⟩)).toRight,
        (ρ ∪ oldFace (o.rank.symm ⟨k, hk⟩)).toLeft ⊂ δ.val) ∧
      ((ρ ∪ oldFace (o.rank.symm ⟨k, hk⟩)).toLeft = ∅ ∨
        ∃ δ : SetLike.Face K, ¬ o.Processed k δ ∧
          (ρ ∪ oldFace (o.rank.symm ⟨k, hk⟩)).toLeft = δ.val)) :
    IsMixedFace o (k + 1) (insert (Sum.inr (o.rank.symm ⟨k, hk⟩)) ρ) := by
  classical
  let σ := o.rank.symm ⟨k, hk⟩
  change ¬ oldFace σ ⊆ ρ at hnotSubset
  change IsMixedFace o (k + 1) (insert (Sum.inr σ) ρ)
  simp only [IsMixedFace, Finset.toLeft_insert_inr, Finset.toRight_insert_inr]
  obtain ⟨_hright, hprocessed, hchain, hstrict, hresidual⟩ := hmixed
  have hunionLeft : (ρ ∪ oldFace σ).toLeft = ρ.toLeft ∪ σ.val := by
    rw [Finset.toLeft_union, toLeft_oldFace]
  have hunionRight : (ρ ∪ oldFace σ).toRight = ρ.toRight := by
    rw [Finset.toRight_union, toRight_oldFace, Finset.union_empty]
  have hσne : σ.val.Nonempty := K.isRelLowerSet_faces.prop_of_mem σ.property
  have hleftNonempty : (ρ ∪ oldFace σ).toLeft.Nonempty := by
    rw [hunionLeft]
    exact hσne.mono Finset.subset_union_right
  obtain ⟨δ, hδ, hleft⟩ := hresidual.resolve_left hleftNonempty.ne_empty
  have hσδ : σ ≤ δ := by
    change σ.val ⊆ δ.val
    rw [← hleft, hunionLeft]
    exact Finset.subset_union_right
  have hδeq : δ = σ := o.eq_of_next_le hk hδ hσδ
  subst δ
  have hunion : ρ.toLeft ∪ σ.val = σ.val := hunionLeft.symm.trans hleft
  have hleftSub : ρ.toLeft ⊂ σ.val := by
    refine ⟨Finset.union_eq_right.mp hunion, fun hreverse ↦ hnotSubset ?_⟩
    exact oldFace_subset_iff.mpr hreverse
  have hσlt : ∀ δ ∈ ρ.toRight, σ < δ := by
    intro δ hδmem
    change σ.val ⊂ δ.val
    rw [← hleft]
    exact hstrict δ (hunionRight.symm ▸ hδmem)
  refine ⟨Finset.insert_nonempty _ _, Or.inr
    ⟨Finset.insert_nonempty _ _, ?_, ?_, ?_, mixedResidual_of_lt_next o hk hleftSub⟩⟩
  · intro δ hδmem
    rcases Finset.mem_insert.mp hδmem with rfl | hδmem
    · exact o.processed_next_iff hk
    · exact Nat.lt_succ_of_lt (hprocessed δ (hunionRight.symm ▸ hδmem))
  · rw [Finset.coe_insert]
    exact (hunionRight ▸ hchain).insert fun δ hδmem _hne ↦ Or.inl (hσlt δ hδmem).le
  · intro δ hδmem
    rcases Finset.mem_insert.mp hδmem with rfl | hδmem
    · exact hleftSub
    · exact hleftSub.trans (hσlt δ hδmem)

/-- The new cone faces produced by the next starring satisfy the advanced mixed invariant. -/
theorem isMixedFace_succ_insert_next (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k < o.length) {ρ : Finset (BarycentricVertex K)}
    (hnotSubset : ¬ oldFace (o.rank.symm ⟨k, hk⟩) ⊆ ρ)
    (hρ : IsMixedFace o k (ρ ∪ oldFace (o.rank.symm ⟨k, hk⟩))) :
    IsMixedFace o (k + 1) (insert (Sum.inr (o.rank.symm ⟨k, hk⟩)) ρ) := by
  rcases hρ.2 with hpure | hmixed
  · exact isMixedFace_succ_insert_next_of_pure o hk hnotSubset hpure
  · exact isMixedFace_succ_insert_next_of_mixed o hk hnotSubset hmixed

omit [DecidableEq ι] in
/-- An advanced mixed face avoiding the new code was already mixed, and it does not contain the
old face that is about to be removed. -/
theorem isMixedFace_of_succ_of_next_notMem (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k < o.length) {τ : Finset (BarycentricVertex K)}
    (hτ : IsMixedFace o (k + 1) τ)
    (hnext : Sum.inr (o.rank.symm ⟨k, hk⟩) ∉ τ) :
    IsMixedFace o k τ ∧ ¬ oldFace (o.rank.symm ⟨k, hk⟩) ⊆ τ := by
  classical
  let σ := o.rank.symm ⟨k, hk⟩
  change IsMixedFace o (k + 1) τ at hτ
  change Sum.inr σ ∉ τ at hnext
  change IsMixedFace o k τ ∧ ¬ oldFace σ ⊆ τ
  have hσprocessed : o.Processed (k + 1) σ := o.processed_next_iff hk
  have hσright : σ ∉ τ.toRight := by
    simpa only [inr_mem_iff] using hnext
  rcases hτ with ⟨hne, hpure | hmixed⟩
  · obtain ⟨hright, δ, hδ, hleft⟩ := hpure
    have hδold : ¬ o.Processed k δ := fun h ↦ hδ (Nat.lt_succ_of_lt h)
    refine ⟨⟨hne, Or.inl ⟨hright, δ, hδold, hleft⟩⟩, ?_⟩
    intro hsubset
    have hσδ : σ ≤ δ := by
      change σ.val ⊆ δ.val
      rw [← hleft]
      exact oldFace_subset_iff.mp hsubset
    have hδeq : δ = σ := o.eq_of_next_le hk hδold hσδ
    subst δ
    exact hδ hσprocessed
  · obtain ⟨hright, hprocessed, hchain, hstrict, hresidual⟩ := hmixed
    have hprocessedOld : ∀ δ ∈ τ.toRight, o.Processed k δ := by
      intro δ hδmem
      have hδne : δ ≠ σ := fun h ↦ hσright (h ▸ hδmem)
      exact (o.processed_succ_iff_of_ne hk hδne).mp (hprocessed δ hδmem)
    have hresidualOld : τ.toLeft = ∅ ∨
        ∃ δ : SetLike.Face K, ¬ o.Processed k δ ∧ τ.toLeft = δ.val := by
      rcases hresidual with hempty | ⟨δ, hδ, hleft⟩
      · exact Or.inl hempty
      · exact Or.inr ⟨δ, fun h ↦ hδ (Nat.lt_succ_of_lt h), hleft⟩
    refine ⟨⟨hne, Or.inr ⟨hright, hprocessedOld, hchain, hstrict, hresidualOld⟩⟩, ?_⟩
    intro hsubset
    have hleftNonempty : τ.toLeft.Nonempty :=
      (K.isRelLowerSet_faces σ.property).1.mono (oldFace_subset_iff.mp hsubset)
    obtain ⟨δ, hδ, hleft⟩ := hresidual.resolve_left hleftNonempty.ne_empty
    have hδold : ¬ o.Processed k δ := fun h ↦ hδ (Nat.lt_succ_of_lt h)
    have hσδ : σ ≤ δ := by
      change σ.val ⊆ δ.val
      rw [← hleft]
      exact oldFace_subset_iff.mp hsubset
    have hδeq : δ = σ := o.eq_of_next_le hk hδold hσδ
    subst δ
    exact hδ hσprocessed

private theorem next_lt_erased_codes (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k < o.length) {τ : Finset (BarycentricVertex K)}
    (hprocessed : ∀ δ ∈ τ.toRight, o.Processed (k + 1) δ)
    (hchain : IsChain (· ≤ ·) (↑τ.toRight : Set (SetLike.Face K)))
    (hnext : o.rank.symm ⟨k, hk⟩ ∈ τ.toRight) :
    ∀ δ ∈ τ.toRight.erase (o.rank.symm ⟨k, hk⟩), o.rank.symm ⟨k, hk⟩ < δ := by
  classical
  let σ := o.rank.symm ⟨k, hk⟩
  intro δ hδmem
  have hδmemRight : δ ∈ τ.toRight := Finset.mem_of_mem_erase hδmem
  have hδne : σ ≠ δ := Ne.symm (Finset.ne_of_mem_erase hδmem)
  have hδold : o.Processed k δ :=
    (o.processed_succ_iff_of_ne hk (Ne.symm hδne)).mp (hprocessed δ hδmemRight)
  rcases hchain hnext hδmemRight hδne with hσδ | hδσ
  · exact lt_of_le_of_ne hσδ hδne
  · have hrank := o.coface_before (lt_of_le_of_ne hδσ (Ne.symm hδne))
    exact False.elim (Nat.not_lt_of_ge (Nat.le_of_lt hδold) (by simpa [σ] using hrank))

/-- An advanced mixed face containing the new code comes from the cone half of the native
stellar-subdivision formula. -/
theorem isMixedFace_union_oldFace_of_succ_of_next_mem (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k < o.length) {τ : Finset (BarycentricVertex K)}
    (hτ : IsMixedFace o (k + 1) τ)
    (hnext : Sum.inr (o.rank.symm ⟨k, hk⟩) ∈ τ) :
    ¬ oldFace (o.rank.symm ⟨k, hk⟩) ⊆
        τ.erase (Sum.inr (o.rank.symm ⟨k, hk⟩)) ∧
      IsMixedFace o k
        (τ.erase (Sum.inr (o.rank.symm ⟨k, hk⟩)) ∪
          oldFace (o.rank.symm ⟨k, hk⟩)) := by
  classical
  let σ := o.rank.symm ⟨k, hk⟩
  change IsMixedFace o (k + 1) τ at hτ
  change Sum.inr σ ∈ τ at hnext
  change ¬ oldFace σ ⊆ τ.erase (Sum.inr σ) ∧
    IsMixedFace o k (τ.erase (Sum.inr σ) ∪ oldFace σ)
  have hσnot : ¬ o.Processed k σ := o.not_processed_symm hk
  have hσright : σ ∈ τ.toRight := inr_mem_iff.mp hnext
  rcases hτ with ⟨_hne, hpure | hmixed⟩
  · simp [hpure.1] at hσright
  · obtain ⟨_hright, hprocessed, hchain, hstrict, _hresidual⟩ := hmixed
    have hleftSub : τ.toLeft ⊂ σ.val := hstrict σ hσright
    have heraseLeft : (τ.erase (Sum.inr σ)).toLeft = τ.toLeft :=
      Finset.toLeft_erase_inr τ σ
    have heraseRight : (τ.erase (Sum.inr σ)).toRight = τ.toRight.erase σ :=
      Finset.toRight_erase_inr τ σ
    have hunionLeft : (τ.erase (Sum.inr σ) ∪ oldFace σ).toLeft = σ.val := by
      rw [Finset.toLeft_union, heraseLeft, toLeft_oldFace,
        Finset.union_eq_right.mpr hleftSub.1]
    have hunionRight : (τ.erase (Sum.inr σ) ∪ oldFace σ).toRight =
        τ.toRight.erase σ := by
      rw [Finset.toRight_union, heraseRight, toRight_oldFace, Finset.union_empty]
    have hσlt : ∀ δ ∈ τ.toRight.erase σ, σ < δ :=
      next_lt_erased_codes o hk hprocessed hchain hσright
    have hunionNonempty :
        (τ.erase (Sum.inr σ) ∪ oldFace σ).Nonempty := by
      exact (K.isRelLowerSet_faces.prop_of_mem σ.property).map.mono
        Finset.subset_union_right
    refine ⟨?_, ⟨hunionNonempty, ?_⟩⟩
    · intro hsubset
      exact hleftSub.2 (heraseLeft ▸ oldFace_subset_iff.mp hsubset)
    · by_cases hempty : τ.toRight.erase σ = ∅
      · exact Or.inl ⟨hunionRight.trans hempty, σ, hσnot, hunionLeft⟩
      · have hrightNonempty : (τ.toRight.erase σ).Nonempty :=
          Finset.ne_empty_iff_nonempty.mp hempty
        refine Or.inr ⟨hunionRight ▸ hrightNonempty, ?_, ?_, ?_, Or.inr
          ⟨σ, hσnot, hunionLeft⟩⟩
        · intro δ hδmem
          rw [hunionRight] at hδmem
          have hδright := Finset.mem_of_mem_erase hδmem
          have hδne : δ ≠ σ := Finset.ne_of_mem_erase hδmem
          exact (o.processed_succ_iff_of_ne hk hδne).mp (hprocessed δ hδright)
        · rw [hunionRight]
          exact hchain.mono (by intro δ hδmem; exact Finset.mem_of_mem_erase hδmem)
        · intro δ hδmem
          rw [hunionRight] at hδmem
          rw [hunionLeft]
          exact hσlt δ hδmem

/-- One native stellar move advances the exact mixed-face invariant by one position. -/
theorem mem_stellarStep_iff_isMixedFace_succ (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k < o.length) {L : PreAbstractSimplicialComplex (BarycentricVertex K)}
    (hL : ∀ τ, τ ∈ L ↔ IsMixedFace o k τ)
    (τ : Finset (BarycentricVertex K)) :
    τ ∈ stellarStep L (o.rank.symm ⟨k, hk⟩) ↔ IsMixedFace o (k + 1) τ := by
  classical
  rw [stellarStep, _root_.PreAbstractSimplicialComplex.mem_stellarSubdivision_iff]
  constructor
  · rintro (⟨_hnext, hτ, hsubset⟩ | ⟨hnext, hsubset, hτ⟩)
    · exact isMixedFace_succ_of_not_oldFace_subset o hk ((hL τ).mp hτ) hsubset
    · have hmixed := isMixedFace_succ_insert_next o hk hsubset ((hL _).mp hτ)
      rwa [Finset.insert_erase hnext] at hmixed
  · intro hmixed
    by_cases hnext : Sum.inr (o.rank.symm ⟨k, hk⟩) ∈ τ
    · obtain ⟨hsubset, hold⟩ :=
        isMixedFace_union_oldFace_of_succ_of_next_mem o hk hmixed hnext
      exact Or.inr ⟨hnext, hsubset, (hL _).mpr hold⟩
    · obtain ⟨hold, hsubset⟩ :=
        isMixedFace_of_succ_of_next_notMem o hk hmixed hnext
      exact Or.inl ⟨hnext, (hL τ).mpr hold, hsubset⟩

/-- The recursively defined complex after `k` entries of a reverse face order. -/
@[expose] noncomputable def stellarStage (o : ReverseFaceOrder K) :
    (k : ℕ) → k ≤ o.length → PreAbstractSimplicialComplex (BarycentricVertex K)
  | 0, _ => K.map Sum.inl
  | k + 1, hk => stellarStep (stellarStage o k (Nat.le_trans (Nat.le_succ k) hk))
      (o.rank.symm ⟨k, Nat.lt_of_succ_le hk⟩)

@[simp]
theorem stellarStage_zero (o : ReverseFaceOrder K) :
    stellarStage o 0 (Nat.zero_le _) = K.map Sum.inl :=
  rfl

theorem stellarStage_succ (o : ReverseFaceOrder K) {k : ℕ} (hk : k + 1 ≤ o.length) :
    stellarStage o (k + 1) hk =
      stellarStep (stellarStage o k (Nat.le_trans (Nat.le_succ k) hk))
        (o.rank.symm ⟨k, Nat.lt_of_succ_le hk⟩) :=
  rfl

/-- Every recursive stage has exactly the mixed faces for its processed prefix. -/
theorem mem_stellarStage_iff_isMixedFace (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k ≤ o.length) (τ : Finset (BarycentricVertex K)) :
    τ ∈ stellarStage o k hk ↔ IsMixedFace o k τ := by
  induction k generalizing τ with
  | zero => exact mem_map_inl_iff_isMixedFace_zero o τ
  | succ k ih =>
      exact mem_stellarStep_iff_isMixedFace_succ o (Nat.lt_of_succ_le hk)
        (fun ρ ↦ ih (Nat.le_trans (Nat.le_succ k) hk) ρ) τ

/-- Each successor stage is related to its predecessor by one actual stellar move. -/
theorem isStellarMove_stellarStage_succ (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k + 1 ≤ o.length) :
    (stellarStage o k (Nat.le_trans (Nat.le_succ k) hk)).IsStellarMove
      (stellarStage o (k + 1) hk) := by
  rw [stellarStage_succ]
  exact isStellarMove_stellarStep_of_mixed o (Nat.lt_of_succ_le hk)
    (fun τ ↦ mem_stellarStage_iff_isMixedFace o
      (Nat.le_trans (Nat.le_succ k) hk) τ)

/-- The initial old-vertex copy is stellar equivalent to every intermediate stage. -/
theorem stellarEquivalent_stellarStage (o : ReverseFaceOrder K) {k : ℕ}
    (hk : k ≤ o.length) :
    _root_.PreAbstractSimplicialComplex.StellarEquivalent
      (K.map Sum.inl) (stellarStage o k hk) := by
  induction k with
  | zero => rw [stellarStage_zero]
  | succ k ih =>
      exact (ih (Nat.le_trans (Nat.le_succ k) hk)).trans
        (isStellarMove_stellarStage_succ o hk).stellarEquivalent

/-- After every original face has been processed, the resulting complex is literally the native
barycentric subdivision on the face-code summand. -/
theorem stellarStage_length_eq_barycentricSubdivision_map_inr (o : ReverseFaceOrder K) :
    stellarStage o o.length (le_refl _) =
      (barycentricSubdivision K).toPreAbstractSimplicialComplex.map Sum.inr := by
  classical
  apply SetLike.ext
  intro τ
  rw [mem_stellarStage_iff_isMixedFace o (le_refl _)]
  constructor
  · rintro ⟨_hne, hpure | hmixed⟩
    · obtain ⟨_, δ, hδ, _⟩ := hpure
      exact False.elim (hδ (o.processed_length δ))
    · obtain ⟨hright, _hprocessed, hchain, _hstrict, hresidual⟩ := hmixed
      have hleft : τ.toLeft = ∅ := by
        rcases hresidual with hempty | ⟨δ, hδ, _⟩
        · exact hempty
        · exact False.elim (hδ (o.processed_length δ))
      refine _root_.PreAbstractSimplicialComplex.mem_map_iff.mpr
        ⟨τ.toRight, mem_barycentricSubdivision_iff.mpr ⟨hright, hchain⟩, ?_⟩
      have hdecomp : τ = τ.toRight.image Sum.inr := by
        calc
          τ = τ.toLeft.disjSum τ.toRight := (Finset.toLeft_disjSum_toRight (u := τ)).symm
          _ = (∅ : Finset ι).disjSum τ.toRight := by rw [hleft]
          _ = τ.toRight.map
              (Function.Embedding.inr : SetLike.Face K ↪ BarycentricVertex K) :=
            Finset.empty_disjSum τ.toRight
          _ = τ.toRight.image Sum.inr := Finset.map_eq_image _ _
      exact hdecomp.symm
  · rintro ⟨ρ, hρ, rfl⟩
    change ρ ∈ barycentricSubdivision K at hρ
    rw [mem_barycentricSubdivision_iff] at hρ
    refine ⟨hρ.1.image _, Or.inr ⟨?_, ?_, ?_, ?_, Or.inl ?_⟩⟩
    · rw [toRight_image_inr]
      exact hρ.1
    · intro σ _hσ
      exact o.processed_length σ
    · rw [toRight_image_inr]
      exact hρ.2
    · intro σ _hσ
      rw [toLeft_image_inr]
      exact Finset.empty_ssubset.mpr (K.isRelLowerSet_faces.prop_of_mem σ.property)
    · exact toLeft_image_inr ρ

/-- Any reverse-inclusion-compatible listing gives a literal finite stellar sequence from the
old-vertex copy to the barycentric subdivision on face-code vertices. -/
theorem stellarEquivalent_barycentricSubdivision (o : ReverseFaceOrder K) :
    _root_.PreAbstractSimplicialComplex.StellarEquivalent (K.map Sum.inl)
      ((barycentricSubdivision K).toPreAbstractSimplicialComplex.map Sum.inr) := by
  rw [← stellarStage_length_eq_barycentricSubdivision_map_inr o]
  exact stellarEquivalent_stellarStage o (le_refl _)

/-- The same sequence supplies the repository's intrinsic stellar-equivalence relation. -/
theorem stellarEquivalentUpToRelabeling_barycentricSubdivision (o : ReverseFaceOrder K) :
    _root_.PreAbstractSimplicialComplex.StellarEquivalentUpToRelabeling (K.map Sum.inl)
      ((barycentricSubdivision K).toPreAbstractSimplicialComplex.map Sum.inr) :=
  (stellarEquivalent_barycentricSubdivision o).stellarEquivalentUpToRelabeling

/-- The canonical reverse listing realizes barycentric subdivision whenever the face collection
is finite, without any finiteness assumption on the ambient vertex type. -/
theorem stellarEquivalent_barycentricSubdivision_of_finite_faces
    (hfaces : K.faces.Finite) :
    _root_.PreAbstractSimplicialComplex.StellarEquivalent (K.map Sum.inl)
      ((barycentricSubdivision K).toPreAbstractSimplicialComplex.map Sum.inr) :=
  stellarEquivalent_barycentricSubdivision (reverseFaceOrderOfFinite hfaces)

/-- Finite face collections also obtain the intrinsic up-to-relabeling formulation. -/
theorem stellarEquivalentUpToRelabeling_barycentricSubdivision_of_finite_faces
    (hfaces : K.faces.Finite) :
    _root_.PreAbstractSimplicialComplex.StellarEquivalentUpToRelabeling (K.map Sum.inl)
      ((barycentricSubdivision K).toPreAbstractSimplicialComplex.map Sum.inr) :=
  stellarEquivalentUpToRelabeling_barycentricSubdivision (reverseFaceOrderOfFinite hfaces)

end TauCeti.PreAbstractSimplicialComplex
