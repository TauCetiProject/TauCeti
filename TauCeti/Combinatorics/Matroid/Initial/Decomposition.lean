/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Matroid.Sum
public import TauCeti.Combinatorics.Matroid.Initial.Flag
public import TauCeti.Combinatorics.Matroid.Minor.Contract
import Mathlib.Order.Disjointed
import Mathlib.Order.WellFoundedSet
import TauCeti.Order.Chain

/-!
# Direct sums for flag initial matroids

A base adapted to a finite chain of subsets of the ground set can be chosen one layer at a
time. At each member `F`, restrict to `F` and contract the union of all strictly earlier members.
This union is the predecessor of `F`, or the empty set at the first step.
If the chain does not contain `∅`, every layer is nonempty
(`Matroid.flagMinor_ground_nonempty`).

`Matroid.flagInitial_eq_disjointSigma` identifies the initial matroid with the direct sum of
these minors when the chain contains the ground set. Adjoining the ground set leaves the
initial matroid unchanged. Neither flatness nor looplessness is needed: in particular the
first layer retains the original loops it contains.

## References

* D. Jensen, M. Kutler and J. Usatine, *The motivic zeta functions of a matroid*,
  arXiv:1910.01291v1, §2, in particular Proposition 2.9.
-/

public section

open Set
open scoped Function

namespace Matroid

variable {α : Type*} {M : Matroid α} {𝓕 : Finset (Set α)} {B : Set α}

/-- Restrict to `F` and contract the union of all strictly smaller members of `𝓕`. For a
flag of ground-set subsets this is the minor on the layer of `F`. The first contraction
is by the empty set, even when `M` has loops. -/
noncomputable def flagMinor (M : Matroid α) (𝓕 : Finset (Set α)) (F : 𝓕) : Matroid α :=
  (M ↾ F.val) ／ ⋃₀ (↑𝓕 ∩ Iio F.val)

theorem flagMinor_def (M : Matroid α) (𝓕 : Finset (Set α)) (F : 𝓕) :
    M.flagMinor 𝓕 F = (M ↾ F.val) ／ ⋃₀ (↑𝓕 ∩ Iio F.val) := (rfl)

/-- The ground set of a flag minor is the corresponding successive difference. -/
@[simp] theorem flagMinor_ground (M : Matroid α) (𝓕 : Finset (Set α)) (F : 𝓕) :
    (M.flagMinor 𝓕 F).E = F.val \ ⋃₀ (↑𝓕 ∩ Iio F.val) := by
  rw [flagMinor_def, contract_ground, restrict_ground_eq]

/-- In a chain of sets not containing `∅`, every layer is nonempty: a member strictly contains
the union of the members strictly below it. -/
theorem flagMinor_ground_nonempty (M : Matroid α) (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hne : ∅ ∉ 𝓕) (F : 𝓕) : (M.flagMinor 𝓕 F).E.Nonempty := by
  rw [flagMinor_ground]
  have hc := h𝓕.mono (inter_subset_left (t := Iio F.val))
  rcases hc.sSup_eq_bot_or_mem (𝓕.finite_toSet.inter_of_left _) with h | h
  · rw [Set.sSup_eq_sUnion, Set.bot_eq_empty] at h
    rw [h, sdiff_empty, ← ne_empty_iff_nonempty]
    rintro hF
    exact hne (hF ▸ F.property)
  · rw [Set.sSup_eq_sUnion] at h
    exact nonempty_of_ssubset h.2

/-- The layer `M|F / pred(F)` of a member `F ⊆ M.E` of `𝓕` is finite when `M` is finite. -/
theorem flagMinor_finite (M : Matroid α) [M.Finite] {F : 𝓕} (hF : F.val ⊆ M.E) :
    (M.flagMinor 𝓕 F).Finite :=
  ⟨by simpa using (M.ground_finite.subset hF).sdiff⟩

private theorem flagMinor_ground_eq_disjointed [LocallyFiniteOrderBot 𝓕]
    (M : Matroid α) (F : 𝓕) :
    (M.flagMinor 𝓕 F).E = disjointed Subtype.val F := by
  ext e
  simp [disjointed_apply, Finset.sup_eq_iSup, mem_sUnion, Subtype.exists]
  grind

/-- The successive differences of a chain give disjoint ground sets. -/
theorem pairwise_disjoint_flagMinor_ground (M : Matroid α)
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) :
    Pairwise (Disjoint on fun F ↦ (M.flagMinor 𝓕 F).E) := by
  classical
  let : LinearOrder 𝓕 := h𝓕.lt_of_le.linearOrder
  let := LocallyFiniteOrderBot.ofIic 𝓕 (fun F ↦ (Iic F).toFinset) (by simp)
  simp_rw [flagMinor_ground_eq_disjointed]
  exact disjoint_disjointed _

/-- The layers cover the union of the original family, even without comparability. -/
theorem iUnion_flagMinor_ground (M : Matroid α) (𝓕 : Finset (Set α)) :
    ⋃ F : 𝓕, (M.flagMinor 𝓕 F).E = ⋃ F : 𝓕, F.val := by
  classical
  let := LocallyFiniteOrderBot.ofIic 𝓕 (fun F ↦ (Iic F).toFinset) (by simp)
  simp_rw [flagMinor_ground_eq_disjointed]
  exact iUnion_disjointed

/-- A base of a layer avoids the predecessor and extends a fixed maximal independent
subset of the predecessor to one of `F`. The members need not lie in the ground set. -/
theorem flagMinor_isBase_iff_isBasis' (F : 𝓕) {I J : Set α}
    (hI : M.IsBasis' I (⋃₀ (↑𝓕 ∩ Iio F.val))) :
    (M.flagMinor 𝓕 F).IsBase J ↔
      M.IsBasis' (J ∪ I) F.val ∧ Disjoint J (⋃₀ (↑𝓕 ∩ Iio F.val)) := by
  have h : (M ↾ F.val).IsBasis I (⋃₀ (↑𝓕 ∩ Iio F.val)) :=
    isBasis_restrict_iff'.2 ⟨hI.isBasis_inter_ground, sUnion_subset fun _ h ↦ h.2.le⟩
  rw [flagMinor_def, h.contract_isBase_iff, isBase_restrict_iff']

/-- If `B` meets the predecessor in a maximal independent set, it does so in `F` exactly
when its intersection with the new layer is a base of the minor. -/
theorem flagMinor_isBase_inter_ground_iff_isBasis' (F : 𝓕)
    (hB : M.IsBasis' (B ∩ ⋃₀ (↑𝓕 ∩ Iio F.val)) (⋃₀ (↑𝓕 ∩ Iio F.val))) :
    (M.flagMinor 𝓕 F).IsBase (B ∩ (M.flagMinor 𝓕 F).E) ↔ M.IsBasis' (B ∩ F.val) F.val := by
  have hsub : ⋃₀ (↑𝓕 ∩ Iio F.val) ⊆ F.val := sUnion_subset fun _ h ↦ h.2.le
  rw [flagMinor_isBase_iff_isBasis' F hB, flagMinor_ground,
    and_iff_left (disjoint_sdiff_left.mono_left inter_subset_right),
    ← inter_union_distrib_left, sdiff_union_of_subset hsub]

/-- A set meets every member of a finite chain in a maximal independent subset
exactly when it meets every layer in a base of its minor. -/
theorem forall_isBasis'_inter_iff_forall_flagMinor_isBase
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) :
    (∀ F ∈ 𝓕, M.IsBasis' (B ∩ F) F) ↔
      ∀ F : 𝓕, (M.flagMinor 𝓕 F).IsBase (B ∩ (M.flagMinor 𝓕 F).E) := by
  have step (F : 𝓕) (ih : ∀ G ∈ 𝓕, G ⊂ F.val → M.IsBasis' (B ∩ G) G) :
      (M.flagMinor 𝓕 F).IsBase (B ∩ (M.flagMinor 𝓕 F).E) ↔ M.IsBasis' (B ∩ F.val) F.val := by
    apply flagMinor_isBase_inter_ground_iff_isBasis' F
    have hc := h𝓕.mono (inter_subset_left (t := Iio F.val))
    have hs := hc.sSup_eq_bot_or_mem (𝓕.finite_toSet.inter_of_left _)
    rw [Set.sSup_eq_sUnion, Set.bot_eq_empty] at hs
    rcases hs with h | h
    · simp [h, isBasis'_iff_isBasis_inter_ground]
    exact ih _ h.1 h.2
  refine ⟨fun h F ↦ (step F fun G hG _ ↦ h G hG).2 (h _ F.property), fun h ↦ ?_⟩
  intro F hF
  exact 𝓕.isWF.induction hF (P := fun G ↦ M.IsBasis' (B ∩ G) G) fun G hG ih ↦
    (step ⟨G, hG⟩ ih).1 (h _)

/-- Meeting each member of a chain in a basis is equivalent to choosing a base independently
in each successive minor. The chain need not cover the ground set. -/
theorem forall_isBasis_inter_iff_forall_flagMinor_isBase
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hE : ∀ F ∈ 𝓕, F ⊆ M.E) :
    (∀ F ∈ 𝓕, M.IsBasis (B ∩ F) F) ↔
      ∀ F : 𝓕, (M.flagMinor 𝓕 F).IsBase (B ∩ (M.flagMinor 𝓕 F).E) := by
  rw [← forall_isBasis'_inter_iff_forall_flagMinor_isBase h𝓕]
  exact forall₂_congr fun F hF ↦ (isBasis'_iff_isBasis (hE F hF)).symm

variable [M.Finite]

/-- **Direct-sum decomposition of a flag initial matroid.** For a chain ending in the ground
set, the initial matroid is the direct sum of the restrictions to the flag members contracted
by their predecessors. For flags omitting the ground set see
`flagInitial_eq_disjointSigma_insert_ground`. -/
theorem flagInitial_eq_disjointSigma (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hE : ∀ F ∈ 𝓕, F ⊆ M.E) (htop : M.E ∈ 𝓕) :
    M.flagInitial 𝓕 =
      Matroid.disjointSigma (M.flagMinor 𝓕) (M.pairwise_disjoint_flagMinor_ground h𝓕) := by
  have hcover : ⋃ F : 𝓕, (M.flagMinor 𝓕 F).E = M.E := by
    rw [iUnion_flagMinor_ground]
    exact Subset.antisymm (iUnion_subset fun F ↦ hE _ F.property)
      (subset_iUnion Subtype.val (⟨M.E, htop⟩ : 𝓕))
  refine ext_isBase (by rw [flagInitial_ground, disjointSigma_ground_eq, hcover]) fun B hB ↦ ?_
  rw [flagInitial_ground] at hB
  rw [flagInitial_isBase_iff h𝓕 hE, disjointSigma_isBase_iff, hcover, and_iff_left hB,
    ← forall_isBasis_inter_iff_forall_flagMinor_isBase h𝓕 hE, and_iff_right_of_imp]
  intro h
  simpa [inter_eq_self_of_subset_left hB] using h M.E htop

/-- For any flag of ground-set subsets, include the last layer up to the ground set.
For the empty flag this is the single layer from the empty set to the ground set. -/
theorem flagInitial_eq_disjointSigma_insert_ground [DecidableEq (Set α)]
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hE : ∀ F ∈ 𝓕, F ⊆ M.E) :
    M.flagInitial 𝓕 = Matroid.disjointSigma (M.flagMinor (insert M.E 𝓕)) (by
      apply M.pairwise_disjoint_flagMinor_ground
      rw [Finset.coe_insert]
      exact h𝓕.insert fun G hG _ ↦ Or.inr (hE G hG)) := by
  rw [← flagInitial_insert_ground 𝓕]
  apply flagInitial_eq_disjointSigma
  · rw [Finset.coe_insert]
    exact h𝓕.insert fun G hG _ ↦ Or.inr (hE G hG)
  · simpa using hE
  · exact Finset.mem_insert_self ..

end Matroid
