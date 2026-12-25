/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Algebra.Order.Sub.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Chain
import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Order.WellFoundedSet
import TauCeti.Order.Chain

/-!
# Sums of indicators along a chain of sets

For a finite chain `𝓕` of sets and positive coefficients `c`, the function
`w = ∑_{F ∈ 𝓕} c_F 1_F` orders the points by how many members of the chain contain them:
`w e ≤ w f` exactly when every member containing `e` contains `f`
(`IsChain.sum_indicator_apply_le_iff`). In particular this order does not depend on the
coefficients.

Every nonnegative function with finite support is such a sum over a chain of nonempty sets
(`Function.exists_isChain_sum_indicator_eq`), and the chain and its coefficients are unique
(`IsChain.eq_of_sum_indicator_eq`, `IsChain.eqOn_of_sum_indicator_eq`). The members of the chain are
the nonempty sets `{x | t ≤ w x}` for `t > 0`.

The total of such a sum over a finite set `s` is `∑_{F ∈ 𝓕} |s ∩ F| c_F`, for any finite family
`𝓕` (`Finset.sum_sum_indicator_apply`).
-/

public section

/-- The total of `∑_{F ∈ 𝓕} c_F 1_F` over a finite set `s` is `∑_{F ∈ 𝓕} |s ∩ F| c_F`. -/
theorem Finset.sum_sum_indicator_apply {α R : Type*} [AddCommMonoid R] (s : Finset α)
    (𝓕 : Finset (Set α)) (c : Set α → R) :
    ∑ e ∈ s, (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) e = ∑ F ∈ 𝓕, ((s : Set α) ∩ F).ncard • c F := by
  classical
  simp only [Finset.sum_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  simp only [Set.indicator_apply]
  rw [← Finset.sum_filter, Finset.sum_const, ← Set.ncard_coe_finset]
  congr 2
  ext
  simp

/-- For a finite chain `𝓕` of sets and positive coefficients `c`, the sum
`w = ∑_{F ∈ 𝓕} c_F 1_F` satisfies `w e ≤ w f` if and only if every member of `𝓕` containing `e`
contains `f`. -/
theorem IsChain.sum_indicator_apply_le_iff {α R : Type*} [AddCommMonoid R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R] {𝓕 : Finset (Set α)} {c : Set α → R} {e f : α}
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hc : ∀ F ∈ 𝓕, 0 < c F) :
    (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) e ≤ (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) f ↔
      ∀ F ∈ 𝓕, e ∈ F → f ∈ F := by
  simp only [Finset.sum_apply]
  refine ⟨fun h F hF he ↦ ?_, fun h ↦ Finset.sum_le_sum fun G hG ↦ ?_⟩
  · by_contra hf
    refine h.not_gt (Finset.sum_lt_sum (fun G hG ↦ ?_) ⟨F, hF, by simp [he, hf, hc F hF]⟩)
    by_cases hfG : f ∈ G
    · -- A member of the chain containing `f ∉ F` contains `F`, hence `e`.
      have heG : e ∈ G := (h𝓕.total hG hF).elim (fun hGF ↦ (hf (hGF hfG)).elim) fun hFG ↦ hFG he
      simp [hfG, heG]
    · rw [Set.indicator_of_notMem hfG]
      exact Set.indicator_apply_nonneg fun _ ↦ (hc G hG).le
  · by_cases heG : e ∈ G
    · simp [heG, h G hG heG]
    · rw [Set.indicator_of_notMem heG]
      exact Set.indicator_apply_nonneg fun _ ↦ (hc G hG).le

section Unique

variable {α R : Type*} [AddCommMonoid R] [PartialOrder R] {𝓕 𝓖 : Finset (Set α)}
  {c d : Set α → R}

/-- A sum `∑_{F ∈ 𝓕} c_F 1_F` with positive coefficients is nonzero exactly on the union of the
members of `𝓕`. -/
theorem Finset.sum_indicator_apply_ne_zero_iff [IsOrderedAddMonoid R] (hc : ∀ F ∈ 𝓕, 0 < c F)
    {e : α} :
    (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) e ≠ 0 ↔ ∃ F ∈ 𝓕, e ∈ F := by
  have h := Finset.sum_eq_zero_iff_of_nonneg (f := fun F ↦ F.indicator (fun _ ↦ c F) e) fun F hF ↦
    Set.indicator_apply_nonneg (f := fun _ ↦ c F) fun _ ↦ (hc F hF).le
  rw [Finset.sum_apply, Ne, h]
  simp only [Set.indicator_apply_eq_zero, not_forall, exists_prop]
  exact exists_congr fun F ↦ and_congr_right fun hF ↦ and_iff_left (hc F hF).ne'

/-- For a chain `𝓕` of subsets of a nonempty set `E` and positive coefficients `c`, the sum
`∑_{F ∈ 𝓕} c_F 1_F` is nonzero on all of `E` if and only if `E ∈ 𝓕`. -/
theorem IsChain.forall_sum_indicator_apply_ne_zero_iff [IsOrderedAddMonoid R] {E : Set α}
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hE : E.Nonempty) (hsub : ∀ F ∈ 𝓕, F ⊆ E)
    (hc : ∀ F ∈ 𝓕, 0 < c F) :
    (∀ e ∈ E, (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) e ≠ 0) ↔ E ∈ 𝓕 := by
  simp only [Finset.sum_indicator_apply_ne_zero_iff hc]
  refine ⟨fun h ↦ ?_, fun h e he ↦ ⟨E, h, he⟩⟩
  obtain ⟨e, he⟩ := hE
  obtain ⟨F, hF, -⟩ := h e he
  obtain ⟨G, hG, hmax⟩ := h𝓕.exists_isGreatest 𝓕.finite_toSet ⟨F, hF⟩
  suffices E ⊆ G from (hsub G hG).antisymm this ▸ hG
  intro x hx
  obtain ⟨F, hF, hxF⟩ := h x hx
  exact hmax hF hxF

/-- **The chain of a sum of indicators is determined by the sum.** If
`∑_{F ∈ 𝓕} c_F 1_F = ∑_{G ∈ 𝓖} d_G 1_G` for finite chains `𝓕` and `𝓖` of nonempty sets and positive
coefficients, then `𝓕 = 𝓖`. -/
theorem IsChain.eq_of_sum_indicator_eq [IsOrderedCancelAddMonoid R]
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (h𝓖 : IsChain (· ⊆ ·) (𝓖 : Set (Set α)))
    (hF : ∀ F ∈ 𝓕, F.Nonempty) (hG : ∀ G ∈ 𝓖, G.Nonempty)
    (hc : ∀ F ∈ 𝓕, 0 < c F) (hd : ∀ G ∈ 𝓖, 0 < d G)
    (h : ∑ F ∈ 𝓕, F.indicator (fun _ ↦ c F) = ∑ G ∈ 𝓖, G.indicator fun _ ↦ d G) : 𝓕 = 𝓖 := by
  suffices key : ∀ {𝓕 𝓖 : Finset (Set α)} {c d : Set α → R},
      IsChain (· ⊆ ·) (𝓕 : Set (Set α)) → IsChain (· ⊆ ·) (𝓖 : Set (Set α)) →
      (∀ F ∈ 𝓕, F.Nonempty) → (∀ F ∈ 𝓕, 0 < c F) → (∀ G ∈ 𝓖, 0 < d G) →
      ∑ F ∈ 𝓕, F.indicator (fun _ ↦ c F) = ∑ G ∈ 𝓖, G.indicator (fun _ ↦ d G) → 𝓕 ⊆ 𝓖 from
    (key h𝓕 h𝓖 hF hc hd h).antisymm (key h𝓖 h𝓕 hG hd hc h.symm)
  clear * -
  intro 𝓕 𝓖 c d h𝓕 h𝓖 hne hc hd h F hF
  -- Choose `e ∈ F` outside all smaller members, and the least member `G` of `𝓖` containing `e`.
  obtain ⟨p, -, hp⟩ := h𝓕.exists_embedding_mem_iff_subset (I := ∅) 𝓕.finite_toSet
    fun F hF ↦ (hne F hF).empty_ssubset
  have he : ∀ G ∈ 𝓕, p ⟨F, hF⟩ ∈ G ↔ F ⊆ G := fun G hG ↦ hp ⟨F, hF⟩ ⟨G, hG⟩
  set e := p ⟨F, hF⟩
  obtain ⟨G₀, hG₀⟩ : ∃ G ∈ 𝓖, e ∈ G := by
    rw [← Finset.sum_indicator_apply_ne_zero_iff hd, ← h, Finset.sum_indicator_apply_ne_zero_iff hc]
    exact ⟨F, hF, (he F hF).2 subset_rfl⟩
  obtain ⟨G, ⟨hG, heG⟩, hleast⟩ := (h𝓖.mono fun _ h ↦ h.1 :
    IsChain (· ≤ ·) {G | G ∈ 𝓖 ∧ e ∈ G}).exists_isLeast
      (𝓖.finite_toSet.subset fun _ h ↦ h.1) ⟨G₀, hG₀⟩
  -- Both `F` and `G` are the set of points where the common sum is at least its value at `e`.
  suffices hFG : F = G by rwa [hFG]
  ext x
  have hx := h𝓕.sum_indicator_apply_le_iff hc (e := e) (f := x)
  rw [h, h𝓖.sum_indicator_apply_le_iff hd] at hx
  exact ⟨fun hxF ↦ hx.2 (fun F' hF' heF' ↦ (he F' hF').1 heF' hxF) G hG heG,
    fun hxG ↦ hx.1 (fun G' hG' heG' ↦ hleast ⟨hG', heG'⟩ hxG) F hF ((he F hF).2 subset_rfl)⟩

end Unique

/-- **The coefficients of a sum of indicators along a chain of nonempty sets are determined by the
sum.** This needs no order on the coefficients, only cancellation. -/
theorem IsChain.eqOn_of_sum_indicator_eq {α R : Type*} [AddCommMonoid R] [IsCancelAdd R]
    {𝓕 : Finset (Set α)} {c d : Set α → R} (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α)))
    (hF : ∀ F ∈ 𝓕, F.Nonempty)
    (h : ∑ F ∈ 𝓕, F.indicator (fun _ ↦ c F) = ∑ F ∈ 𝓕, F.indicator fun _ ↦ d F) :
    Set.EqOn c d 𝓕 := by
  classical
  obtain ⟨p, -, hp⟩ := h𝓕.exists_embedding_mem_iff_subset (I := ∅) 𝓕.finite_toSet
    fun F h ↦ (hF F h).empty_ssubset
  -- The value at the point `p F` is the sum of the coefficients of the members containing `F`.
  have hval (b : Set α → R) {F : Set α} (hF : F ∈ 𝓕) :
      (∑ G ∈ 𝓕, G.indicator fun _ ↦ b G) (p ⟨F, hF⟩) = b F + ∑ G ∈ 𝓕 with F ⊂ G, b G := by
    have hfilter : {G ∈ 𝓕 | F ⊆ G} = insert F {G ∈ 𝓕 | F ⊂ G} := by
      ext G
      simp only [Finset.mem_filter, Finset.mem_insert, subset_iff_ssubset_or_eq]
      grind
    rw [Finset.sum_apply, ← Finset.sum_insert (by simp), ← hfilter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun G hG ↦ by
      rw [Set.indicator_apply, if_congr (hp ⟨F, hF⟩ ⟨G, hG⟩) rfl rfl]
  intro F hF
  refine (Set.Finite.wellFoundedOn (r := fun F G ↦ G ⊂ F) 𝓕.finite_toSet).induction hF
    (P := fun F ↦ c F = d F) fun F hF ih ↦ ?_
  have := congrFun h (p ⟨F, hF⟩)
  rw [hval c hF, hval d hF, Finset.sum_congr rfl fun G hG ↦
    ih G (Finset.mem_filter.1 hG).1 (Finset.mem_filter.1 hG).2] at this
  exact add_right_cancel this

/-- **Every nonnegative function with finite support is a sum of indicators along a chain.** For a
function `w` with finite support and values in a canonically linearly ordered monoid with
subtraction, such as `ℕ` or `ℝ≥0`, there are a finite chain `𝓕` of nonempty subsets of the support
and positive coefficients `c` with `w = ∑_{F ∈ 𝓕} c_F 1_F`. -/
theorem Function.exists_isChain_sum_indicator_eq {α R : Type*} [AddCommMonoid R] [LinearOrder R]
    [CanonicallyOrderedAdd R] [Sub R] [OrderedSub R] (w : α → R) (hw : w.support.Finite) :
    ∃ (𝓕 : Finset (Set α)) (c : Set α → R), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
      (∀ F ∈ 𝓕, F.Nonempty) ∧ (∀ F ∈ 𝓕, F ⊆ w.support) ∧ (∀ F ∈ 𝓕, 0 < c F) ∧
      ∑ F ∈ 𝓕, F.indicator (fun _ ↦ c F) = w := by
  classical
  induction h : w.support.ncard using Nat.strong_induction_on generalizing w with
  | _ n ih
  rcases w.support.eq_empty_or_nonempty with h0 | hne
  · exact ⟨∅, 0, by simp, by simp, by simp, by simp, by simp [Function.support_eq_empty_iff.1 h0]⟩
  -- Subtract the least nonzero value `w e` on the support, and apply induction to the difference.
  obtain ⟨e, he, hmin⟩ := Set.exists_min_image _ w hw hne
  have hsub : (fun x ↦ w x - w e).support ⊂ w.support := by
    refine (Set.ssubset_iff_of_subset fun x hx ↦ ?_).2 ⟨e, he, by simp⟩
    rw [Function.mem_support] at hx ⊢
    exact fun h0 ↦ hx (by simp [h0])
  obtain ⟨𝓕, c, h𝓕, hF, hFw, hc, hsum⟩ :=
    ih _ (h ▸ Set.ncard_lt_ncard hsub hw) (fun x ↦ w x - w e) (hw.subset hsub.subset) rfl
  have hnot : w.support ∉ 𝓕 := fun hmem ↦ hsub.not_subset (hFw _ hmem)
  have hupd : ∀ F ∈ 𝓕, Function.update c w.support (w e) F = c F := fun F hF ↦
    Function.update_of_ne (fun h : F = w.support ↦ hnot (h ▸ hF)) _ _
  refine ⟨insert w.support 𝓕, Function.update c w.support (w e), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact h𝓕.insert fun F hF _ ↦ Or.inr ((hFw F hF).trans hsub.subset)
  · simpa [hne] using hF
  · simpa using fun F hF ↦ (hFw F hF).trans hsub.subset
  · simp only [Finset.forall_mem_insert, Function.update_self]
    exact ⟨pos_iff_ne_zero.2 he, fun F hF ↦ (hupd F hF).symm ▸ hc F hF⟩
  · rw [Finset.sum_insert hnot, Function.update_self,
      Finset.sum_congr rfl fun F hF ↦ by rw [hupd F hF], hsum]
    ext x
    by_cases hx : x ∈ w.support
    · simp [Set.indicator_of_mem hx, add_tsub_cancel_of_le (hmin x hx)]
    · simp [Function.notMem_support.1 hx]
