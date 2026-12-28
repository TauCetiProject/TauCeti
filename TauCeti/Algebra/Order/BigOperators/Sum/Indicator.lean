/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Indicator
public import Mathlib.Data.Set.Finite.Basic
public import TauCeti.Algebra.Order.BigOperators.Sum.Spacings
public import TauCeti.Order.Chain
import Mathlib.Order.WellFoundedSet

/-!
# Sums of indicators along a chain of sets

For a finite chain `𝓕` of sets and positive coefficients `c`, the function
`w = ∑_{F ∈ 𝓕} c_F 1_F` orders the points by how many members of the chain contain them:
`w e ≤ w f` exactly when every member containing `e` contains `f`
(`IsChain.sum_indicator_apply_le_iff`). In particular this order does not depend on the
coefficients.

Every nonnegative function with finite range is such a sum over a chain of nonempty sets
(`Set.Finite.exists_sum_indicator_superlevel`). In particular this applies to functions with
finite support (`Function.exists_isChain_sum_indicator_eq`). With cancellation, the chain and
its coefficients are unique (`IsChain.eq_of_sum_indicator_eq`, `IsChain.eqOn_of_sum_indicator_eq`).
The members of the chain are the superlevel sets at attained positive values
(`IsChain.mem_iff_exists_pos_superlevel`).
-/

public section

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

/-- A sum `∑_{i ∈ s} c_i 1_{t i}` with positive coefficients is nonzero exactly on the union of the
sets `t i`. -/
theorem Finset.sum_indicator_apply_ne_zero_iff {ι : Type*} [IsOrderedAddMonoid R]
    {s : Finset ι} {t : ι → Set α} {c : ι → R} (hc : ∀ i ∈ s, 0 < c i) {e : α} :
    (∑ i ∈ s, (t i).indicator fun _ ↦ c i) e ≠ 0 ↔ ∃ i ∈ s, e ∈ t i := by
  have h := Finset.sum_eq_zero_iff_of_nonneg
    (f := fun i ↦ (t i).indicator (fun _ ↦ c i) e) fun i hi ↦
    Set.indicator_apply_nonneg (f := fun _ ↦ c i) fun _ ↦ (hc i hi).le
  rw [Finset.sum_apply, Ne, h]
  simp only [Set.indicator_apply_eq_zero, not_forall, exists_prop]
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ and_iff_left (hc i hi).ne'

/-- For a chain `𝓕` of subsets of a nonempty set `E` and positive coefficients `c`, the sum
`∑_{F ∈ 𝓕} c_F 1_F` is nonzero on all of `E` if and only if `E ∈ 𝓕`. -/
theorem IsChain.forall_sum_indicator_apply_ne_zero_iff [IsOrderedAddMonoid R] {E : Set α}
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hE : E.Nonempty) (hsub : ∀ F ∈ 𝓕, F ⊆ E)
    (hc : ∀ F ∈ 𝓕, 0 < c F) :
    (∀ e ∈ E, (∑ F ∈ 𝓕, F.indicator fun _ ↦ c F) e ≠ 0) ↔ E ∈ 𝓕 := by
  simp only [Finset.sum_indicator_apply_ne_zero_iff (t := fun F ↦ F) hc]
  refine ⟨fun h ↦ ?_, fun h e he ↦ ⟨E, h, he⟩⟩
  obtain ⟨e, he⟩ := hE
  obtain ⟨F, hF, -⟩ := h e he
  obtain ⟨G, hG, hmax⟩ := h𝓕.exists_isGreatest 𝓕.finite_toSet ⟨F, hF⟩
  suffices E ⊆ G from (hsub G hG).antisymm this ▸ hG
  intro x hx
  obtain ⟨F, hF, hxF⟩ := h x hx
  exact hmax hF hxF

open Set in
/-- For a sum with strictly positive coefficients, the members of a chain of nonempty sets
are precisely the superlevel sets at attained positive levels. -/
theorem IsChain.mem_iff_exists_pos_superlevel [IsOrderedCancelAddMonoid R]
    {w : α → R} {F : Set α}
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (hne : ∀ G ∈ 𝓕, G.Nonempty)
    (hc : ∀ G ∈ 𝓕, 0 < c G) (hw : (∑ G ∈ 𝓕, G.indicator fun _ ↦ c G) = w) :
    F ∈ 𝓕 ↔ ∃ e, 0 < w e ∧ F = {x | w e ≤ w x} := by
  have hle (e x : α) : w e ≤ w x ↔ ∀ G ∈ 𝓕, e ∈ G → x ∈ G := by
    rw [← hw, h𝓕.sum_indicator_apply_le_iff hc]
  have hpos (e : α) : 0 < w e ↔ ∃ G ∈ 𝓕, e ∈ G := by
    have hnonneg : 0 ≤ w e := by
      rw [← hw, Finset.sum_apply]
      exact Finset.sum_nonneg fun G hG ↦ indicator_nonneg (fun _ _ ↦ (hc G hG).le) e
    rw [hnonneg.lt_iff_ne', ← hw, Finset.sum_indicator_apply_ne_zero_iff (t := fun F ↦ F) hc]
  constructor
  · intro hF
    obtain ⟨p, -, hp⟩ := h𝓕.exists_embedding_mem_iff_subset 𝓕.finite_toSet
      (fun G hG ↦ (hne G hG).empty_ssubset)
    let e := p ⟨F, hF⟩
    have he : e ∈ F := (hp ⟨F, hF⟩ ⟨F, hF⟩).2 Subset.rfl
    refine ⟨e, (hpos e).2 ⟨F, hF, he⟩, Set.ext fun x ↦ ?_⟩
    simp only [mem_ofPred_eq, hle]
    exact ⟨fun hx G hG heG ↦ (hp ⟨F, hF⟩ ⟨G, hG⟩).1 heG hx, fun h ↦ h F hF he⟩
  · rintro ⟨e, he, rfl⟩
    let S := {G ∈ (𝓕 : Set (Set α)) | e ∈ G}
    have hS : IsChain (· ⊆ ·) S := h𝓕.mono fun _ hG ↦ hG.1
    obtain ⟨G, ⟨hG, heG⟩, hmin⟩ := hS.exists_isLeast (𝓕.finite_toSet.sep _)
      (by simpa [S, Set.nonempty_def] using (hpos e).1 he)
    have heq : {x | w e ≤ w x} = G := by
      ext x
      simp only [mem_ofPred_eq, hle]
      exact ⟨fun h ↦ h G hG heG, fun hx H hH heH ↦ hmin ⟨hH, heH⟩ hx⟩
    rwa [heq]

/-- **The chain of a sum of indicators is determined by the sum.** If
`∑_{F ∈ 𝓕} c_F 1_F = ∑_{G ∈ 𝓖} d_G 1_G` for finite chains `𝓕` and `𝓖` of nonempty sets and positive
coefficients, then `𝓕 = 𝓖`. -/
theorem IsChain.eq_of_sum_indicator_eq [IsOrderedCancelAddMonoid R]
    (h𝓕 : IsChain (· ⊆ ·) (𝓕 : Set (Set α))) (h𝓖 : IsChain (· ⊆ ·) (𝓖 : Set (Set α)))
    (hF : ∀ F ∈ 𝓕, F.Nonempty) (hG : ∀ G ∈ 𝓖, G.Nonempty)
    (hc : ∀ F ∈ 𝓕, 0 < c F) (hd : ∀ G ∈ 𝓖, 0 < d G)
    (h : ∑ F ∈ 𝓕, F.indicator (fun _ ↦ c F) = ∑ G ∈ 𝓖, G.indicator fun _ ↦ d G) : 𝓕 = 𝓖 := by
  apply Finset.ext
  intro F
  rw [h𝓕.mem_iff_exists_pos_superlevel hF hc h, h𝓖.mem_iff_exists_pos_superlevel hG hd rfl]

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

open Set Function in
/-- A nonnegative function with finite range is a sum of positive multiples of indicators
along the chain of its superlevel sets at attained positive levels. -/
theorem Set.Finite.exists_sum_indicator_superlevel {α R : Type*} [AddCommMonoid R] [LinearOrder R]
    [IsOrderedAddMonoid R] [ExistsAddOfLE R] {w : α → R}
    (hfin : (w '' support w).Finite) (hw : 0 ≤ w) :
    ∃ 𝓕 : Finset (Set α), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
      (∀ F, F ∈ 𝓕 ↔ ∃ e, 0 < w e ∧ F = {x | w e ≤ w x}) ∧
      ∃ c : Set α → R, (∀ F ∈ 𝓕, 0 < c F) ∧ ∑ F ∈ 𝓕, F.indicator (fun _ ↦ c F) = w := by
  classical
  let s := hfin.toFinset
  let L := fun t : R ↦ {x | t ≤ w x}
  have hs (t) : t ∈ s ↔ ∃ e, 0 < w e ∧ w e = t := by
    simp only [s, Finite.mem_toFinset, mem_image, mem_support]
    exact exists_congr fun e ↦ and_congr_left' (hw e).lt_iff_ne'.symm
  have hpos : ∀ t ∈ s, 0 < t := by
    intro t ht
    obtain ⟨e, he, rfl⟩ := (hs t).1 ht
    exact he
  have inj : InjOn L (s : Set R) := by
    intro a ha b hb hab
    obtain ⟨e, _, rfl⟩ := (hs a).1 ha
    obtain ⟨f, _, rfl⟩ := (hs b).1 hb
    have he : e ∈ L (w e) := le_rfl
    have hf : f ∈ L (w f) := le_rfl
    exact le_antisymm (hab.ge hf) (hab.le he)
  obtain ⟨b, hb, hsum⟩ := s.exists_pos_sum_ite_le_eq hpos
  refine ⟨s.image L, ?_, ?_, b ∘ invFunOn L s, ?_, ?_⟩
  · rw [Finset.coe_image]
    have hL : Antitone L := fun _ _ h _ hx ↦ h.trans hx
    exact hL.isChain_image (isChain_of_trichotomous _)
  · intro F
    simp only [Finset.mem_image, hs, L]
    grind
  · intro F hF
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hF
    rw [comp_apply, inj.leftInvOn_invFunOn ht]
    exact hb t ht
  · rw [Finset.sum_image inj]
    funext x
    rw [Finset.sum_apply]
    calc
      _ = ∑ t ∈ s, if t ≤ w x then b t else 0 := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [comp_apply, inj.leftInvOn_invFunOn ht]
        simp [L, indicator]
      _ = w x := by
        rcases (hw x).eq_or_lt with h | h
        · rw [← h]
          exact Finset.sum_eq_zero fun t ht ↦ ite_eq_right (hpos t ht).not_ge
        exact hsum _ ((hs _).2 ⟨x, h, rfl⟩)

/-- **Every nonnegative function with finite support is a sum of indicators along a chain.** For a
function `w` with finite support and values in a canonically linearly ordered monoid
such as `ℕ` or `ℝ≥0`, there are a finite chain `𝓕` of nonempty subsets of the support
and positive coefficients `c` with `w = ∑_{F ∈ 𝓕} c_F 1_F`. -/
theorem Function.exists_isChain_sum_indicator_eq {α R : Type*} [AddCommMonoid R] [LinearOrder R]
    [CanonicallyOrderedAdd R] (w : α → R) (hw : w.support.Finite) :
    ∃ (𝓕 : Finset (Set α)) (c : Set α → R), IsChain (· ⊆ ·) (𝓕 : Set (Set α)) ∧
      (∀ F ∈ 𝓕, F.Nonempty) ∧ (∀ F ∈ 𝓕, F ⊆ w.support) ∧ (∀ F ∈ 𝓕, 0 < c F) ∧
      ∑ F ∈ 𝓕, F.indicator (fun _ ↦ c F) = w := by
  have : IsOrderedAddMonoid R := CanonicallyOrderedAdd.toIsOrderedAddMonoid
  obtain ⟨𝓕, h𝓕, hmem, c, hc, hsum⟩ :=
    (hw.image w).exists_sum_indicator_superlevel (fun _ ↦ zero_le)
  refine ⟨𝓕, c, h𝓕, ?_, ?_, hc, hsum⟩
  · intro F hF
    obtain ⟨e, -, rfl⟩ := (hmem F).mp hF
    exact ⟨e, le_rfl⟩
  · intro F hF
    obtain ⟨e, he, rfl⟩ := (hmem F).mp hF
    exact fun x hx ↦ (he.trans_le hx).ne'
