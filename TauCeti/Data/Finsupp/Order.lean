/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finsupp.SMul

/-!
# Order decompositions and vanishing criteria for finitely supported functions

A nonnegative finitely supported function into an ordered additive monoid has total sum zero
exactly when it vanishes (`Finsupp.sum_eq_zero_iff_of_nonneg`). If the monoid is moreover
cancellative, its total sum equals its value at a single index exactly when all off-index values
vanish (`Finsupp.sum_eq_apply_iff_of_nonneg`). Reindexing along a bijection of indices preserves
and reflects nonnegativity (`Finsupp.equivMapDomain_nonneg_iff`), and pushing a nonnegative
function forward along any map does not decrease its value at the image of a point
(`Finsupp.apply_le_mapDomain_apply`). A sum of single-coordinate
functions at distinct indices is bounded by a nonnegative finitely supported function exactly when
each summand fits at its own coordinate (`Finsupp.sum_single_le_iff_of_injective`). When `0` is the
least value, a function below a single-coordinate function is itself supported at that coordinate
(`Finsupp.eq_single_of_le_single`).

On a linearly ordered index type, a finitely supported function splits into its coordinates below a
chosen index, its value at that index, and its coordinates above it. A natural-valued finitely
supported function with an index below `l` in its support splits as `single i 1 + g`, where `i < l`
and every index in the support of `g` is at least `i`. This decomposition supports induction on
ordered monomials by removing one occurrence of their least variable.

It also contains the residual step of the staircase argument: two nonnegative finitely supported
functions of equal mass lose their smaller matched weight, after which neither support has grown and
the sum of the two support sizes has dropped (`Finsupp.exists_residual_marginals`); the
support characterization `Finsupp.single_one_add_single_one_le_iff` of division by a squarefree
quadratic monomial `single u 1 + single v 1` (`u ≠ v`); and subadditive/scaling `Finsupp.sum`
estimates (`Finsupp.sum_add_index_le`, `Finsupp.sum_finset_sum_index_le`,
`Finsupp.sum_smul_index_le`).

Scaling by a positive scalar is strictly monotone for the lexicographic order
(`Finsupp.Lex.posSMulStrictMono`). So for finitely supported functions on a linearly ordered index
type, the open segment between two functions lies in the open lexicographic interval between them
(via `openSegment_subset_Ioo`).
-/

public section

namespace Finsupp

/-- For a natural-valued finitely supported function `f`, `single u 1 ≤ f` holds if and only if
`u ∈ f.support`. -/
theorem single_one_le_iff {σ : Type*} {f : σ →₀ ℕ} {u : σ} :
    single u 1 ≤ f ↔ u ∈ f.support := by
  rw [single_le_iff, Nat.one_le_iff_ne_zero, mem_support_iff]

/-- With values in a partial order whose least element is `0`, a finitely supported function below
`single i a` is itself concentrated at `i`. -/
theorem eq_single_of_le_single {ι M : Type*} [Zero M] [PartialOrder M] [IsBotZeroClass M]
    {f : ι →₀ M} {i : ι} {a : M} (h : f ≤ single i a) : f = single i (f i) := by
  ext j
  obtain rfl | hj := eq_or_ne j i
  · rw [single_eq_same]
  · rw [single_eq_of_ne hj]
    exact le_antisymm ((h j).trans_eq (single_eq_of_ne hj)) zero_le

/-- For distinct indices `u ≠ v`, a natural-valued finitely supported function `f` bounds
`single u 1 + single v 1` if and only if both `u` and `v` lie in `f.support`. -/
theorem single_one_add_single_one_le_iff {σ : Type*} {f : σ →₀ ℕ} {u v : σ} (huv : u ≠ v) :
    single u 1 + single v 1 ≤ f ↔ u ∈ f.support ∧ v ∈ f.support := by
  classical
  rw [le_iff, support_single_add_single huv one_ne_zero one_ne_zero]
  simp [huv, huv.symm, Nat.one_le_iff_ne_zero]

/-- A finite sum of single-coordinate functions at distinct indices is bounded by a
nonnegative finitely supported function exactly when each coordinate is bounded there. -/
theorem sum_single_le_iff_of_injective {ι σ M : Type*} [Fintype ι] [AddCommMonoid M] [LE M]
    {e : ι → σ} (he : Function.Injective e) (a : ι → M) {l : σ →₀ M} (hl : 0 ≤ l) :
    (∑ i, single (e i) (a i)) ≤ l ↔ ∀ i, a i ≤ l (e i) := by
  classical
  have hAt (i : ι) : (∑ j, single (e j) (a j)) (e i) = a i := by
    rw [sum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · exact single_eq_same
    · exact fun j _ hji ↦ single_eq_of_ne (fun h ↦ hji (he h.symm))
  constructor
  · intro h i
    simpa only [hAt] using h (e i)
  · intro h x
    by_cases hx : x ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hx
      simpa only [hAt] using h i
    · rw [sum_apply, Finset.sum_eq_zero]
      · exact hl x
      · exact fun i _ ↦ single_eq_of_ne (fun h ↦ hx ⟨i, h.symm⟩)

/-- Mapping values along a strictly monotone zero-preserving map reflects and preserves the
pointwise `≤` order on finitely supported functions. -/
theorem mapRange_le_mapRange_iff {ι α β : Type*} [Zero α] [Zero β] [LinearOrder α] [Preorder β]
    {f : α → β} (hf : StrictMono f) (hf₀ : f 0 = 0) {g₁ g₂ : ι →₀ α} :
    g₁.mapRange f hf₀ ≤ g₂.mapRange f hf₀ ↔ g₁ ≤ g₂ := by
  simp [Finsupp.le_def, hf.le_iff_le]

/-- Mapping values along a strictly monotone zero-preserving map reflects and preserves the strict
order `<` on finitely supported functions: pointwise `≤`, with strict inequality at some index. -/
theorem mapRange_lt_mapRange_iff {ι α β : Type*} [Zero α] [Zero β] [LinearOrder α] [Preorder β]
    {f : α → β} (hf : StrictMono f) (hf₀ : f 0 = 0) {g₁ g₂ : ι →₀ α} :
    g₁.mapRange f hf₀ < g₂.mapRange f hf₀ ↔ g₁ < g₂ := by
  simp [lt_iff_le_not_ge, mapRange_le_mapRange_iff hf hf₀]

/-- Reindexing a finitely supported function along a bijection of indices preserves and reflects
nonnegativity. -/
@[simp]
theorem equivMapDomain_nonneg_iff {ι κ M : Type*} [Zero M] [LE M] (e : ι ≃ κ) {f : ι →₀ M} :
    0 ≤ equivMapDomain e f ↔ 0 ≤ f := by
  simp only [le_def, FunLike.coe_zero, Pi.zero_apply, equivMapDomain_apply]
  exact (e.forall_congr_left (p := fun i ↦ 0 ≤ f i)).symm

/-- Pushing a nonnegative finitely supported function forward along `f` does not decrease its
value at any point: the value of `mapDomain f x` at `f a` is the sum of the values of `x` on the
fibre of `f` through `a`, one of which is `x a`. -/
theorem apply_le_mapDomain_apply {α β M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] {x : α →₀ M} (hx : 0 ≤ x) (f : α → β) (a : α) :
    x a ≤ mapDomain f x (f a) := by
  classical
  by_cases ha : x a = 0
  · exact ha ▸ mapDomain_nonneg hx (f a)
  rw [mapDomain_apply_eq_sum]
  exact Finset.single_le_sum (fun i _ ↦ hx i) (Finset.mem_filter.2 ⟨mem_support_iff.2 ha, rfl⟩)

/-- A nonnegative finitely supported function has total mass zero if and only if it vanishes. -/
theorem sum_eq_zero_iff_of_nonneg {ι M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {f : ι →₀ M} (hf : 0 ≤ f) :
    f.sum (fun _ r ↦ r) = 0 ↔ f = 0 := by
  rw [Finsupp.sum, Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hf i]
  simp [Finsupp.ext_iff]

/-- A nonnegative finitely supported function into a cancellative ordered additive commutative
monoid has total sum equal to its value at `a` if and only if it vanishes away from `a`. -/
theorem sum_eq_apply_iff_of_nonneg {ι M : Type*} [AddCommMonoid M] [IsLeftCancelAdd M]
    [PartialOrder M] [IsOrderedAddMonoid M] {f : ι →₀ M} (hf : 0 ≤ f) {a : ι} :
    (f.sum fun _ c ↦ c) = f a ↔ ∀ b ≠ a, f b = 0 := by
  classical
  have herase : 0 ≤ f.erase a := fun i ↦ by
    rw [erase_apply]; split_ifs; exacts [le_rfl, hf i]
  rw [← add_sum_erase' f a _ fun _ ↦ rfl, add_eq_left, sum_eq_zero_iff_of_nonneg herase,
    Finsupp.ext_iff]
  refine forall_congr' fun b ↦ ?_
  by_cases hb : b = a <;> simp [hb]

/-- Subadditivity of `Finsupp.sum` under `f + g` for an index-dependent map `h : α → M → N`
vanishing at `0` and subadditive in its second argument. -/
theorem sum_add_index_le {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N] [Preorder N]
    [IsOrderedAddMonoid N] {f g : α →₀ M} {h : α → M → N} (h_zero : ∀ a, h a 0 = 0)
    (h_add : ∀ a x y, h a (x + y) ≤ h a x + h a y) :
    (f + g).sum h ≤ f.sum h + g.sum h := by
  classical
  rw [Finsupp.sum_of_support_subset (f + g) Finsupp.support_add _ fun a _ ↦ h_zero a,
    Finsupp.sum_of_support_subset f Finset.subset_union_left _ fun a _ ↦ h_zero a,
    Finsupp.sum_of_support_subset g Finset.subset_union_right _ fun a _ ↦ h_zero a,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  rw [add_apply]
  exact h_add a (f a) (g a)

/-- Subadditivity of `Finsupp.sum` under a finite sum `∑ j ∈ s, f j` for an index-dependent map
`h : α → M → N` vanishing at `0` and subadditive in its second argument. -/
theorem sum_finset_sum_index_le {α β M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    [Preorder N] [IsOrderedAddMonoid N] {s : Finset β} {f : β → α →₀ M} {h : α → M → N}
    (h_zero : ∀ a, h a 0 = 0) (h_add : ∀ a x y, h a (x + y) ≤ h a x + h a y) :
    (∑ j ∈ s, f j).sum h ≤ ∑ j ∈ s, (f j).sum h :=
  Finset.le_sum_of_subadditive (fun g : α →₀ M ↦ g.sum h) (by simp)
    (fun _ _ ↦ Finsupp.sum_add_index_le h_zero h_add) s f

/-- Scaling estimate for `Finsupp.sum` under `c • f`: if `h a 0 = 0` and
`h a (c • x) ≤ d * h a x`, then `(c • f).sum h ≤ d * f.sum h`. -/
theorem sum_smul_index_le {α R M N : Type*} [AddCommMonoid M] [SMulZeroClass R M]
    [NonUnitalNonAssocSemiring N] [Preorder N] [IsOrderedAddMonoid N]
    {c : R} {f : α →₀ M} {h : α → M → N} {d : N}
    (h_zero : ∀ a, h a 0 = 0) (h_smul : ∀ a x, h a (c • x) ≤ d * h a x) :
    (c • f).sum h ≤ d * f.sum h := by
  rw [Finsupp.sum_smul_index' h_zero]
  simp only [Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ ↦ h_smul a (f a)

variable {ι : Type*} [LinearOrder ι]

/-- A finitely supported function splits into its values before `i`, at `i`, and after `i`. -/
theorem filter_lt_add_single_add_filter_gt {M : Type*} [AddZeroClass M] (f : ι →₀ M) (i : ι) :
    f.filter (· < i) + single i (f i) + f.filter (i < ·) = f := by
  ext j
  rcases lt_trichotomy j i with hj | rfl | hj
  · simp [hj, hj.not_gt, single_eq_of_ne hj.ne]
  · simp
  · simp [hj, hj.not_gt, single_eq_of_ne hj.ne']

/-- If the support of `f` is not bounded below by `l`, split off one occurrence of its least
index `i < l`. Every index in the remaining support is at least `i`. -/
theorem exists_eq_single_add_of_not_forall_le (f : ι →₀ ℕ) {l : ι}
    (h : ¬ ∀ i ∈ f.support, l ≤ i) :
    ∃ (i : ι) (g : ι →₀ ℕ), i < l ∧ (∀ j ∈ g.support, i ≤ j) ∧ f = single i 1 + g := by
  simp only [not_forall, not_le] at h
  obtain ⟨j, hj, hjl⟩ := h
  have hne : f.support.Nonempty := ⟨j, hj⟩
  let i := f.support.min' hne
  have hi : i ∈ f.support := f.support.min'_mem hne
  refine ⟨i, f - single i 1, (f.support.min'_le j hj).trans_lt hjl, fun k hk ↦ ?_, ?_⟩
  · exact f.support.min'_le k (support_tsub hk)
  · simpa only [add_comm] using (sub_add_single_one_cancel (mem_support_iff.1 hi)).symm

section Residual

open Finset

variable {α β R : Type*} [AddCommMonoid R] [LinearOrder R] [IsOrderedCancelAddMonoid R]
  [ExistsAddOfLE R]

/-- Let `f` and `g` be nonnegative of equal mass, with `a` in the support of `f` and `b` in the
support of `g`. Some weight `c ≥ 0` (in the proof, the smaller of `f a` and `g b`) can be removed
from `f` at `a` and from `g` at `b`, leaving nonnegative residuals of equal mass. Their supports are
contained in those of `f` and `g`, and the sum of the two support sizes strictly decreases. -/
theorem exists_residual_marginals (f : α →₀ R) (g : β →₀ R) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hmass : f.sum (fun _ r => r) = g.sum (fun _ r => r)) {a : α} {b : β}
    (ha : a ∈ f.support) (hb : b ∈ g.support) :
    ∃ (c : R) (f' : α →₀ R) (g' : β →₀ R), 0 ≤ c ∧ 0 ≤ f' ∧ 0 ≤ g' ∧
      f'.support ⊆ f.support ∧ g'.support ⊆ g.support ∧
      f'.support.card + g'.support.card < f.support.card + g.support.card ∧
      f'.sum (fun _ r => r) = g'.sum (fun _ r => r) ∧
      single a c + f' = f ∧ single b c + g' = g := by
  classical
  let c := min (f a) (g b)
  -- The residual weights `d` at `a` and `e` at `b` left after removing `c`.
  obtain ⟨d, hd⟩ : ∃ d, f a = c + d := exists_add_of_le (min_le_left (f a) (g b))
  obtain ⟨e, he⟩ : ∃ e, g b = c + e := exists_add_of_le (min_le_right (f a) (g b))
  let f' := f.update a d
  let g' := g.update b e
  have hf' : 0 ≤ f' := by
    intro i
    by_cases hi : i = a
    · subst i
      simpa [f'] using (le_add_iff_nonneg_right c).1 (hd ▸ min_le_left (f a) (g b))
    · simpa [f', update_apply, hi] using hf i
  have hg' : 0 ≤ g' := by
    intro i
    by_cases hi : i = b
    · subst i
      simpa [g'] using (le_add_iff_nonneg_right c).1 (he ▸ min_le_right (f a) (g b))
    · simpa [g', update_apply, hi] using hg i
  have hfs : f'.support ⊆ f.support :=
    (support_update_subset _ _).trans (insert_eq_of_mem ha).subset
  have hgs : g'.support ⊆ g.support :=
    (support_update_subset _ _).trans (insert_eq_of_mem hb).subset
  have hcard : f'.support.card + g'.support.card < f.support.card + g.support.card := by
    have hfcard := card_le_card hfs
    have hgcard := card_le_card hgs
    rcases le_total (f a) (g b) with hle | hle
    · have hna : a ∉ f'.support := by
        simpa [f', c, min_eq_left hle] using hd
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hfs, fun h => hna (h.symm ▸ ha)⟩)
      omega
    · have hnb : b ∉ g'.support := by
        simpa [g', c, min_eq_right hle] using he
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hgs, fun h => hnb (h.symm ▸ hb)⟩)
      omega
  -- Adding the removed weight `c` back recovers the original marginals.
  have hfr : single a c + f' = f := by
    ext i
    by_cases hi : i = a <;> simp [f', hi, ← hd]
  have hgr : single b c + g' = g := by
    ext i
    by_cases hi : i = b <;> simp [g', hi, ← he]
  refine ⟨c, f', g', le_min (hf a) (hg b), hf', hg', hfs, hgs, hcard, ?_, hfr, hgr⟩
  rw [← hfr, ← hgr] at hmass
  simpa [sum_add_index] using hmass

end Residual

section Lex

variable {R N : Type*} [Zero R] [Preorder R] [Zero N] [PartialOrder N]
  [SMulZeroClass R N]

/-- **Positive scaling is strictly monotone for the lexicographic order**, as it is coordinatewise:
the first coordinate where two functions differ is unchanged by a positive scalar. -/
instance Lex.posSMulStrictMono [PosSMulStrictMono R N] : PosSMulStrictMono R (Lex (ι →₀ N)) where
  smul_lt_smul_of_pos_left a ha x y h := by
    obtain ⟨i, hj, hi⟩ := Finsupp.Lex.lt_iff.1 h
    refine Finsupp.Lex.lt_iff.2 ⟨i, fun j hji ↦ ?_, ?_⟩
    · simp only [ofLex_smul, smul_apply, hj j hji]
    · simpa only [ofLex_smul, smul_apply] using smul_lt_smul_of_pos_left hi ha

end Lex

end Finsupp
