/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Perm
public import TauCeti.Combinatorics.TopologicalCombinatorics.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.Order.Fin.InitialSegment

/-!
# Cells of the Kuhn subdivision

`kuhnCells` enumerates the staircase chains contained in the integer simplex grid;
`mem_kuhnCells_iff_forall_mem` says a chain is a cell exactly when all its vertices are grid points.
`kuhnCellVertices` gives their finite vertex sets, so faces can be represented by subsets
of those sets. The vertex set determines the base point and the order of the steps.
The facets on the last-coordinate hyperplane of a positive-scale subdivision are the cells
of the lower-dimensional subdivision with a zero appended. For `N > 0` the corner `N • e_n` of the
simplex lies in a single cell (`single_last_mem_kuhnCellVertices_iff`), which is also the only cell
with that base point (`single_last_mem_kuhnCells_iff`).

`exists_subset_kuhnCellVertices_iff` recognizes the sets of vertices of a staircase chain by partial
sums, without a chain at hand: the points have the same coordinate sum, and for any two of them all
partial sums of one exceed those of the other by `0` or `1`. The vertex set of a chain is a maximal
set with this property (`mem_kuhnCellVertices_iff_forall_prefixSum`).
-/

-- Cell and boundary-facet formalization adapted from TauCetiProject/TauCeti#58337.

public section

open Finset

namespace TauCeti.TopologicalCombinatorics

/-- The staircase cells of the scaled simplex, as pairs of a base point and a step order. -/
def kuhnCells (n N : ℕ) : Finset ((Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :=
  (simplexGrid n N ×ˢ univ).filter fun (v, σ) =>
    ∀ t i, 0 ≤ kuhnVertex v σ t i

/-- A staircase chain is a cell if all its vertices are in the grid.
The coordinate sum of the base point suffices since all steps preserve it. -/
@[simp] theorem mem_kuhnCells {n N : ℕ} {v : Fin (n + 1) → ℤ} {σ : Equiv.Perm (Fin n)} :
    (v, σ) ∈ kuhnCells n N ↔ (∀ t i, 0 ≤ kuhnVertex v σ t i) ∧ ∑ i, v i = (N : ℤ) := by
  simp only [kuhnCells, mem_filter, mem_product, mem_univ, and_true, mem_simplexGrid]
  constructor
  · exact fun ⟨⟨_, hsum⟩, hnonneg⟩ => ⟨hnonneg, hsum⟩
  · exact fun ⟨hnonneg, hsum⟩ => ⟨⟨by simpa using hnonneg 0, hsum⟩, hnonneg⟩

/-- The finite set of vertices of the staircase chain specified by a base point and step order. -/
def kuhnCellVertices {n : ℕ} (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :
    Finset (Fin (n + 1) → ℤ) :=
  univ.image (kuhnVertex c.1 c.2)

/-- The vertex set contains exactly the points visited by the staircase chain. -/
@[simp] theorem mem_kuhnCellVertices {n : ℕ} {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)}
    {x : Fin (n + 1) → ℤ} :
    x ∈ kuhnCellVertices c ↔ ∃ t, kuhnVertex c.1 c.2 t = x := by
  simp [kuhnCellVertices]

/-- Every indexed staircase vertex belongs to its vertex set. -/
@[simp high] theorem kuhnVertex_mem_kuhnCellVertices {n : ℕ}
    (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) (t : Fin (n + 1)) :
    kuhnVertex c.1 c.2 t ∈ kuhnCellVertices c :=
  mem_kuhnCellVertices.2 ⟨t, rfl⟩

/-- A staircase chain in dimension `n` has `n + 1` vertices. -/
@[simp] theorem card_kuhnCellVertices {n : ℕ} (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :
    (kuhnCellVertices c).card = n + 1 := by
  simp [kuhnCellVertices, card_image_of_injective _ (kuhnVertex_injective c.1 c.2)]

/-- The image of the vertex set of a staircase chain, listed from its last vertex to its first. -/
theorem image_kuhnCellVertices_eq_image_rev {n : ℕ} {β : Type*} [DecidableEq β]
    (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) (f : (Fin (n + 1) → ℤ) → β) :
    (kuhnCellVertices c).image f =
      univ.image fun t : Fin (n + 1) ↦ f (kuhnVertex c.1 c.2 t.rev) := by
  ext x
  simp only [mem_image, mem_kuhnCellVertices, exists_exists_eq_and, mem_univ, true_and]
  exact Fin.rev_surjective.exists

/-- The cells are exactly the pairs whose vertex sets are contained in the grid. -/
theorem mem_kuhnCells_iff_kuhnCellVertices_subset {n N : ℕ}
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} :
    c ∈ kuhnCells n N ↔ kuhnCellVertices c ⊆ simplexGrid n N := by
  obtain ⟨v, σ⟩ := c
  constructor
  · intro hc x hx
    obtain ⟨t, rfl⟩ := mem_kuhnCellVertices.1 hx
    obtain ⟨hnonneg, hsum⟩ := mem_kuhnCells.1 hc
    exact mem_simplexGrid.2 ⟨hnonneg t, (sum_kuhnVertex v σ t).trans hsum⟩
  · intro hc
    have hgrid (t : Fin (n + 1)) : kuhnVertex v σ t ∈ simplexGrid n N :=
      hc (kuhnVertex_mem_kuhnCellVertices (v, σ) t)
    exact mem_kuhnCells.2 ⟨fun t => (mem_simplexGrid.1 (hgrid t)).1,
      (sum_kuhnVertex v σ 0).symm.trans (mem_simplexGrid.1 (hgrid 0)).2⟩

/-- A pair is a cell exactly when all its staircase vertices lie in the grid. -/
theorem mem_kuhnCells_iff_forall_mem {n N : ℕ} {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} :
    c ∈ kuhnCells n N ↔ ∀ t, kuhnVertex c.1 c.2 t ∈ simplexGrid n N := by
  simp only [mem_kuhnCells_iff_kuhnCellVertices_subset, subset_iff, mem_kuhnCellVertices,
    forall_exists_index, forall_apply_eq_imp_iff]

/-- A pair is a cell precisely when its base has total `N`, its partial sums are weakly
increasing in `[0, N)`, and ties are stepped through in decreasing coordinate order. -/
theorem mem_kuhnCells_iff_prefixSum {n N : ℕ} {v : Fin (n + 1) → ℤ}
    {σ : Equiv.Perm (Fin n)} :
    (v, σ) ∈ kuhnCells n N ↔ (∑ i, v i = (N : ℤ)) ∧
      (∀ i : Fin n, 0 ≤ prefixSum (i.val + 1) v ∧ prefixSum (i.val + 1) v < (N : ℤ)) ∧
      Monotone (fun i : Fin n ↦ prefixSum (i.val + 1) v) ∧
      ∀ ⦃i j : Fin n⦄, i < j → prefixSum (i.val + 1) v = prefixSum (j.val + 1) v →
        σ.symm j < σ.symm i := by
  by_cases hv : ∑ i, v i = (N : ℤ)
  swap
  · simp [mem_kuhnCells, hv]
  simp only [hv, true_and]
  simp only [mem_kuhnCells_iff_kuhnCellVertices_subset, subset_iff, mem_kuhnCellVertices,
    forall_exists_index, forall_apply_eq_imp_iff, mem_simplexGrid_iff_prefixSum,
    sum_kuhnVertex, hv, true_and]
  constructor
  · intro h
    have hbase := h 0
    rw [kuhnVertex_zero] at hbase
    refine ⟨fun i ↦ ⟨(hbase.1 i).1, ?_⟩, hbase.2, ?_⟩
    · have hi := ((h (Fin.last n)).1 i).2
      have ht : (σ.symm i).castSucc < Fin.last n := Fin.castSucc_lt_last _
      rw [prefixSum_kuhnVertex, ite_eq_left ht] at hi
      omega
    · intro i j hij heq
      have hle := (h (σ.symm i).succ).2 hij.le
      simp only [prefixSum_kuhnVertex, Fin.castSucc_lt_succ_iff, le_refl, ite_true, heq] at hle
      have hj : σ.symm j ≤ σ.symm i := by
        by_contra hnot
        rw [ite_eq_right hnot] at hle
        omega
      exact hj.lt_of_ne (σ.symm.injective.ne hij.ne')
  · rintro ⟨hb, hm, ht⟩ t
    refine ⟨fun i ↦ ?_, ?_⟩
    · rw [prefixSum_kuhnVertex]
      have := hb i
      split_ifs <;> omega
    · intro i j hij
      obtain rfl | hij := hij.eq_or_lt
      · rfl
      simp only [prefixSum_kuhnVertex]
      obtain heq | hlt := (hm hij.le).eq_or_lt
      · dsimp only at heq
        have horder := ht hij heq
        simp only [Fin.lt_def, Fin.val_castSucc] at horder ⊢
        split_ifs <;> omega
      · dsimp only at hlt
        split_ifs <;> omega

private theorem kuhnVertex_eq_of_kuhnCellVertices_eq {n : ℕ}
    {v w : Fin (n + 1) → ℤ} {σ τ : Equiv.Perm (Fin n)}
    (h : kuhnCellVertices (v, σ) = kuhnCellVertices (w, τ)) (t : Fin (n + 1)) :
    kuhnVertex v σ t = kuhnVertex w τ t := by
  have hmatch (r : Fin (n + 1)) :
      ∃ q, kuhnVertex w τ q = kuhnVertex v σ r :=
    mem_kuhnCellVertices.1 (h ▸ kuhnVertex_mem_kuhnCellVertices (v, σ) r)
  -- Each base point maximizes the same weight on the common vertex set.
  obtain ⟨p, hp⟩ := hmatch 0
  have hw : kuhnVertex w τ 0 ∈ kuhnCellVertices (v, σ) :=
    h.symm ▸ kuhnVertex_mem_kuhnCellVertices (w, τ) 0
  obtain ⟨q, hq⟩ := mem_kuhnCellVertices.1 hw
  obtain ⟨r, hr⟩ := hmatch t
  have hp' := weighted_sum_sub_val_eq_of_kuhnVertex_eq hp
  have hq' := weighted_sum_sub_val_eq_of_kuhnVertex_eq hq.symm
  have hr' := weighted_sum_sub_val_eq_of_kuhnVertex_eq hr
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at hp' hq'
  have hrt : r = t := Fin.ext (by omega)
  simpa only [hrt] using hr.symm

/-- The vertex set of a staircase chain determines its base point and permutation. -/
theorem kuhnCellVertices_injective (n : ℕ) : Function.Injective (kuhnCellVertices (n := n)) := by
  rintro ⟨v, σ⟩ ⟨w, τ⟩ h
  have hvertex := kuhnVertex_eq_of_kuhnCellVertices_eq h
  have hvw : v = w := by simpa using hvertex 0
  refine Prod.ext hvw ?_
  subst w
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro j
  have hcut (t : Fin (n + 1)) :
      (σ.symm j).castSucc < t ↔ (τ.symm j).castSucc < t := by
    have heq :
        ∑ i ∈ Iic j.castSucc, kuhnVertex v σ t i =
          ∑ i ∈ Iic j.castSucc, kuhnVertex v τ t i := by rw [hvertex t]
    rw [sum_Iic_kuhnVertex_castSucc, sum_Iic_kuhnVertex_castSucc] at heq
    by_cases hs : (σ.symm j).castSucc < t <;> by_cases ht : (τ.symm j).castSucc < t <;>
      simp [hs, ht] at heq ⊢
  apply le_antisymm
  · exact Fin.castSucc_lt_succ_iff.1 ((hcut (τ.symm j).succ).2 Fin.castSucc_lt_succ)
  · exact Fin.castSucc_lt_succ_iff.1 ((hcut (σ.symm j).succ).1 Fin.castSucc_lt_succ)

/-- Two staircase cells have the same vertex set exactly when they are equal. -/
@[simp] theorem kuhnCellVertices_inj {n : ℕ}
    {c d : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} :
    kuhnCellVertices c = kuhnCellVertices d ↔ c = d :=
  (kuhnCellVertices_injective n).eq_iff

/-- **Sets of vertices of a staircase chain by partial sums.** A finite set of integer points lies
in the vertex set of a staircase chain exactly when all its points have the same coordinate sum and,
for any two of them, all partial sums of one exceed those of the other by `0` or `1`. -/
theorem exists_subset_kuhnCellVertices_iff {n : ℕ} {s : Finset (Fin (n + 1) → ℤ)} :
    (∃ c, s ⊆ kuhnCellVertices c) ↔ ∀ x ∈ s, ∀ y ∈ s, ∑ i, x i = ∑ i, y i ∧
      ((∀ k, prefixSum k y = prefixSum k x ∨ prefixSum k y = prefixSum k x + 1) ∨
        ∀ k, prefixSum k x = prefixSum k y ∨ prefixSum k x = prefixSum k y + 1) := by
  constructor
  · rintro ⟨c, hc⟩ x hx y hy
    obtain ⟨a, rfl⟩ := mem_kuhnCellVertices.1 (hc hx)
    obtain ⟨b, rfl⟩ := mem_kuhnCellVertices.1 (hc hy)
    refine ⟨by simp, (le_total a b).imp (fun hab ↦ ?_) fun hba ↦ ?_⟩
    · exact prefixSum_kuhnVertex_eq_or_eq_add_one c.1 c.2 hab
    · exact prefixSum_kuhnVertex_eq_or_eq_add_one c.1 c.2 hba
  · intro h
    obtain rfl | hne := s.eq_empty_or_nonempty
    · exact ⟨(0, 1), empty_subset _⟩
    obtain ⟨v, hv, hmin⟩ := s.exists_minimalFor (fun x k ↦ prefixSum k x) hne
    have hstep {y : Fin (n + 1) → ℤ} (hy : y ∈ s) (k : ℕ) :
        prefixSum k y = prefixSum k v ∨ prefixSum k y = prefixSum k v + 1 := by
      refine (h v hv y hy).2.elim (fun hvy ↦ hvy k) fun hyv ↦ .inl ?_
      have hle (k : ℕ) : prefixSum k y ≤ prefixSum k v := by have := hyv k; omega
      exact (hle k).antisymm (hmin hy hle k)
    -- The steps taken on the way from `v` to the points of `s` form comparable sets.
    let U (x : Fin (n + 1) → ℤ) : Set (Fin n) :=
      {j | prefixSum (j.val + 1) x = prefixSum (j.val + 1) v + 1}
    have hU : IsChain (· ⊆ ·) (U '' s) := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
      refine (h x hx y hy).2.imp (fun hxy j (hj : _ = _) ↦ ?_) fun hyx j (hj : _ = _) ↦ ?_
      · exact (hstep hy _).resolve_left (by have := hxy (j.val + 1); omega)
      · exact (hstep hx _).resolve_left (by have := hyx (j.val + 1); omega)
    obtain ⟨e, he⟩ := hU.exists_equiv_fin_forall_mem_iff_lt (Nat.card_fin n)
    refine ⟨(v, e.symm), fun x hx ↦ mem_kuhnCellVertices.2 ?_⟩
    obtain ⟨t, ht⟩ := he _ ⟨x, hx, rfl⟩
    refine ⟨t, eq_of_sum_eq_of_forall_prefixSum_eq (by simpa using (h v hv x hx).1) fun j ↦ ?_⟩
    have hj : prefixSum (j.val + 1) x = prefixSum (j.val + 1) v + 1 ↔ _ := ht j
    have := hstep hx (j.val + 1)
    rw [prefixSum_kuhnVertex, Equiv.symm_symm]
    grind

/-- **Cells are maximal.** A point with the coordinate sum of a cell is one of its vertices exactly
when, for each of its vertices, all partial sums of one of the two points exceed those of the other
by `0` or `1`. -/
theorem mem_kuhnCellVertices_iff_forall_prefixSum {k : ℕ}
    {c : (Fin (k + 1) → ℤ) × Equiv.Perm (Fin k)} {x : Fin (k + 1) → ℤ}
    (hx : ∑ i, x i = ∑ i, c.1 i) : x ∈ kuhnCellVertices c ↔ ∀ y ∈ kuhnCellVertices c,
      (∀ j, prefixSum j x = prefixSum j y ∨ prefixSum j x = prefixSum j y + 1) ∨
        ∀ j, prefixSum j y = prefixSum j x ∨ prefixSum j y = prefixSum j x + 1 := by
  have hc := exists_subset_kuhnCellVertices_iff.1 ⟨c, subset_rfl⟩
  refine ⟨fun h y hy ↦ (hc y hy x h).2, fun h ↦ ?_⟩
  have hsum (y) (hy : y ∈ kuhnCellVertices c) : ∑ i, x i = ∑ i, y i := by
    obtain ⟨t, rfl⟩ := mem_kuhnCellVertices.1 hy
    rw [hx, sum_kuhnVertex]
  -- Adding `x` gives a subset of a cell, which has no more vertices than `c`.
  obtain ⟨d, hd⟩ := exists_subset_kuhnCellVertices_iff (s := insert x (kuhnCellVertices c)).2 <| by
    intro a ha b hb
    obtain rfl | ha' := mem_insert.1 ha <;> obtain rfl | hb' := mem_insert.1 hb
    · exact ⟨rfl, .inl fun _ ↦ .inl rfl⟩
    · exact ⟨hsum b hb', (h b hb').symm⟩
    · exact ⟨(hsum a ha').symm, h a ha'⟩
    · exact hc a ha' b hb'
  have := eq_of_subset_of_card_le ((subset_insert _ _).trans hd)
    (by rw [card_kuhnCellVertices, card_kuhnCellVertices])
  exact this ▸ hd (mem_insert_self _ _)

/-- The only cell of the subdivision that can contain the corner `N • e_n` of the simplex is the
staircase from it that takes its steps in decreasing order; for `N > 0` this is a cell, by
`single_last_revPerm_mem_kuhnCells`. -/
theorem single_last_mem_kuhnCellVertices_iff {n N : ℕ}
    {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)} (hc : c ∈ kuhnCells n N) :
    Pi.single (Fin.last n) (N : ℤ) ∈ kuhnCellVertices c ↔
      c = (Pi.single (Fin.last n) (N : ℤ), Fin.revPerm) := by
  obtain ⟨v, σ⟩ := c
  have hv : 0 ≤ v := fun i => by simpa using (mem_kuhnCells.1 hc).1 0 i
  simp only [mem_kuhnCellVertices, kuhnVertex_eq_single_last_iff hv, exists_and_left, exists_eq,
    and_true, Prod.mk.injEq, iff_self_and]
  rintro rfl
  -- the proper partial sums of the base point all vanish, so the steps are taken in decreasing
  -- order
  have hlt := (mem_kuhnCells_iff_prefixSum.1 hc).2.2.2
  have hmono : Monotone (Fin.revPerm.trans σ.symm) := StrictMono.monotone fun i j hij =>
    hlt (Fin.rev_lt_rev.2 hij) (by simp only [prefixSum_single, Fin.val_last]; grind)
  simpa using (Equiv.trans_eq_refl_iff_eq_symm.1 ((Equiv.Perm.monotone_iff _).1 hmono)).symm

/-- For `N > 0` the staircase from the corner `N • e_n` that takes its steps in decreasing order is
a cell of the subdivision. -/
theorem single_last_revPerm_mem_kuhnCells {n N : ℕ} (hN : 0 < N) :
    (Pi.single (Fin.last n) (N : ℤ), Fin.revPerm) ∈ kuhnCells n N := by
  refine mem_kuhnCells.2 ⟨fun t => Pi.le_def.1 (?_ : 0 ≤ kuhnVertex _ _ t), by simp⟩
  rw [kuhnVertex_revPerm]
  exact add_nonneg (sub_nonneg.2 (Pi.single_le_single.2 (by omega)))
    (Pi.single_nonneg.2 zero_le_one)

/-- For `N > 0`, the only cell with base point `(0, …, 0, N)` is the one whose steps are taken in
decreasing order, from the last step `e_(n-1) - e_n` down to `e_0 - e_1`. -/
theorem single_last_mem_kuhnCells_iff {n N : ℕ} (hN : 0 < N) {σ : Equiv.Perm (Fin n)} :
    (Pi.single (Fin.last n) (N : ℤ), σ) ∈ kuhnCells n N ↔ σ = Fin.revPerm := by
  refine ⟨fun h => ?_, fun h => h ▸ single_last_revPerm_mem_kuhnCells hN⟩
  exact (Prod.ext_iff.1 ((single_last_mem_kuhnCellVertices_iff h).1
    (mem_kuhnCellVertices.2 ⟨0, kuhnVertex_zero _ _⟩))).2

-- Only the first step can make every vertex after the base lie on the last-coordinate hyperplane.
private theorem forall_kuhnVertex_apply_last_eq_zero_except_iff {n : ℕ} {v : Fin (n + 2) → ℤ}
    {σ : Equiv.Perm (Fin (n + 1))} {t : Fin (n + 2)}
    (hnonneg : 0 ≤ kuhnVertex v σ (Fin.last (n + 1)) (Fin.last (n + 1))) :
    (∀ r ≠ t, kuhnVertex v σ r (Fin.last (n + 1)) = 0) ↔
      t = 0 ∧ σ 0 = Fin.last n ∧ v (Fin.last (n + 1)) = 1 := by
  rw [kuhnVertex_apply_last, ite_eq_left (Fin.castSucc_lt_last _)] at hnonneg
  constructor
  · intro h
    have ht : t = 0 := by
      by_contra hne
      have hz : v (Fin.last (n + 1)) = 0 := by simpa using h 0 (Ne.symm hne)
      omega
    subst t
    have hfirst := h (0 : Fin (n + 1)).succ (Fin.succ_ne_zero _)
    rw [kuhnVertex_apply_last] at hfirst
    split_ifs at hfirst with hstep
    · have hindex : σ.symm (Fin.last n) = 0 :=
        le_antisymm (Fin.castSucc_lt_succ_iff.1 hstep) (Fin.zero_le _)
      exact ⟨rfl, σ.eq_symm_apply.1 hindex.symm, by omega⟩
    · omega
  · rintro ⟨rfl, hσ, hv⟩ r hr
    have hindex : σ.symm (Fin.last n) = 0 := by rw [← hσ, Equiv.symm_apply_apply]
    simp [kuhnVertex_apply_last, hindex, hv, Fin.pos_iff_ne_zero.2 hr]

private theorem kuhnVertex_succ_eq_snoc {n : ℕ} {v : Fin (n + 1) → ℤ}
    {w : Fin (n + 2) → ℤ} {σ : Equiv.Perm (Fin n)} {τ : Equiv.Perm (Fin (n + 1))}
    (hbase : kuhnVertex w τ (0 : Fin (n + 1)).succ = Fin.snoc v 0)
    (hperm : ∀ j, τ j.succ = (σ j).castSucc) (t : Fin (n + 1)) :
    kuhnVertex w τ t.succ = Fin.snoc (kuhnVertex v σ t) 0 := by
  induction t using Fin.induction with
  | zero => simpa only [kuhnVertex_zero] using hbase
  | succ j ih =>
    rw [kuhnVertex_succ w τ j.succ, Fin.castSucc_succ, ih, hperm, kuhnVertex_succ v σ j]
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [kuhnStep_apply, Ne.symm (Fin.castSucc_ne_last _), ← Fin.castSucc_succ]
    · simp [kuhnStep_apply, ← Fin.castSucc_succ]

private theorem kuhnCellVertices_erase_base_eq_image_snoc {n : ℕ} {v : Fin (n + 1) → ℤ}
    {w : Fin (n + 2) → ℤ} {σ : Equiv.Perm (Fin n)} {τ : Equiv.Perm (Fin (n + 1))}
    (hbase : kuhnVertex w τ (0 : Fin (n + 1)).succ = Fin.snoc v 0)
    (hperm : ∀ j, τ j.succ = (σ j).castSucc) :
    (kuhnCellVertices (w, τ)).erase w =
      (kuhnCellVertices (v, σ)).image (Fin.snoc · (0 : ℤ)) := by
  simp only [kuhnCellVertices]
  have herase := image_erase (kuhnVertex_injective w τ) univ 0
  rw [kuhnVertex_zero] at herase
  rw [← herase, ← compl_singleton, ← Fin.image_succ_univ, image_image, image_image]
  congr 1
  funext t
  exact kuhnVertex_succ_eq_snoc hbase hperm t

private theorem one_le_base_last_of_mem_kuhnCells {n N : ℕ} {v : Fin (n + 1) → ℤ}
    {σ : Equiv.Perm (Fin n)} (hN : 0 < N) (hc : (v, σ) ∈ kuhnCells n N) :
    1 ≤ v (Fin.last n) := by
  obtain ⟨hpos, hsum⟩ := mem_kuhnCells.1 hc
  cases n with
  | zero =>
    have hv := (Fin.sum_univ_one v).symm.trans hsum
    rw [Fin.last_zero]
    omega
  | succ n =>
    have h := hpos (Fin.last (n + 1)) (Fin.last (n + 1))
    rw [kuhnVertex_apply_last, ite_eq_left (Fin.castSucc_lt_last _)] at h
    omega

private theorem exists_kuhnCells_erase_base_eq_image_snoc {n N : ℕ} {v : Fin (n + 1) → ℤ}
    {σ : Equiv.Perm (Fin n)} (hN : 0 < N) (hc : (v, σ) ∈ kuhnCells n N) :
    ∃ c ∈ kuhnCells (n + 1) N,
      (kuhnCellVertices c).erase c.1 = (kuhnCellVertices (v, σ)).image (Fin.snoc · (0 : ℤ)) := by
  -- Use `none` for the first position and for the step that lowers the last coordinate.
  let τ : Equiv.Perm (Fin (n + 1)) :=
    (finSuccEquiv n).trans (σ.optionCongr.trans (finSuccEquiv' (Fin.last n)).symm)
  let w : Fin (n + 2) → ℤ :=
    Fin.snoc v 0 - kuhnStep (Fin.last n)
  have hfirst : τ 0 = Fin.last n := by simp [τ]
  have hperm (j : Fin n) : τ j.succ = (σ j).castSucc := by simp [τ]
  have hbase : kuhnVertex w τ (0 : Fin (n + 1)).succ = Fin.snoc v 0 := by
    rw [kuhnVertex_succ, Fin.castSucc_zero, kuhnVertex_zero, hfirst]
    exact sub_add_cancel _ _
  obtain ⟨hpos, hsum⟩ := mem_kuhnCells.1 hc
  refine ⟨(w, τ), mem_kuhnCells.2 ⟨?_, ?_⟩, kuhnCellVertices_erase_base_eq_image_snoc hbase hperm⟩
  · intro t i
    refine Fin.cases ?_ (fun j => ?_) t
    · rw [kuhnVertex_zero]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [w, kuhnStep_apply, Ne.symm (Fin.castSucc_ne_last _)]
      · have hj : 0 ≤ v j := by simpa using hpos 0 j
        have hlast := one_le_base_last_of_mem_kuhnCells hN hc
        simp only [w, Pi.sub_apply, Fin.snoc_castSucc, kuhnStep_apply, Fin.castSucc_inj,
          Fin.succ_last, Fin.castSucc_ne_last, ite_false, sub_zero]
        split_ifs with h
        · subst j
          omega
        · omega
    · rw [kuhnVertex_succ_eq_snoc hbase hperm]
      exact Fin.lastCases (by simp) (fun k => by simpa only [Fin.snoc_castSucc] using hpos j k) i
  · rw [← sum_kuhnVertex w τ (0 : Fin (n + 1)).succ, hbase, Fin.sum_univ_castSucc]
    simpa using hsum

private theorem exists_kuhnCells_image_snoc_eq_erase_base {n N : ℕ} {w : Fin (n + 2) → ℤ}
    {τ : Equiv.Perm (Fin (n + 1))} (hc : (w, τ) ∈ kuhnCells (n + 1) N)
    (hfirst : τ 0 = Fin.last n) (hw : w (Fin.last (n + 1)) = 1) :
    ∃ c ∈ kuhnCells n N,
      (kuhnCellVertices c).image (Fin.snoc · (0 : ℤ)) = (kuhnCellVertices (w, τ)).erase w := by
  let e := (finSuccEquiv n).symm.trans (τ.trans (finSuccEquiv' (Fin.last n)))
  let σ := e.removeNone
  have hperm (j : Fin n) : τ j.succ = (σ j).castSucc := by
    have hne : τ j.succ ≠ Fin.last n := hfirst ▸ τ.injective.ne (Fin.succ_ne_zero _)
    obtain ⟨k, hk⟩ := Fin.eq_castSucc_of_ne_last hne
    have he : e (some j) = some k := by simp [e, hk]
    have hσ : σ j = k := Option.some.inj ((e.removeNone_some ⟨k, he⟩).trans he)
    rw [hσ]
    exact hk.symm
  let v : Fin (n + 1) → ℤ := fun i => kuhnVertex w τ (0 : Fin (n + 1)).succ i.castSucc
  have hbase : kuhnVertex w τ (0 : Fin (n + 1)).succ = Fin.snoc v 0 := by
    have hindex : τ.symm (Fin.last n) = 0 := by rw [← hfirst, Equiv.symm_apply_apply]
    funext i
    exact Fin.lastCases (by simp [kuhnVertex_apply_last, hindex, hw]) (fun j => by simp [v]) i
  obtain ⟨hpos, hsum⟩ := mem_kuhnCells.1 hc
  refine ⟨(v, σ), mem_kuhnCells.2 ⟨fun r i => ?_, ?_⟩,
    (kuhnCellVertices_erase_base_eq_image_snoc hbase hperm).symm⟩
  · simpa only [kuhnVertex_succ_eq_snoc hbase hperm, Fin.snoc_castSucc] using hpos r.succ i.castSucc
  · have hs := sum_kuhnVertex w τ (0 : Fin (n + 1)).succ
    rw [hbase, Fin.sum_univ_castSucc] at hs
    simpa using hs.trans hsum

/-- For positive scale, appending zero to the vertices of a lower-dimensional cell gives
exactly a facet of a cell on the last-coordinate hyperplane. -/
theorem exists_kuhnCellVertices_image_snoc_iff {n N : ℕ} {s : Finset (Fin (n + 2) → ℤ)}
    (hN : 0 < N) :
    (∃ c ∈ kuhnCells n N, (kuhnCellVertices c).image (Fin.snoc · (0 : ℤ)) = s) ↔
      (∃ c ∈ kuhnCells (n + 1) N, ∃ t, (kuhnCellVertices c).erase (kuhnVertex c.1 c.2 t) = s) ∧
        ∀ x ∈ s, x (Fin.last (n + 1)) = 0 := by
  constructor
  · rintro ⟨⟨v, σ⟩, hc, rfl⟩
    obtain ⟨⟨w, τ⟩, hlarge, heq⟩ := exists_kuhnCells_erase_base_eq_image_snoc hN hc
    refine ⟨⟨(w, τ), hlarge, 0, by simpa only [kuhnVertex_zero] using heq⟩, ?_⟩
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.1 hx
    simp
  · rintro ⟨⟨⟨w, τ⟩, hc, t, rfl⟩, hzero⟩
    have hface (r : Fin (n + 2)) (hr : r ≠ t) :
        kuhnVertex w τ r (Fin.last (n + 1)) = 0 :=
      hzero _ (mem_erase.2
        ⟨(kuhnVertex_injective w τ).ne hr, kuhnVertex_mem_kuhnCellVertices (w, τ) r⟩)
    obtain ⟨rfl, hfirst, hw⟩ :=
      (forall_kuhnVertex_apply_last_eq_zero_except_iff ((mem_kuhnCells.1 hc).1 _ _)).1 hface
    simpa only [kuhnVertex_zero] using exists_kuhnCells_image_snoc_eq_erase_base hc hfirst hw

end TauCeti.TopologicalCombinatorics
