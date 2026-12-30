/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.DyckWord.YoungDiagram
public import TauCeti.Data.Fin.Tuple.Standardize
import TauCeti.Combinatorics.Young.Corner
import Mathlib.Order.Preorder.Finite

/-!
# The zeta map on Dyck area sequences

Read the rows in increasing order of area, breaking ties from bottom to top.
The zeta path has one cell between the diagonal and the path for each attack in this
order, given by `Tuple.standardize` applied to the row areas. Its bounce labels recover
the sorted areas. To invert the map it then suffices
to recover the relative order of rows on consecutive levels: a rise across several
levels must visit every intermediate level.

The resulting permutation `zetaEquiv` transports area to bounce. The corners of the
associated Young diagram correspond to successive North steps in the same column.

This is the path transformation of E. Carlsson and A. Mellit, *A proof of the shuffle
conjecture*, arXiv:1508.06239v3, §2.4. We use zero-based row and column numbers.
-/

public section

namespace TauCeti.DyckArea

open Finset

noncomputable section

variable {n : ℕ} (a : DyckArea n)

open Tuple (standardize)

private theorem rank_lt_iff (i j : Fin n) :
    standardize a i < standardize a j ↔ a i < a j ∨ a i = a j ∧ i < j := by
  rw [Tuple.standardize_lt_standardize_iff, Prod.Lex.toLex_lt_toLex]

-- The ranks of these rows form the initial interval preceding the cell interval.
private def before (j : Fin n) : Finset (Fin n) :=
  {i | a i + 1 < a j ∨ a i + 1 = a j ∧ i < j}

private theorem mem_before (i j : Fin n) :
    i ∈ a.before j ↔ a i + 1 < a j ∨ a i + 1 = a j ∧ i < j := by
  simp [before]

private def startCol (j : Fin n) : ℕ :=
  (a.before j).sup fun i => (standardize a i).val + 1

private theorem startCol_le (j : Fin n) : a.startCol j ≤ (standardize a j).val := by
  refine Finset.sup_le fun i hi => Fin.lt_def.mp ((a.rank_lt_iff i j).mpr ?_)
  rw [mem_before] at hi
  omega

private theorem startCol_mono {i j : Fin n} (h : standardize a i ≤ standardize a j) :
    a.startCol i ≤ a.startCol j := by
  rw [← not_lt, rank_lt_iff] at h
  apply Finset.sup_mono
  intro k hk
  rw [mem_before] at hk ⊢
  omega

private theorem lt_startCol_iff (i j : Fin n) :
    (standardize a i).val < a.startCol j ↔ i ∈ a.before j := by
  constructor
  · intro h
    by_contra hi
    apply h.not_ge
    refine Finset.sup_le fun k hk => Fin.lt_def.mp ((a.rank_lt_iff k i).mpr ?_)
    rw [mem_before] at hi hk
    omega
  · exact fun hi => Finset.le_sup (f := fun k => (standardize a k).val + 1) hi

/-- The zeta path, whose rows in diagonal reading order contain the attacks of `a`. -/
def zeta : DyckArea n where
  toFun j := j.val - a.startCol ((standardize a).symm j)
  toFun_eq_zero' j hj := by simp [hj]
  toFun_le_add_one' i j hij := by
    have h := a.startCol_mono (i := (standardize a).symm i) (j := (standardize a).symm j)
      (by simp only [Equiv.apply_symm_apply]; omega)
    omega

/-- The area of a transformed row is its index minus the first column of its cells. -/
theorem zeta_apply (j : Fin n) :
    a.zeta j = j.val - ({i | a i + 1 < a ((standardize a).symm j) ∨
      a i + 1 = a ((standardize a).symm j) ∧ i < (standardize a).symm j} : Finset (Fin n)).sup
        (fun i => (standardize a i).val + 1) := (rfl)

private theorem coarea_zeta_rank (j : Fin n) :
    a.zeta.coarea (standardize a j) = a.startCol j := by
  rw [coarea_def]
  simp only [zeta, coe_mk, Equiv.symm_apply_apply, Nat.sub_sub_self (a.startCol_le j)]

/-- A column precedes the transformed row precisely when it lies more than one level
below, or one level below and earlier in the original path. -/
theorem lt_coarea_zeta_iff (i j : Fin n) :
    (standardize a i).val < a.zeta.coarea (standardize a j) ↔
      a i + 1 < a j ∨ a i + 1 = a j ∧ i < j := by
  rw [coarea_zeta_rank, lt_startCol_iff, mem_before]

/-- Label the vertical segments of the bounce path consecutively from zero. The segment
containing row `j` is one later than that containing the row just below the diagonal
at column `a.coarea j`, with the first column labelled zero. -/
def bounceLabel (j : Fin n) : ℕ :=
  if h : 0 < a.coarea j then
    bounceLabel ⟨a.coarea j - 1, by have := a.apply_add_coarea j; omega⟩ + 1
  else 0
termination_by j.val
decreasing_by have := a.apply_add_coarea j; omega

@[simp]
theorem bounceLabel_eq_zero {j : Fin n} (h : a.coarea j = 0) : a.bounceLabel j = 0 := by
  rw [bounceLabel, dite_eq_right (by omega)]

theorem bounceLabel_eq_succ {i j : Fin n} (h : a.coarea j = i.val + 1) :
    a.bounceLabel j = a.bounceLabel i + 1 := by
  rw [bounceLabel, dite_eq_left (by omega)]
  congr 2
  exact Fin.ext (by simp [h])

/-- The bounce labels of the zeta path are the original row areas in diagonal order. -/
@[simp]
theorem bounceLabel_zeta_standardize (j : Fin n) :
    a.zeta.bounceLabel (standardize a j) = a j := by
  by_cases hj : a j = 0
  · rw [hj]
    apply bounceLabel_eq_zero
    rw [coarea_zeta_rank]
    have he : a.before j = ∅ := by ext i; simp [mem_before, hj]
    simp [startCol, he]
  obtain ⟨k, hk, hlev⟩ := a.exists_prev_level (j := j) (by omega)
  have hk' : k ∈ a.before j := (a.mem_before k j).mpr (.inr ⟨hlev, hk⟩)
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup (a.before j) ⟨k, hk'⟩
    (fun l => (standardize a l).val + 1)
  have hc : a.zeta.coarea (standardize a j) = (standardize a i).val + 1 :=
    (a.coarea_zeta_rank j).trans he
  have hki := (a.lt_startCol_iff k j).mpr hk'
  rw [← a.coarea_zeta_rank, hc] at hki
  have hn : ¬ standardize a i < standardize a k := by omega
  rw [rank_lt_iff] at hn
  rw [mem_before] at hi
  rw [a.zeta.bounceLabel_eq_succ hc, bounceLabel_zeta_standardize i]
  omega
termination_by a j
decreasing_by have := (a.mem_before i j).mp hi; omega

/-- The bounce statistic, summed over all rows. -/
def bounce : ℕ := ∑ j, a.bounceLabel j

theorem bounce_def : a.bounce = ∑ j, a.bounceLabel j := (rfl)

/-- Zeta transports area to bounce. -/
@[simp]
theorem bounce_zeta : a.zeta.bounce = a.area := by
  rw [bounce_def, area_def, ← Equiv.sum_comp (standardize a)]
  simp

private theorem level_eq_of_rank_eq {b : DyckArea n} (hab : a.zeta = b.zeta)
    {i u : Fin n} (hi : standardize a i = standardize b u) : b u = a i := by
  rw [← b.bounceLabel_zeta_standardize u, ← hi, ← hab, bounceLabel_zeta_standardize]

-- In matching diagonal orders, compare rows of nondecreasing area. At distance
-- one the column boundary decides their original order. Split longer rises.
private theorem rank_transfer_lt {b : DyckArea n} (hab : a.zeta = b.zeta)
    {i j u v : Fin n} (hi : standardize a i = standardize b u)
    (hj : standardize a j = standardize b v) (h : i < j) (hle : a i ≤ a j) : u < v := by
  have hui := a.level_eq_of_rank_eq hab hi
  have hvj := a.level_eq_of_rank_eq hab hj
  rcases hle.eq_or_lt with he | hl
  · have hr := (a.rank_lt_iff i j).mpr (.inr ⟨he, h⟩)
    rw [hi, hj, rank_lt_iff] at hr
    omega
  by_cases he : a i + 1 = a j
  · have hc := (a.lt_coarea_zeta_iff i j).mpr (.inr ⟨he, h⟩)
    rw [hi, hj, hab, lt_coarea_zeta_iff] at hc
    omega
  obtain ⟨k, hik, hkj, hk⟩ := a.exists_level_between (k := a i + 1) h (by omega) (by omega)
  have hik' : i < k := hik.lt_of_ne (by intro e; rw [← e] at hk; omega)
  obtain ⟨w, hw⟩ := (standardize b).surjective (standardize a k)
  exact lt_trans (rank_transfer_lt hab hi hw.symm hik' (by omega))
    (rank_transfer_lt hab hw.symm hj hkj (by omega))
termination_by j.val - i.val
decreasing_by all_goals omega

/-- The transformed path determines the entire original area sequence. -/
theorem zeta_injective : Function.Injective (zeta (n := n)) := by
  intro a b hab
  let e := (standardize a).trans (standardize b).symm
  have hr (i : Fin n) : standardize a i = standardize b (e i) := by simp [e]
  have he (i : Fin n) : b (e i) = a i := a.level_eq_of_rank_eq hab (hr i)
  have hm : StrictMono e := by
    intro i j hij
    rcases le_or_gt (a i) (a j) with h | h
    · exact a.rank_transfer_lt hab (hr i) (hr j) hij h
    by_contra! hji
    have hlt := hji.lt_of_ne (e.injective.ne hij.ne')
    have := b.rank_transfer_lt hab.symm (hr j).symm (hr i).symm hlt (by rw [he, he]; omega)
    exact hij.asymm this
  ext i
  simpa only [hm.eq_id, id_eq] using (he i).symm

/-- Zeta permutes the Dyck paths of each semilength, including zero. -/
def zetaEquiv (n : ℕ) : Equiv.Perm (DyckArea n) :=
  Equiv.ofBijective zeta (Finite.injective_iff_bijective.mp zeta_injective)

@[simp]
theorem zetaEquiv_apply : zetaEquiv n a = a.zeta := (rfl)

@[simp]
theorem zetaEquiv_symm_zeta : (zetaEquiv n).symm a.zeta = a :=
  (zetaEquiv n).symm_apply_apply a

@[simp]
theorem zeta_zetaEquiv_symm : ((zetaEquiv n).symm a).zeta = a :=
  (zetaEquiv n).apply_symm_apply a

/-- Cells strictly above the diagonal and to the right of the path, indexed by
(column, row). These are the attacks in the transformed word model. -/
def areaCells : Finset (Fin n × Fin n) :=
  {c | a.coarea c.2 ≤ c.1.val ∧ c.1 < c.2}

@[simp]
theorem mem_areaCells {c : Fin n × Fin n} :
    c ∈ a.areaCells ↔ a.coarea c.2 ≤ c.1.val ∧ c.1 < c.2 := by
  simp [areaCells]

/-- The number of cells in a row is its area. -/
theorem card_filter_mem_areaCells (j : Fin n) :
    #{i | (i, j) ∈ a.areaCells} = a j := by
  have h := a.apply_add_coarea j
  let l : Fin n := ⟨a.coarea j, by omega⟩
  have he : ({i : Fin n | a.coarea j ≤ i.val ∧ i < j} : Finset (Fin n)) = Ico l j := by
    simpa only [Fin.le_def, l] using Finset.filter_le_lt_eq_Ico l j
  simp only [mem_areaCells, he, Fin.card_Ico, l]
  omega

@[simp]
theorem card_areaCells : #a.areaCells = a.area := by
  rw [areaCells, Finset.card_filter, Fintype.sum_prod_type_right, area_def]
  refine sum_congr rfl fun j _ => ?_
  simpa only [mem_areaCells, Finset.card_filter] using a.card_filter_mem_areaCells j

/-- Outer corners of the cell set: the last column before the path in a row where
that column has just been crossed by an East step. -/
def corners : Finset (Fin n × Fin n) :=
  {c | (c.2.rev.val, c.1.val) ∈ a.toYoungDiagram.corners}

@[simp]
theorem mem_corners {c : Fin n × Fin n} :
    c ∈ a.corners ↔ c.1.val < a.coarea c.2 ∧
      (∀ i : Fin n, i.val < a.coarea c.2 → i ≤ c.1) ∧ ∀ j < c.2, a.coarea j ≤ c.1.val := by
  simp only [corners, mem_filter, mem_univ, true_and, YoungDiagram.mem_corners,
    YoungDiagram.isCorner_def, YoungDiagram.mem_iff_lt_rowLen, rowLen_toYoungDiagram,
    Fin.rev_rev, not_lt]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro h i hi
      omega
    · intro h
      by_contra! hlt
      have := a.apply_add_coarea c.2
      have := h ⟨c.1.val + 1, by omega⟩ hlt
      exact (Nat.not_succ_le_self _ this)
  · constructor
    · intro h j hj
      rw [← Fin.rev_rev j, ← rowLen_toYoungDiagram]
      exact (a.toYoungDiagram.rowLen_anti _ _ (Fin.rev_lt_rev.mpr hj)).trans h
    · intro h
      by_cases hl : c.2.rev.val + 1 < n
      · let j : Fin n := ⟨c.2.rev.val + 1, hl⟩
        rw [show c.2.rev.val + 1 = j.val from rfl, rowLen_toYoungDiagram]
        apply h
        rw [← Fin.rev_lt_rev, Fin.rev_rev]
        exact Nat.lt_succ_self _
      · rw [rowLen_toYoungDiagram_eq_zero_of_le _ (by omega)]
        exact Nat.zero_le _

theorem disjoint_corners_areaCells : Disjoint a.corners a.areaCells := by
  exact disjoint_left.mpr fun _ hc he => (a.mem_corners.mp hc).1.not_ge (a.mem_areaCells.mp he).1

private theorem corner_of_rise {i j : Fin n} (h : j.val = i.val + 1) (he : a j = a i + 1) :
    (standardize a i, standardize a j) ∈ a.zeta.corners := by
  refine (a.zeta.mem_corners).mpr ⟨(a.lt_coarea_zeta_iff i j).mpr (by omega), ?_, ?_⟩
  · intro l
    obtain ⟨k, rfl⟩ := (standardize a).surjective l
    rw [lt_coarea_zeta_iff, ← not_lt, rank_lt_iff]
    omega
  · intro l
    obtain ⟨k, rfl⟩ := (standardize a).surjective l
    rw [rank_lt_iff, ← not_lt, lt_coarea_zeta_iff]
    omega

private theorem rise_of_corner {i j : Fin n}
    (hc : (standardize a i, standardize a j) ∈ a.zeta.corners) :
    j.val = i.val + 1 ∧ a j = a i + 1 := by
  obtain ⟨h, hleft, hbelow⟩ := a.zeta.mem_corners.mp hc
  rw [lt_coarea_zeta_iff] at h
  have hmax (k : Fin n) (hk : k < j) (he : a k + 1 = a j) : standardize a k ≤ standardize a i :=
    hleft _ ((a.lt_coarea_zeta_iff k j).mpr (.inr ⟨he, hk⟩))
  obtain ⟨l, hl, he⟩ := a.exists_prev_level (j := j) (by omega)
  have hm := hmax l hl he
  rw [← not_lt, rank_lt_iff] at hm
  refine ⟨?_, by omega⟩
  by_contra hn
  let p : Fin n := ⟨i.val + 1, by omega⟩
  have hp : p.val = i.val + 1 := rfl
  have hpj : p < j := by omega
  -- A rise at p would cross the corner column too early. Any other step forces
  -- another visit to the level of i before j, contradicting maximality.
  have hle : a p ≤ a i := by
    have := a.apply_le_apply_add_one hp
    by_contra! hgt
    have hr := (a.rank_lt_iff p j).mpr (.inr ⟨by omega, hpj⟩)
    exact (hbelow _ hr).not_gt ((a.lt_coarea_zeta_iff i p).mpr (by omega))
  obtain ⟨k, hpk, hkj, hk⟩ := a.exists_level_between hpj hle (by omega)
  exact (hmax k hkj (by omega)).not_gt ((a.rank_lt_iff i k).mpr (by omega))

/-- Corners of the zeta path correspond to vertical rises of the original path. -/
theorem mem_corners_zeta_standardize_iff (i j : Fin n) :
    (standardize a i, standardize a j) ∈ a.zeta.corners ↔
      j.val = i.val + 1 ∧ a j = a i + 1 :=
  ⟨a.rise_of_corner, fun h => a.corner_of_rise h.1 h.2⟩

end

end TauCeti.DyckArea
