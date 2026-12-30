/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macdonald.ParkingPolynomial
import Mathlib.Order.Preorder.Finite

/-!
# The zeta map on Dyck area sequences

Read the rows in increasing order of area, breaking ties from bottom to top.
The zeta path has one cell between the diagonal and the path for each attack in this
order, given by `Tuple.standardize` applied to the row areas. Its bounce labels recover
the sorted areas. To invert the map it then suffices
to recover the relative order of rows on consecutive levels: a rise across several
levels must visit every intermediate level.

The word read in that same order has an inversion in a cell precisely for each
dinv pair. Vertical rises become corners, so the zero-corner characteristic gives
the transformed sum in `parkingPolynomial_eq_sum_bounce`.

This is the path transformation of E. Carlsson and A. Mellit, *A proof of the shuffle
conjecture*, arXiv:1508.06239v3, §2.4. We use zero-based row and column numbers.
-/

public section

namespace TauCeti.DyckArea

open Finset MacdonaldParkingFunctions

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

/-- Attacks become exactly the cells between the zeta path and the diagonal. -/
theorem attack_iff_zeta (i j : Fin n) :
    attack a.toFin i j ↔ a.zeta.coarea (standardize a j) ≤ (standardize a i).val ∧
      standardize a i < standardize a j := by
  rw [← not_lt, lt_coarea_zeta_iff, rank_lt_iff, attack_iff]
  simp only [Fin.ext_iff, val_toFin]
  by_cases h : i = j
  · subst j; simp
  omega

/-- Between a lower and a higher row area the path visits every intermediate level. -/
theorem exists_level_between {i j : Fin n} {k : ℕ} (h : i < j) (hi : a i ≤ k)
    (hj : k < a j) : ∃ l, i ≤ l ∧ l < j ∧ a l = k := by
  let p : Fin n := ⟨j.val - 1, by omega⟩
  have hp : p.val + 1 = j.val := by simp only [p]; omega
  have := a.apply_le_apply_add_one hp.symm
  by_cases he : a p = k
  · exact ⟨p, by omega, by omega, he⟩
  have hip : i < p := by
    have : i ≠ p := by intro e; rw [e] at hi; omega
    omega
  obtain ⟨l, hl, hlp, heq⟩ := exists_level_between hip hi (by omega)
  exact ⟨l, hl, by omega, heq⟩
termination_by j.val
decreasing_by omega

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

private theorem exists_prev {j : Fin n} (hj : 0 < a j) :
    ∃ i, i < j ∧ a i + 1 = a j := by
  let z : Fin n := ⟨0, by have := j.isLt; omega⟩
  have hz := a.apply_eq_zero_of_val_eq_zero (j := z) rfl
  have := a.apply_le j
  obtain ⟨i, _, hi, he⟩ := a.exists_level_between (i := z) (j := j) (k := a j - 1)
    (by simp only [z, Fin.lt_def]; omega) (by omega) (by omega)
  exact ⟨i, hi, by omega⟩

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
  obtain ⟨k, hk, hlev⟩ := a.exists_prev (j := j) (by omega)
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

@[simp]
theorem card_areaCells : #a.areaCells = a.area := by
  rw [areaCells, Finset.card_eq_sum_ones, sum_filter, Fintype.sum_prod_type_right, area_def]
  refine sum_congr rfl fun j _ => ?_
  have h := a.apply_add_coarea j
  let l : Fin n := ⟨a.coarea j, by omega⟩
  have he : ({i : Fin n | a.coarea j ≤ i.val ∧ i < j} : Finset (Fin n)) = Ico l j := by
    ext i
    simp [Fin.le_def, l]
  rw [Finset.sum_boole, Nat.cast_id, he, Fin.card_Ico]
  simp only [l]
  omega

/-- Zeta transports the total number of attacks to area. -/
theorem card_attackSet_eq_area_zeta : #(attackSet a.toFin) = a.zeta.area := by
  rw [← card_areaCells]
  refine card_equiv ((standardize a).prodCongr (standardize a)) ?_
  rintro ⟨i, j⟩
  simp [attack_iff_zeta]

/-- The diagonal reading of a word counts dinv as inversions in the zeta cells. -/
@[simp]
theorem attackInv_areaCells_zeta {α : Type*} [LT α] [DecidableLT α] (w : Fin n → α) :
    attackInv a.zeta.areaCells (w ∘ (standardize a).symm) = attackInv (attackSet a.toFin) w := by
  rw [attackInv_def, attackInv_def]
  symm
  refine card_equiv ((standardize a).prodCongr (standardize a)) ?_
  rintro ⟨i, j⟩
  simp [attack_iff_zeta]

/-- Outer corners of the cell set: the last column before the path in a row where
that column has just been crossed by an East step. -/
def corners : Finset (Fin n × Fin n) :=
  {c | c.1.val < a.coarea c.2 ∧
    (∀ i, i.val < a.coarea c.2 → i ≤ c.1) ∧ ∀ j < c.2, a.coarea j ≤ c.1.val}

@[simp]
theorem mem_corners {c : Fin n × Fin n} :
    c ∈ a.corners ↔ c.1.val < a.coarea c.2 ∧
      (∀ i : Fin n, i.val < a.coarea c.2 → i ≤ c.1) ∧ ∀ j < c.2, a.coarea j ≤ c.1.val := by
  simp [corners]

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
  obtain ⟨l, hl, he⟩ := a.exists_prev (j := j) (by omega)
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

/-- Successive North steps in one column correspond exactly to corners after zeta. -/
@[simp↓]
theorem mem_corners_zeta_iff (i j : Fin n) :
    (standardize a i, standardize a j) ∈ a.zeta.corners ↔ (i, j) ∈ columnSet a.toFin := by
  rw [mem_columnSet, val_toFin, val_toFin]
  exact ⟨a.rise_of_corner, fun h => a.corner_of_rise h.1 h.2⟩

/-- Reading labels diagonally sends the parking condition to strict decrease
across every corner, in both directions. -/
theorem wordParking_iff_corners_zeta {m : ℕ} (w : Fin n → Fin m) :
    wordParking a.toFin w ↔
      ∀ c ∈ a.zeta.corners, w ((standardize a).symm c.2) < w ((standardize a).symm c.1) := by
  rw [wordParking_iff_forall_mem_columnSet (by simpa using a.apply_le)]
  simp only [Prod.forall]
  conv_rhs =>
    rw [(standardize a).surjective.forall]
    enter [i]
    rw [(standardize a).surjective.forall]
  simp only [mem_corners_zeta_iff, Equiv.symm_apply_apply]

/-- Diagonal reading preserves the full zero-corner characteristic, including
the monomial of each word. -/
@[simp]
theorem attackCharacteristic_zeta {R : Type*} [CommSemiring R] (m : ℕ) (r : R) :
    attackCharacteristic m a.zeta.areaCells a.zeta.corners 0 r =
      attackCharacteristic m (attackSet a.toFin) (columnSet a.toFin) 0 r := by
  classical
  rw [attackCharacteristic_zero, attackCharacteristic_zero]
  symm
  refine sum_equiv ((standardize a).arrowCongr (Equiv.refl (Fin m))) ?_ ?_
  · intro w
    simp only [mem_filter, mem_univ, true_and, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Function.comp_apply]
    rw [← a.wordParking_iff_corners_zeta,
      wordParking_iff_forall_mem_columnSet (by simpa using a.apply_le)]
  · intro w _
    have hw : (standardize a).arrowCongr (Equiv.refl (Fin m)) w = w ∘ (standardize a).symm := by
      funext i
      rw [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.id_comp]
    rw [hw, attackInv_areaCells_zeta]
    congr 1
    exact (Equiv.prod_comp (standardize a).symm (fun i => MvPolynomial.X (R := R) (w i))).symm

end

end TauCeti.DyckArea

namespace TauCeti.MacdonaldParkingFunctions

open TauCeti.DyckArea

/-- The ordinary parking polynomial in the transformed path model, with the
bounce weight and zero weights at all corners. -/
theorem parkingPolynomial_eq_sum_bounce (n m : ℕ) :
    parkingPolynomial n m = ∑ a : TauCeti.DyckArea n,
      MvPolynomial.C (t ^ a.bounce) * attackCharacteristic m a.areaCells a.corners 0 q := by
  classical
  rw [parkingPolynomial_eq_sum_attackCharacteristic, sum_filter_dyckArea,
    ← Equiv.sum_comp (zetaEquiv n) (fun a =>
      MvPolynomial.C (t ^ a.bounce) * attackCharacteristic m a.areaCells a.corners 0 q)]
  simp only [zetaEquiv_apply, bounce_zeta, attackCharacteristic_zeta, area_toFin]

end TauCeti.MacdonaldParkingFunctions
