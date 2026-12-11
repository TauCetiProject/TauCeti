/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.Combinatorics.TopologicalCombinatorics.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Cells of the Kuhn subdivision

`kuhnCells` enumerates the staircase chains contained in the integer simplex grid.
`kuhnCellVertices` gives their finite vertex sets, so faces can be represented by subsets
of those sets. The vertex set determines the base point and the order of the steps.
In cumulative coordinates a step increments just one coordinate, which also gives the
coordinatewise distance bound between vertices of a cell. The facets on the last-coordinate
hyperplane of a positive-scale subdivision are the cells of the lower-dimensional subdivision
with a zero appended.
-/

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

/-- In cumulative coordinates the step at position `σ.symm j` is the only one that changes
the sum up to the coordinate `j.castSucc`, and it increments that sum by one. -/
theorem sum_Iic_kuhnVertex_castSucc {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (t : Fin (n + 1)) (j : Fin n) :
    ∑ i ∈ Iic j.castSucc, kuhnVertex v σ t i =
      (∑ i ∈ Iic j.castSucc, v i) + if (σ.symm j).castSucc < t then 1 else 0 := by
  have hstep (k : Fin n) :
      ∑ i ∈ Iic j.castSucc,
        (Pi.single k.castSucc 1 - Pi.single k.succ 1 : Fin (n + 1) → ℤ) i =
          if k = j then 1 else 0 := by
    simp only [Pi.sub_apply, sum_sub_distrib, Pi.single_apply, sum_ite_eq', mem_Iic,
      Fin.castSucc_le_castSucc_iff, Fin.succ_le_castSucc_iff]
    rcases lt_trichotomy k j with h | rfl | h
    · simp [h, h.le, h.ne]
    · simp
    · simp [h.not_ge, h.not_gt, h.ne']
  induction t using Fin.induction with
  | zero => simp
  | succ k ih =>
    simp only [kuhnVertex_succ, Pi.add_apply, sum_add_distrib, ih, hstep,
      ← σ.eq_symm_apply, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_succ_iff]
    by_cases h : σ.symm j = k
    · simp [h]
    · simp [h, Ne.symm h, le_iff_lt_or_eq]

private theorem sum_Iic_kuhnVertex_sub_mem_Icc {n : ℕ}
    (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) {s t : Fin (n + 1)} (hst : s ≤ t)
    (i : Fin (n + 1)) :
    (∑ k ∈ Iic i, kuhnVertex v σ t k) - (∑ k ∈ Iic i, kuhnVertex v σ s k) ∈
      Icc (0 : ℤ) 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [← Fin.top_eq_last]
  · rw [sum_Iic_kuhnVertex_castSucc, sum_Iic_kuhnVertex_castSucc, mem_Icc]
    split_ifs with ht hs hs
    · omega
    · omega
    · exact (ht (hs.trans_le hst)).elim
    · omega

private theorem sum_Iio_kuhnVertex_sub_mem_Icc {n : ℕ}
    (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n)) {s t : Fin (n + 1)} (hst : s ≤ t)
    (i : Fin (n + 1)) :
    (∑ k ∈ Iio i, kuhnVertex v σ t k) - (∑ k ∈ Iio i, kuhnVertex v σ s k) ∈
      Icc (0 : ℤ) 1 := by
  refine Fin.cases (by simp [← bot_eq_zero]) (fun j => ?_) i
  have hcut : Iio j.succ = Iic j.castSucc := by
    ext k
    simp [Fin.lt_def, Fin.le_def, Nat.lt_succ_iff]
  rw [hcut]
  exact sum_Iic_kuhnVertex_sub_mem_Icc v σ hst _

/-- In any coordinate, two vertices of the same staircase chain are at distance at most one,
even when the chain leaves the simplex grid. -/
theorem abs_kuhnVertex_sub_le_one {n : ℕ} (v : Fin (n + 1) → ℤ) (σ : Equiv.Perm (Fin n))
    (s t i : Fin (n + 1)) : |kuhnVertex v σ s i - kuhnVertex v σ t i| ≤ 1 := by
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm]
    exact this t s (le_of_not_ge hst)
  have hle := mem_Icc.1 (sum_Iic_kuhnVertex_sub_mem_Icc v σ hst i)
  have hlt := mem_Icc.1 (sum_Iio_kuhnVertex_sub_mem_Icc v σ hst i)
  have hi : i ∉ Iio i := by simp
  rw [← insert_Iio, sum_insert hi, sum_insert hi] at hle
  rw [abs_le]
  omega

/-- The finite set of vertices of the staircase chain specified by a base point and step order. -/
def kuhnCellVertices {n : ℕ} (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :
    Finset (Fin (n + 1) → ℤ) :=
  univ.image (kuhnVertex c.1 c.2)

/-- The vertex set contains exactly the points visited by the staircase chain. -/
@[simp] theorem mem_kuhnCellVertices {n : ℕ} {c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)}
    {x : Fin (n + 1) → ℤ} :
    x ∈ kuhnCellVertices c ↔ ∃ t, kuhnVertex c.1 c.2 t = x := by
  simp [kuhnCellVertices]

/-- A staircase chain in dimension `n` has `n + 1` vertices. -/
@[simp] theorem card_kuhnCellVertices {n : ℕ} (c : (Fin (n + 1) → ℤ) × Equiv.Perm (Fin n)) :
    (kuhnCellVertices c).card = n + 1 := by
  simp [kuhnCellVertices, card_image_of_injective _ (kuhnVertex_injective c.1 c.2)]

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
      hc (mem_kuhnCellVertices.2 ⟨t, rfl⟩)
    exact mem_kuhnCells.2 ⟨fun t => (mem_simplexGrid.1 (hgrid t)).1,
      (sum_kuhnVertex v σ 0).symm.trans (mem_simplexGrid.1 (hgrid 0)).2⟩

private theorem kuhnVertex_eq_of_kuhnCellVertices_eq {n : ℕ}
    {v w : Fin (n + 1) → ℤ} {σ τ : Equiv.Perm (Fin n)}
    (h : kuhnCellVertices (v, σ) = kuhnCellVertices (w, τ)) (t : Fin (n + 1)) :
    kuhnVertex v σ t = kuhnVertex w τ t := by
  have hmatch (r : Fin (n + 1)) :
      ∃ q, kuhnVertex w τ q = kuhnVertex v σ r :=
    mem_kuhnCellVertices.1 (h ▸ mem_kuhnCellVertices.2 ⟨r, rfl⟩)
  -- Each base point maximizes the same weight on the common vertex set.
  obtain ⟨p, hp⟩ := hmatch 0
  have hw : kuhnVertex w τ 0 ∈ kuhnCellVertices (v, σ) :=
    h.symm ▸ mem_kuhnCellVertices.2 ⟨0, rfl⟩
  obtain ⟨q, hq⟩ := mem_kuhnCellVertices.1 hw
  obtain ⟨r, hr⟩ := hmatch t
  have weighted {a b : Fin (n + 1)} (e : kuhnVertex w τ a = kuhnVertex v σ b) :
      (∑ i, (i.val : ℤ) * w i) - a.val = (∑ i, (i.val : ℤ) * v i) - b.val := by
    simpa only [weighted_sum_kuhnVertex] using
      congrArg (fun x : Fin (n + 1) → ℤ => ∑ i, (i.val : ℤ) * x i) e
  have hp' := weighted hp
  have hq' := weighted hq.symm
  have hr' := weighted hr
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

/-- The last coordinate drops by one when the chain takes the step indexed by `Fin.last n`. -/
theorem kuhnVertex_apply_last {n : ℕ} (v : Fin (n + 2) → ℤ) (σ : Equiv.Perm (Fin (n + 1)))
    (t : Fin (n + 2)) :
    kuhnVertex v σ t (Fin.last (n + 1)) =
      v (Fin.last (n + 1)) - if (σ.symm (Fin.last n)).castSucc < t then 1 else 0 := by
  have hcut : Iic (Fin.last n).castSucc = (univ : Finset (Fin (n + 1))).map Fin.castSuccEmb := by
    rw [← Fin.map_castSuccEmb_Iic, ← Fin.top_eq_last, Iic_top]
  have hprefix := sum_Iic_kuhnVertex_castSucc v σ t (Fin.last n)
  simp only [hcut, sum_map, Fin.coe_castSuccEmb] at hprefix
  have htotal := sum_kuhnVertex v σ t
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := v)] at htotal
  omega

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
    · simp [Ne.symm (Fin.castSucc_ne_last _), ← Fin.castSucc_succ]
    · simp [Pi.single_apply, ← Fin.castSucc_succ]

private theorem kuhnCellVertices_erase_base_eq_image_snoc {n : ℕ} {v : Fin (n + 1) → ℤ}
    {w : Fin (n + 2) → ℤ} {σ : Equiv.Perm (Fin n)} {τ : Equiv.Perm (Fin (n + 1))}
    (hbase : kuhnVertex w τ (0 : Fin (n + 1)).succ = Fin.snoc v 0)
    (hperm : ∀ j, τ j.succ = (σ j).castSucc) :
    (kuhnCellVertices (w, τ)).erase w =
      (kuhnCellVertices (v, σ)).image (Fin.snoc · (0 : ℤ)) := by
  ext x
  simp only [mem_erase, mem_kuhnCellVertices, mem_image]
  constructor
  · rintro ⟨hx, t, rfl⟩
    have ht : t ≠ 0 := fun h => hx (h ▸ kuhnVertex_zero w τ)
    obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero ht
    exact ⟨_, ⟨r, rfl⟩, (kuhnVertex_succ_eq_snoc hbase hperm r).symm⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    rw [← kuhnVertex_succ_eq_snoc hbase hperm]
    exact ⟨fun h => Fin.succ_ne_zero t
      (kuhnVertex_injective w τ (h.trans (kuhnVertex_zero w τ).symm)), ⟨t.succ, rfl⟩⟩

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
    Fin.snoc v 0 - (Pi.single (Fin.last n).castSucc 1 - Pi.single (Fin.last (n + 1)) 1)
  have hfirst : τ 0 = Fin.last n := by simp [τ]
  have hperm (j : Fin n) : τ j.succ = (σ j).castSucc := by simp [τ]
  have hbase : kuhnVertex w τ (0 : Fin (n + 1)).succ = Fin.snoc v 0 := by
    rw [kuhnVertex_succ, Fin.castSucc_zero, kuhnVertex_zero, hfirst, Fin.succ_last]
    exact sub_add_cancel _ _
  obtain ⟨hpos, hsum⟩ := mem_kuhnCells.1 hc
  refine ⟨(w, τ), mem_kuhnCells.2 ⟨?_, ?_⟩, kuhnCellVertices_erase_base_eq_image_snoc hbase hperm⟩
  · intro t i
    refine Fin.cases ?_ (fun j => ?_) t
    · rw [kuhnVertex_zero]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [w, Ne.symm (Fin.castSucc_ne_last _)]
      · have hj : 0 ≤ v j := by simpa using hpos 0 j
        have hlast := one_le_base_last_of_mem_kuhnCells hN hc
        simp only [w, Pi.sub_apply, Fin.snoc_castSucc, Pi.single_apply, Fin.castSucc_inj,
          Fin.castSucc_ne_last, ite_false, sub_zero]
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
      hzero _ (mem_erase.2 ⟨(kuhnVertex_injective w τ).ne hr, mem_kuhnCellVertices.2 ⟨r, rfl⟩⟩)
    obtain ⟨rfl, hfirst, hw⟩ :=
      (forall_kuhnVertex_apply_last_eq_zero_except_iff ((mem_kuhnCells.1 hc).1 _ _)).1 hface
    simpa only [kuhnVertex_zero] using exists_kuhnCells_image_snoc_eq_erase_base hc hfirst hw

end TauCeti.TopologicalCombinatorics
