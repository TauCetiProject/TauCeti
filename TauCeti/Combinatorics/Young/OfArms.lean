/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Combinatorics.Young.FrobeniusCoordinates

/-!
# The symmetric Young diagram with given diagonal arms

A symmetric Young diagram is determined by the arm lengths of its diagonal cells, a finite set
`T` of naturals: its Frobenius coordinates are `(T | T)`. The symmetric diagram
`YoungDiagram.ofArms T` with Frobenius coordinates `(T | T)` has the cell `(i, j)` exactly when
`min i j < #{t ∈ T | |i - j| ≤ t}`, and its diagonal hook with arm `t` has `2t + 1` cells.

## Main definitions

* `YoungDiagram.ofArms T`: the symmetric Young diagram with Frobenius coordinates `(T | T)`.

## Main results

* `YoungDiagram.mem_ofArms`, `YoungDiagram.transpose_ofArms`: the cells of `ofArms T`, and its
  symmetry.
* `YoungDiagram.ofArms_injective`, `YoungDiagram.exists_ofArms_eq`: `T ↦ ofArms T` is a bijection
  onto the symmetric Young diagrams.
* `YoungDiagram.card_ofArms`: `ofArms T` has `∑_{t ∈ T} (2t + 1)` cells.
* `YoungDiagram.frobeniusCoordinates_ofArms`, `YoungDiagram.durfeeSize_ofArms`: the Frobenius
  coordinates of `ofArms T` are `(t, t)` for `t ∈ T` in decreasing order, and its Durfee size is
  `#T`.
* `YoungDiagram.ofArms_toFinset_map_fst_frobeniusCoordinates`: a symmetric diagram is `ofArms` of
  the set of its arm coordinates.

The construction is adapted from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>),
file `COMB/Partitions/SelfConjugate.lean`.
-/

public section

open Finset

namespace YoungDiagram

/-! ### The symmetric diagram with given arms -/

/-- The number of elements of the finite set `T` of naturals that are at least `e`. -/
private def armCount (T : Finset ℕ) (e : ℕ) : ℕ :=
  #{t ∈ T | e ≤ t}

/-- Lowering the threshold from `y` to `x` increases `armCount` by at most `y - x`. -/
private theorem armCount_le_add (T : Finset ℕ) (x y : ℕ) :
    armCount T x ≤ armCount T y + (y - x) := by
  rw [armCount, armCount, ← Nat.card_Ico]
  calc #{t ∈ T | x ≤ t} ≤ #({t ∈ T | y ≤ t} ∪ Ico x y) := card_le_card fun t ht ↦ by
        obtain ⟨htT, hxt⟩ := mem_filter.mp ht
        rw [mem_union, mem_filter, mem_Ico]
        by_cases hyt : y ≤ t
        exacts [Or.inl ⟨htT, hyt⟩, Or.inr ⟨hxt, by omega⟩]
    _ ≤ _ := card_union_le _ _

/-- If every element of `T` is below `e`, then `armCount T e = 0`. -/
private theorem armCount_eq_zero {T : Finset ℕ} {e : ℕ} (h : ∀ t ∈ T, t < e) :
    armCount T e = 0 := by
  rw [armCount, card_eq_zero, filter_eq_empty_iff]
  exact fun t ht ↦ Nat.not_le.mpr (h t ht)

/-- `armCount T e = armCount T (e + 1) + [e ∈ T]`. -/
private theorem armCount_eq_armCount_succ_add (T : Finset ℕ) (e : ℕ) :
    armCount T e = armCount T (e + 1) + if e ∈ T then 1 else 0 := by
  have h : {t ∈ T | e ≤ t} = {t ∈ T | e + 1 ≤ t} ∪ {t ∈ T | t = e} := by
    ext t
    simp only [mem_filter, mem_union, ← and_or_left]
    exact and_congr_right fun _ ↦ by omega
  rw [armCount, armCount, h, card_union_of_disjoint (disjoint_filter.mpr fun _ _ _ ↦ by omega),
    filter_eq', apply_ite card, card_singleton, card_empty]

/-- The symmetric Young diagram with Frobenius coordinates `(T | T)`: its diagonal hooks have arm
and leg lengths the elements of `T`. A cell `(i, j)` belongs to it when
`min i j < #{t ∈ T | |i - j| ≤ t}`. -/
def ofArms (T : Finset ℕ) : YoungDiagram where
  cells := {c ∈ range (#T + T.sup id + 1) ×ˢ range (#T + T.sup id + 1) |
    min c.1 c.2 < armCount T (max c.1 c.2 - min c.1 c.2)}
  isLowerSet a b hba ha := by
    rw [mem_coe, mem_filter, mem_product, mem_range, mem_range] at ha ⊢
    obtain ⟨hb1, hb2⟩ := Prod.mk_le_mk.mp hba
    have := armCount_le_add T (max a.1 a.2 - min a.1 a.2) (max b.1 b.2 - min b.1 b.2)
    omega

private theorem mem_ofArms_iff {T : Finset ℕ} {c : ℕ × ℕ} :
    c ∈ ofArms T ↔ min c.1 c.2 < armCount T (max c.1 c.2 - min c.1 c.2) := by
  rw [← mem_cells]
  simp only [ofArms, mem_filter, mem_product, mem_range]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  have h1 : armCount T (max c.1 c.2 - min c.1 c.2) ≤ #T := card_filter_le _ _
  obtain ⟨t, ht, hdt⟩ : ∃ t ∈ T, max c.1 c.2 - min c.1 c.2 ≤ t := by
    by_contra hne
    simp only [not_exists, not_and, not_le] at hne
    rw [armCount_eq_zero hne] at h
    omega
  have := le_sup (f := id) ht
  rw [id] at this
  omega

/-- A cell `(i, j)` lies in the symmetric diagram with Frobenius coordinates `(T | T)` exactly
when `min i j` is less than the number of elements of `T` that are at least `|i - j|`. -/
theorem mem_ofArms {T : Finset ℕ} {c : ℕ × ℕ} :
    c ∈ ofArms T ↔ min c.1 c.2 < #{t ∈ T | max c.1 c.2 - min c.1 c.2 ≤ t} :=
  mem_ofArms_iff

/-- The diagram `ofArms T` is symmetric. -/
@[simp]
theorem transpose_ofArms (T : Finset ℕ) : (ofArms T).transpose = ofArms T :=
  SetLike.ext fun c ↦ by
    rw [mem_transpose, mem_ofArms_iff, mem_ofArms_iff, Prod.fst_swap, Prod.snd_swap, min_comm,
      max_comm]

private theorem mem_ofArms_add {T : Finset ℕ} {i e : ℕ} :
    (i, i + e) ∈ ofArms T ↔ i < armCount T e := by
  rw [mem_ofArms_iff, show min i (i + e) = i by omega, show max i (i + e) - i = e by omega]

/-- The map `T ↦ ofArms T` is injective. -/
theorem ofArms_injective : Function.Injective ofArms := by
  intro T T' h
  have hc (e : ℕ) : armCount T e = armCount T' e :=
    eq_of_forall_lt_iff fun i ↦ by rw [← mem_ofArms_add, ← mem_ofArms_add, h]
  ext t
  have h1 := armCount_eq_armCount_succ_add T t
  have h2 := armCount_eq_armCount_succ_add T' t
  rw [hc, hc] at h1
  split_ifs at h1 h2 <;> simp_all

/-- The symmetric diagram with no diagonal arms is empty. -/
@[simp]
theorem ofArms_empty : ofArms ∅ = ⊥ :=
  SetLike.ext fun c ↦ by
    rw [mem_ofArms_iff, armCount_eq_zero fun _ h ↦ absurd h (notMem_empty _)]
    simp [notMem_bot]

/-- Two symmetric diagrams `ofArms T` and `ofArms T'` are equal exactly when `T = T'`. -/
@[simp]
theorem ofArms_inj {T T' : Finset ℕ} : ofArms T = ofArms T' ↔ T = T' :=
  ofArms_injective.eq_iff

/-! ### Every symmetric diagram is `ofArms T` -/

/-- The set of arm coordinates of `μ` is the image of the diagonal indices under the arm
length. -/
private theorem toFinset_map_fst_frobeniusCoordinates (μ : YoungDiagram) :
    (μ.frobeniusCoordinates.map Prod.fst).toFinset =
      (range μ.durfeeSize).image fun k ↦ armLength μ (k, k) := by
  ext t
  simp [mem_frobeniusCoordinates]

/-- The diagonal arm lengths at least `e` correspond to the diagonal cells with arm length at
least `e`, since the arm lengths strictly decrease down the diagonal. -/
private theorem card_filter_image_armLength (μ : YoungDiagram) (e : ℕ) :
    #{t ∈ (range μ.durfeeSize).image (fun k ↦ armLength μ (k, k)) | e ≤ t} =
      #{k ∈ range μ.durfeeSize | e ≤ armLength μ (k, k)} := by
  rw [filter_image, card_image_of_injOn]
  apply μ.strictAntiOn_armLength_diag.injOn.mono
  intro k hk
  exact mem_range.mp (mem_filter.mp hk).1

/-- The diagonal cells with arm length at least `e` are those above a cutoff, since the arm
lengths decrease down the diagonal. -/
private theorem lt_card_filter_armLength_iff (μ : YoungDiagram) {i e : ℕ} :
    i < #{k ∈ range μ.durfeeSize | e ≤ armLength μ (k, k)} ↔
      i < μ.durfeeSize ∧ e ≤ armLength μ (i, i) := by
  constructor
  · intro h
    by_contra hne
    have hsub : {k ∈ range μ.durfeeSize | e ≤ armLength μ (k, k)} ⊆ range i := by
      intro k hk
      rw [mem_filter, mem_range] at hk
      rw [mem_range]
      by_contra hki
      exact hne ⟨by omega, hk.2.trans (μ.strictAntiOn_armLength_diag.antitoneOn
        (Set.mem_Iio.mpr (by omega)) hk.1 (by omega))⟩
    have := card_le_card hsub
    rw [card_range] at this
    omega
  · rintro ⟨hi, he⟩
    have hsub : range (i + 1) ⊆ {k ∈ range μ.durfeeSize | e ≤ armLength μ (k, k)} := by
      intro k hk
      rw [mem_range] at hk
      rw [mem_filter, mem_range]
      exact ⟨by omega, he.trans (μ.strictAntiOn_armLength_diag.antitoneOn
        (Set.mem_Iio.mpr (by omega)) hi (by omega))⟩
    have := card_le_card hsub
    rw [card_range] at this
    omega

/-- A symmetric Young diagram is the symmetric diagram whose diagonal arms are its arm
coordinates. -/
theorem ofArms_toFinset_map_fst_frobeniusCoordinates {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    ofArms (μ.frobeniusCoordinates.map Prod.fst).toFinset = μ := by
  have key (i e : ℕ) :
      (i, i + e) ∈ ofArms (μ.frobeniusCoordinates.map Prod.fst).toFinset ↔ (i, i + e) ∈ μ := by
    rw [toFinset_map_fst_frobeniusCoordinates, mem_ofArms_add, armCount,
      card_filter_image_armLength, lt_card_filter_armLength_iff,
      μ.mk_mem_iff_of_le (Nat.le_add_right i e)]
    exact and_congr_right fun _ ↦ by omega
  refine SetLike.ext fun ⟨i, j⟩ ↦ ?_
  rcases le_total i j with h | h
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    exact key i e
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    -- Both diagrams are symmetric: reflect the cell above the diagonal.
    rw [← transpose_ofArms, mem_transpose, Prod.swap_prod_mk, key]
    conv_rhs => rw [← hμ]
    rw [mem_transpose, Prod.swap_prod_mk]

/-- Every symmetric Young diagram is `ofArms T` for some finite set `T` of naturals. -/
theorem exists_ofArms_eq (μ : YoungDiagram) (hμ : μ.transpose = μ) : ∃ T, ofArms T = μ :=
  ⟨_, ofArms_toFinset_map_fst_frobeniusCoordinates hμ⟩

/-! ### The Frobenius coordinates of `ofArms T` -/

/-- The arm coordinates of `ofArms T` are the elements of `T`. Not `@[simp]`: the simp lemma
`frobeniusCoordinates_ofArms` already rewrites its left-hand side. -/
theorem toFinset_map_fst_frobeniusCoordinates_ofArms (T : Finset ℕ) :
    ((ofArms T).frobeniusCoordinates.map Prod.fst).toFinset = T :=
  ofArms_injective (ofArms_toFinset_map_fst_frobeniusCoordinates (transpose_ofArms T))

/-- The Durfee size of `ofArms T` is the number of elements of `T`. -/
@[simp]
theorem durfeeSize_ofArms (T : Finset ℕ) : (ofArms T).durfeeSize = #T := by
  conv_rhs => rw [← toFinset_map_fst_frobeniusCoordinates_ofArms T]
  rw [List.toFinset_card_of_nodup (sortedGT_map_fst_frobeniusCoordinates _).nodup,
    List.length_map, length_frobeniusCoordinates]

/-- In the symmetric diagram `ofArms T`, the leg of a diagonal cell is as long as its arm. -/
private theorem legLength_ofArms_diag (T : Finset ℕ) (k : ℕ) :
    legLength (ofArms T) (k, k) = armLength (ofArms T) (k, k) := by
  have h := legLength_transpose (μ := ofArms T) (c := (k, k))
  rwa [transpose_ofArms, Prod.swap_prod_mk] at h

/-- The Frobenius coordinates of `ofArms T` are the pairs `(t, t)` for `t ∈ T`, in decreasing
order. -/
@[simp]
theorem frobeniusCoordinates_ofArms (T : Finset ℕ) :
    (ofArms T).frobeniusCoordinates = (T.sort (· ≥ ·)).map fun t ↦ (t, t) := by
  have hfst : (ofArms T).frobeniusCoordinates.map Prod.fst = T.sort (· ≥ ·) :=
    (sortedGT_map_fst_frobeniusCoordinates _).eq_of_mem_iff (sortedGT_sort T) fun t ↦ by
      rw [← List.mem_toFinset, toFinset_map_fst_frobeniusCoordinates_ofArms, mem_sort]
  rw [← hfst, List.map_map]
  conv_lhs => rw [← List.map_id (ofArms T).frobeniusCoordinates]
  refine List.map_congr_left fun p hp ↦ ?_
  obtain ⟨k, -, rfl⟩ := (mem_frobeniusCoordinates _).mp hp
  simp [legLength_ofArms_diag]

/-- The number of cells of `ofArms T` is `∑_{t ∈ T} (2t + 1)`. -/
@[simp]
theorem card_ofArms (T : Finset ℕ) : (ofArms T).card = ∑ t ∈ T, (2 * t + 1) := by
  conv_rhs => rw [← toFinset_map_fst_frobeniusCoordinates_ofArms T,
    toFinset_map_fst_frobeniusCoordinates]
  rw [sum_image (by simpa only [coe_range] using
    (ofArms T).strictAntiOn_armLength_diag.injOn), card_eq_sum_hookLength_diag]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [hookLength_def, legLength_ofArms_diag]
  ring

end YoungDiagram
