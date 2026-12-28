/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Fin

import Mathlib.Order.Interval.Finset.Fin

/-!
# Counting the elements of a set of indices below a bound

For a set `S` of indices of `Fin n` and a natural number `j`, the number `#{s ∈ S | s.val < j}` of
elements of `S` with value below `j` grows with `j`: by `1` at each element of `S`, by at most
`m - j` from `j` to `m`, and by exactly `m - j` when `S` contains every index in between.

Comparing these counts compares tuples of booleans: among the boolean tuples with a given number
of `true` entries, the monotone one has the fewest `true` entries below every bound, and every
tuple doing as well is monotone.

The index `k` is also the only new one when an existential statement over the indices below `k` is
extended to those below `k + 1`.

## Main results

* `Finset.card_filter_castSucc_lt_succ`: counting the elements of `S` below `i.succ` rather than
  `i.castSucc` adds `1` exactly when `i ∈ S`.
* `Finset.card_filter_val_lt_le`: at most `j` elements of `S` have value below `j`.
* `Finset.card_filter_val_lt_of_le`: below a bound `j ≥ n`, the count is the cardinality of `S`.
* `Finset.card_filter_val_lt_add_one`: counting below `k + 1` rather than `k` adds `1` exactly when
  `k ∈ S`.
* `Finset.card_filter_val_lt_mono`: the count grows with the bound.
* `Finset.card_filter_val_lt_le_add`: from `j` to `m` the count grows by at most `m - j`.
* `Finset.card_filter_val_lt_eq_add`: it grows by exactly `m - j` when `S` contains every index
  with value from `j` to `m`.
* `Fin.exists_val_lt_add_one_iff`: some index of value below `k + 1` satisfies `p` exactly when some
  index of value below `k` does or `p k` holds.
* `Fin.card_subtype_le_of_forall_val_lt`: a property of indices that forces the value below `d`
  holds for at most `d` indices.
* `Fin.card_filter_le_val_lt`: `min n b - a` indices of `Fin n` have value in `[a, b)`.
* `Fin.card_filter_le_val_and_eq_sub`: if the indices satisfying `P` form an initial segment, then
  `#{l | P l} - a` of them have value at least `a`.
* `Fin.card_filter_val_lt_and_notMem_Ico`: when `a ≤ n`, `a - min (a - o) j` indices of `Fin n`
  lie below `a` and outside `[o, o + j)`.
* `Fin.monotone_of_card_filter_val_lt_le`: a boolean tuple with at least as many `true` entries as
  a monotone one, and at most as many below every bound, is monotone.
* `Fin.notMem_map_castLEEmb`, `Fin.card_insert_map_castLEEmb`: membership and cardinality when
  inserting a maximum cut `j : Fin n` above `t : Finset (Fin j.val)`.
* `Fin.card_filter_castSucc_lt_insert_max_eq_succ_iff`,
  `Fin.card_filter_castSucc_lt_insert_max_of_le`, and
  `Fin.card_filter_castSucc_lt_insert_max_last`: cut-set block cardinalities under inserting a
  maximum cut `j`.
* `Antitone.lt_card_filter_lt_iff`, `Antitone.lt_card_filter_le`: more than `j` terms of a
  decreasing tuple exceed `x` exactly when its term with index `j` does, and more than `j` terms are
  at least the term with index `j`.
-/

public section

open Finset

namespace Finset

/-- Counting the elements of `S` below `i.succ` adds `1` to those below `i.castSucc` when
`i ∈ S`. -/
theorem card_filter_castSucc_lt_succ {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    #{s ∈ S | s.castSucc < i.succ} =
      #{s ∈ S | s.castSucc < i.castSucc} + if i ∈ S then 1 else 0 := by
  have h : ({s ∈ S | s.castSucc < i.succ} : Finset (Fin n)) =
      {s ∈ S | s.castSucc < i.castSucc} ∪ {s ∈ S | s = i} := by
    ext s
    simp only [mem_filter, mem_union, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff,
      le_iff_lt_or_eq]
    tauto
  rw [h, card_union_of_disjoint (disjoint_filter.mpr fun s _ h h' ↦ by simp [h'] at h)]
  split_ifs with hi <;> simp [filter_eq', hi]

/-- At most `j` elements of a set of indices have value below `j`. -/
theorem card_filter_val_lt_le {n : ℕ} (S : Finset (Fin n)) (j : ℕ) : #{s ∈ S | s.val < j} ≤ j :=
  calc #{s ∈ S | s.val < j} ≤ #{s : Fin n | s.val < j} :=
        card_le_card (filter_subset_filter _ (subset_univ S))
    _ = min n j := Fin.card_filter_val_lt
    _ ≤ j := min_le_right n j

/-- Below a bound `j ≥ n`, the number of elements of `S` with value below `j` is the cardinality of
`S`. -/
@[simp]
theorem card_filter_val_lt_of_le {n : ℕ} (S : Finset (Fin n)) {j : ℕ} (hj : n ≤ j) :
    #{s ∈ S | s.val < j} = #S :=
  congrArg card (filter_true_of_mem fun s _ => s.isLt.trans_le hj)

/-- Counting the elements of `S` with value below `k + 1` rather than `k` adds `1` exactly when
`k ∈ S`. -/
theorem card_filter_val_lt_add_one {n : ℕ} (S : Finset (Fin n)) (k : Fin n) :
    #{s ∈ S | s.val < (k : ℕ) + 1} = #{s ∈ S | s.val < (k : ℕ)} + if k ∈ S then 1 else 0 := by
  have h : #{s ∈ S | s.val < (k : ℕ) + 1} = #{s ∈ S | s.castSucc < k.succ} := by
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
  have h' : #{s ∈ S | s.val < (k : ℕ)} = #{s ∈ S | s.castSucc < k.castSucc} := by
    simp only [Fin.lt_def, Fin.val_castSucc]
  rw [h, h', card_filter_castSucc_lt_succ]

/-- The number of elements of `S` with value below `j` grows with `j`. -/
theorem card_filter_val_lt_mono {n : ℕ} (S : Finset (Fin n)) :
    Monotone fun j : ℕ => #{s ∈ S | s.val < j} :=
  fun _ _ h => card_le_card fun s hs => by
    simp only [mem_filter] at hs ⊢
    exact ⟨hs.1, hs.2.trans_le h⟩

/-- From `j` to `m` the number of elements of `S` with value below the bound grows by at most
`m - j`. -/
theorem card_filter_val_lt_le_add {n : ℕ} (S : Finset (Fin n)) (j m : ℕ) :
    #{s ∈ S | s.val < m} ≤ #{s ∈ S | s.val < j} + (m - j) := by
  calc #{s ∈ S | s.val < m}
      ≤ #({s ∈ S | s.val < j} ∪ ({s : Fin n | s.val ∈ Ico j m} : Finset (Fin n))) :=
        card_le_card fun s hs => by
          rw [mem_filter] at hs
          rw [mem_union, mem_filter, mem_filter, mem_Ico]
          by_cases hsj : s.val < j
          · exact Or.inl ⟨hs.1, hsj⟩
          · exact Or.inr ⟨mem_univ s, by omega, hs.2⟩
    _ ≤ #{s ∈ S | s.val < j} + #{s : Fin n | s.val ∈ Ico j m} := card_union_le _ _
    _ ≤ #{s ∈ S | s.val < j} + (m - j) :=
        Nat.add_le_add_left ((card_le_card_of_injOn Fin.val (fun s hs => (mem_filter.1 hs).2)
          Fin.val_injective.injOn).trans (Nat.card_Ico j m).le) _

/-- When `S` contains every index with value from `j` to `m ≤ n`, the number of its elements with
value below the bound grows by exactly `m - j` from `j` to `m`. -/
theorem card_filter_val_lt_eq_add {n : ℕ} (S : Finset (Fin n)) {j m : ℕ} (hjm : j ≤ m)
    (hm : m ≤ n) (hS : ∀ s : Fin n, j ≤ s.val → s.val < m → s ∈ S) :
    #{s ∈ S | s.val < m} = #{s ∈ S | s.val < j} + (m - j) := by
  induction m, hjm using Nat.le_induction with
  | base => simp
  | succ m hjm ih =>
    have h := card_filter_val_lt_add_one S ⟨m, hm⟩
    simp only [hS ⟨m, hm⟩ hjm (Nat.lt_succ_self m), ↓reduceIte] at h
    have := ih (by omega) fun s hs hsm => hS s hs (by omega)
    omega

end Finset

namespace Fin

/-- Some index of value below `k + 1` satisfies `p` exactly when some index of value below `k` does
or `p k` holds. -/
theorem exists_val_lt_add_one_iff {n : ℕ} {p : Fin n → Prop} (k : Fin n) :
    (∃ i : Fin n, (i : ℕ) < k + 1 ∧ p i) ↔ (∃ i : Fin n, (i : ℕ) < k ∧ p i) ∨ p k := by
  simp only [Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, Fin.val_inj, exists_eq_left]

/-- If every index satisfying `P` has value below `d`, then at most `d` indices satisfy `P`. -/
theorem card_subtype_le_of_forall_val_lt {n d : ℕ} {P : Fin n → Prop}
    [Fintype {i // P i}] (h : ∀ i, P i → i.val < d) : Fintype.card {i // P i} ≤ d :=
  (Fintype.card_subtype_mono P (fun i ↦ i.val < d) h).trans
    ((Fintype.card_subtype _).trans_le (Finset.card_filter_val_lt_le univ d))

/-- The number of indices of `Fin n` with value in `[a, b)` is `min n b - a`. -/
theorem card_filter_le_val_lt (n a b : ℕ) :
    #{l : Fin n | a ≤ (l : ℕ) ∧ (l : ℕ) < b} = min n b - a := by
  have h : ({l : Fin n | a ≤ (l : ℕ) ∧ (l : ℕ) < b} : Finset (Fin n)).map valEmbedding =
      Ico a (min n b) := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, valEmbedding_apply, mem_Ico, lt_min_iff]
    exact ⟨fun ⟨l, hl, h⟩ ↦ h ▸ ⟨hl.1, l.isLt, hl.2⟩, fun h ↦ ⟨⟨x, h.2.1⟩, ⟨h.1, h.2.2⟩, rfl⟩⟩
  rw [← card_map, h, Nat.card_Ico]

/-- If the indices of `Fin n` satisfying `P` form an initial segment, then all but `a` of them, or
none, have value at least `a`. -/
theorem card_filter_le_val_and_eq_sub {n : ℕ} {P : Fin n → Prop} [DecidablePred P]
    (hP : ∀ i j, i ≤ j → P j → P i) (a : ℕ) :
    #{l : Fin n | a ≤ (l : ℕ) ∧ P l} = #{l : Fin n | P l} - a := by
  have hsplit := card_filter_add_card_filter_not (s := {l : Fin n | P l}) (fun l ↦ a ≤ (l : ℕ))
  simp only [filter_filter, not_le, and_comm (a := P _)] at hsplit
  have hle : #{l : Fin n | (l : ℕ) < a ∧ P l} ≤ a := by
    simpa only [filter_filter, and_comm] using card_filter_val_lt_le {l : Fin n | P l} a
  by_cases h : ∃ j : Fin n, a ≤ (j : ℕ) ∧ P j
  · -- All indices below `a` satisfy `P`.
    obtain ⟨j, haj, hj⟩ := h
    have : #{l : Fin n | (l : ℕ) < a ∧ P l} = a := by
      rw [filter_congr fun l _ ↦ and_iff_left_of_imp fun hl ↦ hP l j (by omega) hj,
        card_filter_val_lt, min_eq_right (haj.trans j.isLt.le)]
    omega
  · have : #{l : Fin n | a ≤ (l : ℕ) ∧ P l} = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun j _ hj ↦ h ⟨j, hj⟩)
    omega

/-- The number of `l < a` in `Fin n` outside the interval `[o, o + j)`, for `a ≤ n`, is
`a - min (a - o) j`. -/
theorem card_filter_val_lt_and_notMem_Ico {n a : ℕ} (o j : ℕ) (ha : a ≤ n) :
    #{l : Fin n | (l : ℕ) < a ∧ ¬(o ≤ (l : ℕ) ∧ (l : ℕ) < o + j)} = a - min (a - o) j := by
  have h : ({l : Fin n | (l : ℕ) < a ∧ ¬(o ≤ (l : ℕ) ∧ (l : ℕ) < o + j)} :
      Finset (Fin n)).map Fin.valEmbedding = range a \ Ico o (o + j) := by
    ext m
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_sdiff,
      mem_range, mem_Ico]
    exact ⟨fun ⟨_, hl, h⟩ ↦ h ▸ hl, fun h ↦ ⟨⟨m, by omega⟩, h, rfl⟩⟩
  rw [← card_map, h, card_sdiff, range_eq_Ico, Ico_inter_Ico, Nat.card_Ico, Nat.card_Ico]
  omega

/-- A tuple `y` of booleans is monotone if it has at least as many `true` entries as a monotone
tuple `z` and, below every bound `j`, at most as many: among the tuples with a given number of
`true` entries, the monotone one has the fewest below every bound. -/
theorem monotone_of_card_filter_val_lt_le {n : ℕ} {y z : Fin n → Bool} (hz : Monotone z)
    (h : ∀ j : ℕ, #{s ∈ ({k | y k = true} : Finset (Fin n)) | s.val < j} ≤
      #{s ∈ ({k | z k = true} : Finset (Fin n)) | s.val < j})
    (hn : #({k | z k = true} : Finset (Fin n)) ≤ #({k | y k = true} : Finset (Fin n))) :
    Monotone y := by
  have hstep (x : Fin n → Bool) (k : Fin n) :
      #{s ∈ ({l | x l = true} : Finset (Fin n)) | s.val < (k : ℕ) + 1} =
        #{s ∈ ({l | x l = true} : Finset (Fin n)) | s.val < (k : ℕ)} + (x k).toNat := by
    rw [card_filter_val_lt_add_one]
    cases hk : x k <;> simp [hk]
  intro a b hab
  refine Bool.le_iff_imp.2 fun ha => ?_
  by_contra hb
  rw [Bool.not_eq_true] at hb
  have hab' : a < b := lt_of_le_of_ne hab (by rintro rfl; simp [ha] at hb)
  cases hzb : z b
  · -- `z` has no `true` entry up to `b`, while `y` has one at `a`.
    have hz0 : #{s ∈ ({k | z k = true} : Finset (Fin n)) | s.val < (b : ℕ) + 1} = 0 :=
      card_eq_zero.2 <| filter_eq_empty_iff.2 fun l hl hlb => by
        have hlb' : l ≤ b := Fin.le_iff_val_le_val.2 (by omega)
        have := Bool.le_iff_imp.1 (hz hlb') (mem_filter.1 hl).2
        simp [hzb] at this
    have hya := hstep y a
    have hab1 : (a : ℕ) + 1 ≤ b + 1 := by omega
    have hmono : _ ≤ _ := card_filter_val_lt_mono {k | y k = true} hab1
    have := h ((b : ℕ) + 1)
    simp only [ha, Bool.toNat_true] at hya hmono
    omega
  · -- `z` is `true` from `b` on, while `y` is `false` at `b`.
    have hzn := card_filter_val_lt_eq_add {k | z k = true} (le_of_lt b.isLt) le_rfl
      fun l hl _ =>
        mem_filter.2 ⟨mem_univ l, Bool.le_iff_imp.1 (hz (Fin.le_iff_val_le_val.2 hl)) hzb⟩
    have hyn := card_filter_val_lt_le_add {k | y k = true} ((b : ℕ) + 1) n
    have hyb := hstep y b
    have := h (b : ℕ)
    rw [card_filter_val_lt_of_le _ le_rfl] at hzn hyn
    simp only [hb, Bool.toNat_false] at hyb
    omega

/-- An index `j : Fin n` does not lie in the image of any `t : Finset (Fin j.val)` under
`Fin.castLEEmb j.isLt.le`. -/
theorem notMem_map_castLEEmb {n : ℕ} (j : Fin n) (t : Finset (Fin j.val)) :
    j ∉ t.map (Fin.castLEEmb j.isLt.le) := by
  intro h
  obtain ⟨y, _, hy⟩ := Finset.mem_map.mp h
  exact absurd (congrArg Fin.val hy) (Nat.ne_of_lt y.isLt)

/-- Inserting `j : Fin n` into `t.map (Fin.castLEEmb j.isLt.le)` increases the cardinality of `t`
by `1`. -/
@[simp]
theorem card_insert_map_castLEEmb {n : ℕ} (j : Fin n) (t : Finset (Fin j.val)) :
    (insert j (t.map (Fin.castLEEmb j.isLt.le))).card = t.card + 1 := by
  rw [Finset.card_insert_of_notMem (j.notMem_map_castLEEmb t), Finset.card_map]

/-- For `s := insert j (t.map (Fin.castLEEmb j.isLt.le))`, an index `i : Fin (n + 1)` has all
`t.card + 1` cuts of `s` strictly below it if and only if `j.castSucc < i`. -/
theorem card_filter_castSucc_lt_insert_max_eq_succ_iff {n : ℕ} (j : Fin n)
    (t : Finset (Fin j.val)) (i : Fin (n + 1)) :
    ((insert j (t.map (Fin.castLEEmb j.isLt.le))).filter (·.castSucc < i)).card = t.card + 1 ↔
      j.castSucc < i := by
  set s : Finset (Fin n) := insert j (t.map (Fin.castLEEmb j.isLt.le))
  refine ⟨fun hi ↦ ?_, fun hgt ↦ ?_⟩
  · by_contra h
    have hj : j ∉ s.filter (·.castSucc < i) := fun hm ↦ h (Finset.mem_filter.mp hm).2
    have hsub : s.filter (·.castSucc < i) ⊆ s.erase j :=
      fun x hx ↦ Finset.mem_erase.mpr ⟨fun hxj ↦ hj (hxj ▸ hx), (Finset.mem_filter.mp hx).1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.erase_insert (j.notMem_map_castLEEmb t), Finset.card_map] at hle
    omega
  · have hall : s.filter (·.castSucc < i) = s := Finset.filter_true_of_mem fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hgt
      · obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx'
        exact lt_trans (Fin.lt_def.mpr (by simp)) hgt
    rw [hall, j.card_insert_map_castLEEmb]

/-- For `s := insert j (t.map (Fin.castLEEmb j.isLt.le))` and any block index `a ≤ t.card`, the
`a`-th cut-set block `{i : Fin (n + 1) // (s.filter (·.castSucc < i)).card = a}` has the same
cardinality as the `a`-th cut-set block of `t` in `Fin (j.val + 1)`. -/
@[simp]
theorem card_filter_castSucc_lt_insert_max_of_le {n : ℕ} (j : Fin n) (t : Finset (Fin j.val))
    {a : ℕ} (ha : a ≤ t.card) :
    Fintype.card {i : Fin (n + 1) //
        ((insert j (t.map (Fin.castLEEmb j.isLt.le))).filter (·.castSucc < i)).card = a} =
      Fintype.card {i : Fin (j.val + 1) // (t.filter (·.castSucc < i)).card = a} := by
  set s : Finset (Fin n) := insert j (t.map (Fin.castLEEmb j.isLt.le))
  have hcount_le (i : Fin (j.val + 1)) :
      (s.filter (·.castSucc < Fin.castLE (Nat.succ_le_succ j.isLt.le) i)).card =
        (t.filter (·.castSucc < i)).card := by
    rw [← Finset.card_map (Fin.castLEEmb j.isLt.le)]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_map, Fin.castLEEmb_apply, s]
    have hlt_iff (y : Fin j.val) :
        (Fin.castLE j.isLt.le y).castSucc < Fin.castLE (Nat.succ_le_succ j.isLt.le) i ↔
          y.castSucc < i := by
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_castLE]
    refine ⟨fun ⟨hx, hxi⟩ ↦ hx.elim (fun h ↦ ?_) (fun ⟨y, hyt, hyx⟩ ↦
        ⟨y, ⟨hyt, (hlt_iff y).mp (hyx ▸ hxi)⟩, hyx⟩),
      fun ⟨y, ⟨hyt, hyi⟩, hyx⟩ ↦ ⟨Or.inr ⟨y, hyt, hyx⟩, hyx ▸ (hlt_iff y).mpr hyi⟩⟩
    have hlt : j.val < i.val := by
      simpa only [Fin.lt_def, Fin.val_castSucc, Fin.val_castLE] using h ▸ hxi
    exact absurd hlt (not_lt_of_ge (Nat.le_of_lt_succ i.isLt))
  have hlt_of_le (i : Fin (n + 1)) (hi : (s.filter (·.castSucc < i)).card = a) :
      i.val < j.val + 1 := by
    by_contra h
    have hgt : j.castSucc < i := Fin.lt_def.mpr (by dsimp; omega)
    have hsucc : (s.filter (·.castSucc < i)).card = t.card + 1 :=
      (j.card_filter_castSucc_lt_insert_max_eq_succ_iff t i).mpr hgt
    omega
  symm
  refine Fintype.card_congr
    { toFun := fun ⟨i, hi⟩ ↦ ⟨Fin.castLE (Nat.succ_le_succ j.isLt.le) i,
        (hcount_le i).trans hi⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨⟨i.val, hlt_of_le i hi⟩,
        (hcount_le ⟨i.val, hlt_of_le i hi⟩).symm.trans (by
          have : Fin.castLE (Nat.succ_le_succ j.isLt.le) ⟨i.val, hlt_of_le i hi⟩ = i :=
            Fin.ext (by simp)
          exact this.symm ▸ hi)⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext (by simp))
      right_inv := fun _ ↦ Subtype.ext (Fin.ext (by simp)) }

/-- For `s := insert j (t.map (Fin.castLEEmb j.isLt.le))`, the last cut-set block
`{i : Fin (n + 1) // (s.filter (·.castSucc < i)).card = t.card + 1}` consists of the indices
strictly above `j`, and thus has cardinality `n - j.val`. -/
@[simp]
theorem card_filter_castSucc_lt_insert_max_last {n : ℕ} (j : Fin n) (t : Finset (Fin j.val)) :
    Fintype.card {i : Fin (n + 1) //
        ((insert j (t.map (Fin.castLEEmb j.isLt.le))).filter (·.castSucc < i)).card =
          t.card + 1} =
      n - j.val := by
  calc Fintype.card {i : Fin (n + 1) //
          ((insert j (t.map (Fin.castLEEmb j.isLt.le))).filter (·.castSucc < i)).card =
            t.card + 1}
      = Fintype.card {i : Fin (n + 1) // j.castSucc < i} :=
        Fintype.card_congr (Equiv.subtypeEquivRight
          (j.card_filter_castSucc_lt_insert_max_eq_succ_iff t))
    _ = (Finset.Ioi j.castSucc).card := by
        rw [Fintype.card_subtype]
        congr 1; ext i; simp
    _ = n - j.val := by
        rw [Fin.card_Ioi]
        simp

end Fin

namespace Fin

/-- The full set of cuts before a position in `Fin (n + 1)` has cardinality its index. -/
@[simp]
theorem card_filter_castSucc_lt {n : ℕ} (i : Fin (n + 1)) :
    ((Finset.univ : Finset (Fin n)).filter (·.castSucc < i)).card = i.val :=
  card_filter_val_lt.trans (min_eq_right (Nat.le_of_lt_succ i.isLt))

end Fin

/-- More than `j` terms of a decreasing tuple exceed `x` exactly when the term with index `j`
does. -/
theorem Antitone.lt_card_filter_lt_iff {n : ℕ} {α : Type*} [Preorder α] [DecidableLT α]
    {f : Fin n → α} (hf : Antitone f) (j : Fin n) {x : α} : (j : ℕ) < #{i | x < f i} ↔ x < f j := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra hle
    have hsub : ({i | x < f i} : Finset (Fin n)) ⊆ Iio j := fun i hi ↦
      mem_Iio.2 (lt_of_not_ge fun hji ↦ hle ((mem_filter_univ i).1 hi |>.trans_le (hf hji)))
    exact absurd (card_le_card hsub) (by simpa using h)
  · have hsub : Iic j ⊆ ({i | x < f i} : Finset (Fin n)) := fun i hi ↦
      (mem_filter_univ _).2 (h.trans_le (hf (mem_Iic.1 hi)))
    exact Nat.lt_of_succ_le (by simpa using card_le_card hsub)

/-- More than `j` terms of a decreasing tuple are at least its term with index `j`. -/
theorem Antitone.lt_card_filter_le {n : ℕ} {α : Type*} [Preorder α] [DecidableLE α]
    {f : Fin n → α} (hf : Antitone f) (j : Fin n) : (j : ℕ) < #{i | f j ≤ f i} := by
  have hsub : Iic j ⊆ ({i | f j ≤ f i} : Finset (Fin n)) := fun i hi ↦
    (mem_filter_univ _).2 (hf (mem_Iic.1 hi))
  exact Nat.lt_of_succ_le (by simpa using card_le_card hsub)
