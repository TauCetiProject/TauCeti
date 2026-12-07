/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card

import Mathlib.Order.Interval.Finset.Fin

/-!
# Cut-set block cardinalities on `Fin (n + 1)`

When a finite set of cuts `s ⊆ Fin n` is built by inserting a new maximum cut `j : Fin n` above a
set `t ⊆ Fin j.val`, the blocks `{i : Fin (n + 1) // (s.filter (·.castSucc < i)).card = a}` for
`a ≤ t.card` have the same cardinalities as the corresponding blocks of `t` in `Fin (j.val + 1)`,
while the final block `a = t.card + 1` consists of the `n - j.val` indices strictly above `j`.

## Main results

* `Fin.notMem_map_castLEEmb`, `Fin.card_insert_map_castLEEmb`: membership and cardinality when
  inserting a maximum cut `j : Fin n` above `t : Finset (Fin j.val)`.
* `Fin.card_filter_castSucc_lt_insert_max_eq_succ_iff`,
  `Fin.card_filter_castSucc_lt_insert_max_of_le`, and
  `Fin.card_filter_castSucc_lt_insert_max_last`: cut-set block cardinalities under inserting a
  maximum cut `j`.
-/

public section

namespace Fin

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
  -- For `i ≤ j`, `j.castSucc` is not `< i`, so `s` and `t` have the same cuts below `i`.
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
  -- For `i > j`, `card_filter_castSucc_lt_insert_max_eq_succ_iff` gives `t.card + 1`,
  -- contradicting `ha`.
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
