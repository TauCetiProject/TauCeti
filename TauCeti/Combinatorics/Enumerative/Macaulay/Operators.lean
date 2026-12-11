/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.Macaulay.Expansion
public import Mathlib.Order.GaloisConnection.Defs
import TauCeti.Data.Nat.Choose.Lex

/-!
# Arithmetic of the Macaulay operators

For a degree `d ≥ 1`, the Macaulay expansion of `a` is the list `macaulayCoeffs d a` of top
entries `m_d > m_{d-1} > ... > m_δ` with `a = ∑ C(m_j, j)`. This file compares expansions and
proves the order properties of the operators `a^⟨d⟩ = macaulayUpper d a` and
`a_⟨d⟩ = macaulayLower d a`, and of a third operator `a^+ = macaulayRaise d a`, which raises
every top entry by one and keeps every bottom entry.

## Main definitions

* `Nat.macaulayRaise d a`: the sum `∑ C(m_j + 1, j)` over the expansion of `a` in degree `d`.

## Main statements

* `Nat.macaulayCoeffs_lt_macaulayCoeffs_iff`: `a < b` exactly when the expansion of `a` is
  lexicographically smaller than the expansion of `b`;
  `Nat.rightpad_macaulayCoeffs_lt_rightpad_macaulayCoeffs_iff` is the same comparison with the
  expansions padded with zeros to length `d`.
* `Nat.macaulayUpper_strictMono`, `Nat.macaulayLower_monotone`,
  `Nat.monotone_sub_macaulayLower`: the operators `a ↦ a^⟨d⟩`, `a ↦ a_⟨d⟩` and
  `a ↦ a - a_⟨d⟩` are monotone, the first one strictly.
* `Nat.sub_macaulayLower_eq_sum`: `a - a_⟨d⟩ = ∑ C(m_j - 1, j - 1)`.
* `Nat.macaulayLower_sub_one`: `(a - 1)_⟨d⟩ = a_⟨d⟩ - 1` when the last entry of the expansion
  of `a` is larger than its bottom entry.
* `Nat.gc_macaulayRaise_macaulayLower`: `a^+ ≤ r` exactly when `a ≤ r_⟨d⟩`.
* `Nat.macaulayRaise_succ`: `a^+ = a + (a - a_⟨d+1⟩)^+` in degree `d + 1 ≥ 2`, the second
  operator taken in degree `d`, and its consequence `Nat.le_macaulayLower_add`.

## References

The comparison of expansions and the monotonicity of the operators are Lemma 2.1 of
C. Blancafort, *Hilbert functions of graded algebras over Artinian rings*,
arXiv:math/9504203v1 (1995). The operator `a^+` is the operator `(n_d)^+` of §2 there.
-/

public section

namespace Nat

/-- The raising operator `a^+` in degree `d` raises the top entry of every binomial term of the
Macaulay expansion of `a` by one and keeps the bottom entry. Its value is zero on zero and, by
convention, in degree zero. -/
def macaulayRaise (d a : ℕ) : ℕ :=
  ((macaulayCoeffs d a).mapIdx fun k m => (m + 1).choose (d - k)).sum

/-- The raising operator can be evaluated on any admissible expansion. -/
theorem IsMacaulayExpansion.macaulayRaise_eq {d a : ℕ} {s : List ℕ}
    (h : IsMacaulayExpansion d a s) :
    macaulayRaise d a = (s.mapIdx fun k m => (m + 1).choose (d - k)).sum := by
  rw [macaulayRaise, ← h.eq_macaulayCoeffs]

@[simp] theorem macaulayRaise_zero_degree (a : ℕ) : macaulayRaise 0 a = 0 := by
  simp [macaulayRaise]

@[simp] theorem macaulayRaise_zero (d : ℕ) : macaulayRaise d 0 = 0 := by
  simp [macaulayRaise]

/-- The raising operator on one binomial term raises its top entry by one. -/
@[simp] theorem macaulayRaise_choose {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) :
    macaulayRaise d (m.choose d) = (m + 1).choose d := by
  simp [macaulayRaise, macaulayCoeffs_choose hd hm]

/-! ### Splitting off the leading term -/

/-- A number below a binomial coefficient of bottom entry `d` has its greedy expansion in
degree `d`, also when `d = 0`. -/
private theorem isMacaulayExpansion_macaulayCoeffs_of_lt {d m a : ℕ} (ha : a < m.choose d) :
    IsMacaulayExpansion d a (macaulayCoeffs d a) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : a = 0 := by simpa using ha
    simp
  · exact isMacaulayExpansion_macaulayCoeffs hd a

/-- If `d + 1 ≤ m` and `a < m.choose d`, the expansion of `m.choose (d + 1) + a` in degree
`d + 1` is `m` followed by the expansion of `a` in degree `d`. -/
theorem isMacaulayExpansion_choose_add {d m a : ℕ} (hm : d + 1 ≤ m) (ha : a < m.choose d) :
    IsMacaulayExpansion (d + 1) (m.choose (d + 1) + a) (m :: macaulayCoeffs d a) := by
  have hs := isMacaulayExpansion_macaulayCoeffs_of_lt ha
  refine .cons hm hs fun x hx => lt_of_not_ge fun hxm => ?_
  have := Nat.choose_le_choose d hxm
  have := hs.choose_le hx
  omega

/-- If `d + 1 ≤ m` and `a < m.choose d`, then the greedy coefficients of
`m.choose (d + 1) + a` in degree `d + 1` are `m` followed by those of `a` in degree `d`. -/
theorem macaulayCoeffs_choose_add {d m a : ℕ} (hm : d + 1 ≤ m) (ha : a < m.choose d) :
    macaulayCoeffs (d + 1) (m.choose (d + 1) + a) = m :: macaulayCoeffs d a :=
  (isMacaulayExpansion_choose_add hm ha).eq_macaulayCoeffs.symm

/-- In degree `d + 1`, a nonzero number is `m.choose (d + 1) + b` with `d + 1 ≤ m` and
`b < m.choose d`. -/
theorem exists_eq_choose_add {d a : ℕ} (ha : a ≠ 0) :
    ∃ m b, d + 1 ≤ m ∧ b < m.choose d ∧ a = m.choose (d + 1) + b := by
  have hs := isMacaulayExpansion_macaulayCoeffs (show 0 < d + 1 by omega) a
  obtain ⟨m, s, hms⟩ := List.exists_cons_of_ne_nil
    ((macaulayCoeffs_eq_nil_iff (show 0 < d + 1 by omega)).not.mpr ha)
  rw [hms] at hs
  obtain ⟨hm, hle, hs, hlt⟩ := IsMacaulayExpansion.cons_iff.mp hs
  exact ⟨m, a - m.choose (d + 1), hm, hs.lt_choose (by omega) hlt, by omega⟩

/-- The upper operator on a number with leading term `m.choose (d + 1)`. -/
theorem macaulayUpper_choose_add {d m a : ℕ} (ha : a < m.choose d) :
    macaulayUpper (d + 1) (m.choose (d + 1) + a) =
      (m + 1).choose (d + 2) + macaulayUpper d a := by
  rcases lt_or_ge d m with hm | hm
  swap
  · -- here `m = d` and `a = 0`, and both sides vanish
    obtain rfl : m = d := by
      refine le_antisymm hm (le_of_not_gt fun h => ?_)
      rw [Nat.choose_eq_zero_of_lt h] at ha
      omega
    obtain rfl : a = 0 := by simpa using ha
    simp
  rw [(isMacaulayExpansion_choose_add hm ha).macaulayUpper_eq,
    (isMacaulayExpansion_macaulayCoeffs_of_lt ha).macaulayUpper_eq]
  simp [List.mapIdx_cons]

/-- The lower operator on a number with leading term `m.choose (d + 1)`. -/
theorem macaulayLower_choose_add {d m a : ℕ} (ha : a < m.choose d) :
    macaulayLower (d + 1) (m.choose (d + 1) + a) =
      (m - 1).choose (d + 1) + macaulayLower d a := by
  rcases lt_or_ge d m with hm | hm
  swap
  · -- here `m = d` and `a = 0`, and both sides vanish
    obtain rfl : m = d := by
      refine le_antisymm hm (le_of_not_gt fun h => ?_)
      rw [Nat.choose_eq_zero_of_lt h] at ha
      omega
    obtain rfl : a = 0 := by simpa using ha
    simp [Nat.choose_eq_zero_of_lt (show m - 1 < m + 1 by omega)]
  rw [(isMacaulayExpansion_choose_add hm ha).macaulayLower_eq,
    (isMacaulayExpansion_macaulayCoeffs_of_lt ha).macaulayLower_eq]
  simp [List.mapIdx_cons]

/-- The raising operator on a number with leading term `m.choose (d + 1)`. -/
theorem macaulayRaise_choose_add {d m a : ℕ} (hm : d + 1 ≤ m) (ha : a < m.choose d) :
    macaulayRaise (d + 1) (m.choose (d + 1) + a) =
      (m + 1).choose (d + 1) + macaulayRaise d a := by
  rw [(isMacaulayExpansion_choose_add hm ha).macaulayRaise_eq,
    (isMacaulayExpansion_macaulayCoeffs_of_lt ha).macaulayRaise_eq]
  simp [List.mapIdx_cons]

/-- The lower operator does not exceed its argument. -/
theorem macaulayLower_le (d a : ℕ) : macaulayLower d a ≤ a := by
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    obtain ⟨m, b, -, hb, rfl⟩ := exists_eq_choose_add (d := d) ha
    rw [macaulayLower_choose_add hb]
    have := ih b
    have := Nat.choose_le_choose (d + 1) (Nat.sub_le m 1)
    omega

/-- The difference `a - a_⟨d+1⟩` on a number with leading term `m.choose (d + 1)`. -/
theorem choose_add_sub_macaulayLower {d m a : ℕ} (hm : d + 1 ≤ m) (ha : a < m.choose d) :
    m.choose (d + 1) + a - macaulayLower (d + 1) (m.choose (d + 1) + a) =
      (m - 1).choose d + (a - macaulayLower d a) := by
  rw [macaulayLower_choose_add ha]
  have hPascal := Nat.choose_succ_succ' (m - 1) d
  rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hPascal
  have := macaulayLower_le d a
  omega

/-! ### Comparison of expansions -/

/-- Two expansions in the same degree compare as the numbers that they represent. The order
on lists is the lexicographic order. -/
theorem IsMacaulayExpansion.lt_iff_lt {d a b : ℕ} {s t : List ℕ}
    (ha : IsMacaulayExpansion d a s) (hb : IsMacaulayExpansion d b t) : a < b ↔ s < t := by
  induction ha generalizing b t with
  | nil =>
    cases hb with
    | nil => simp
    | cons hm hs hlt => simpa using (IsMacaulayExpansion.cons hm hs hlt).pos
  | @cons d a m s hm hs hlt ih =>
    cases hb with
    | nil => simp
    | @cons _ b l t hl ht hlt' =>
      rw [List.cons_lt_cons_iff, ← ih ht, choose_add_lt_choose_add_iff
        (hs.lt_choose (by omega) hlt) (ht.lt_choose (by omega) hlt')]

/-- In positive degree, `a < b` exactly when the expansion of `a` is lexicographically smaller
than the expansion of `b`. -/
theorem macaulayCoeffs_lt_macaulayCoeffs_iff {d a b : ℕ} (hd : 0 < d) :
    macaulayCoeffs d a < macaulayCoeffs d b ↔ a < b :=
  ((isMacaulayExpansion_macaulayCoeffs hd a).lt_iff_lt
    (isMacaulayExpansion_macaulayCoeffs hd b)).symm

/-- Two expansions in degree `d`, padded with zeros to length `d`, compare as the numbers that
they represent. The order on lists is the lexicographic order. -/
theorem IsMacaulayExpansion.lt_iff_rightpad_lt {d a b : ℕ} {s t : List ℕ}
    (ha : IsMacaulayExpansion d a s) (hb : IsMacaulayExpansion d b t) :
    a < b ↔ s.rightpad d 0 < t.rightpad d 0 := by
  have hnil : ∀ e : ℕ, ([] : List ℕ).rightpad (e + 1) 0 = 0 :: [].rightpad e 0 := fun e => by
    simp [List.rightpad, List.replicate_succ]
  induction ha generalizing b t with
  | nil d =>
    cases hb with
    | nil => exact iff_of_false (lt_irrefl 0) (List.lt_irrefl _)
    | @cons d b l t hl ht hlt =>
      have hcons : (l :: t).rightpad (d + 1) 0 = l :: t.rightpad d 0 := by simp [List.rightpad]
      rw [hnil, hcons]
      exact iff_of_true (IsMacaulayExpansion.cons hl ht hlt).pos
        (List.cons_lt_cons_iff.mpr (Or.inl (by omega)))
  | @cons d a m s hm hs hlt ih =>
    have hcons : ∀ (x : ℕ) (l : List ℕ), (x :: l).rightpad (d + 1) 0 = x :: l.rightpad d 0 :=
      fun x l => by simp [List.rightpad]
    cases hb with
    | nil =>
      rw [hcons, hnil, List.cons_lt_cons_iff]
      exact iff_of_false (Nat.not_lt_zero _) (by rintro (h | ⟨h, -⟩) <;> omega)
    | @cons _ b l t hl ht hlt' =>
      rw [hcons, hcons, List.cons_lt_cons_iff, choose_add_lt_choose_add_iff
        (hs.lt_choose (by omega) hlt) (ht.lt_choose (by omega) hlt')]
      exact or_congr_right (and_congr_right fun _ => ih ht)

/-- In positive degree, `a < b` exactly when the expansion of `a`, padded with zeros to length
`d`, is lexicographically smaller than the padded expansion of `b`. -/
theorem rightpad_macaulayCoeffs_lt_rightpad_macaulayCoeffs_iff {d a b : ℕ} (hd : 0 < d) :
    (macaulayCoeffs d a).rightpad d 0 < (macaulayCoeffs d b).rightpad d 0 ↔ a < b :=
  ((isMacaulayExpansion_macaulayCoeffs hd a).lt_iff_rightpad_lt
    (isMacaulayExpansion_macaulayCoeffs hd b)).symm

/-- Two nonzero numbers `a < b` in degree `d + 1`, split as leading term plus remainder: the
leading top entries are in increasing order, or they agree and the remainders are in
increasing order. -/
private theorem exists_choose_add_of_lt {d a b : ℕ} (hab : a < b) (ha : a ≠ 0) :
    ∃ m a' l b', d + 1 ≤ m ∧ a' < m.choose d ∧ d + 1 ≤ l ∧ b' < l.choose d ∧
      a = m.choose (d + 1) + a' ∧ b = l.choose (d + 1) + b' ∧ (m < l ∨ m = l ∧ a' < b') := by
  obtain ⟨m, a', hm, ha', rfl⟩ := exists_eq_choose_add (d := d) ha
  obtain ⟨l, b', hl, hb', rfl⟩ := exists_eq_choose_add (d := d) (by omega : b ≠ 0)
  exact ⟨m, a', l, b', hm, ha', hl, hb', rfl, rfl, (choose_add_lt_choose_add_iff ha' hb').mp hab⟩

/-! ### Monotonicity -/

/-- Raising every top entry and every bottom entry of an expansion in degree `d` gives the
expansion of `a^⟨d⟩` in degree `d + 1`. -/
theorem IsMacaulayExpansion.macaulayUpper_map {d a : ℕ} {s : List ℕ}
    (h : IsMacaulayExpansion d a s) :
    IsMacaulayExpansion (d + 1) (macaulayUpper d a) (s.map (· + 1)) := by
  induction h with
  | nil d => simp
  | @cons d a m s hm hs hlt ih =>
    rw [macaulayUpper_choose_add (hs.lt_choose (by omega) hlt)]
    exact .cons (by omega) ih (by simpa using hlt)

/-- Raising every top entry of an expansion in degree `d` gives the expansion of `a^+` in
degree `d`. -/
theorem IsMacaulayExpansion.macaulayRaise_map {d a : ℕ} {s : List ℕ}
    (h : IsMacaulayExpansion d a s) :
    IsMacaulayExpansion d (macaulayRaise d a) (s.map (· + 1)) := by
  induction h with
  | nil d => simp
  | @cons d a m s hm hs hlt ih =>
    rw [macaulayRaise_choose_add hm (hs.lt_choose (by omega) hlt)]
    exact .cons (by omega) ih (by simpa using hlt)

/-- A map `f` is strictly increasing if, for every `a`, raising each top entry of the expansion
of `a` in degree `d > 0` gives an expansion of `f a` in some fixed degree `e`. -/
private theorem strictMono_of_isMacaulayExpansion_map {d e : ℕ} {f : ℕ → ℕ} (hd : 0 < d)
    (hf : ∀ a, IsMacaulayExpansion e (f a) ((macaulayCoeffs d a).map (· + 1))) :
    StrictMono f := by
  intro a b hab
  rw [(hf a).lt_iff_lt (hf b), List.map_lt_map_iff (· + 1) fun _ _ h => Nat.add_lt_add_right h 1,
    macaulayCoeffs_lt_macaulayCoeffs_iff hd]
  exact hab

/-- In positive degree the upper operator is strictly increasing. -/
theorem macaulayUpper_strictMono {d : ℕ} (hd : 0 < d) : StrictMono (macaulayUpper d) :=
  strictMono_of_isMacaulayExpansion_map hd fun a =>
    (isMacaulayExpansion_macaulayCoeffs hd a).macaulayUpper_map

/-- In positive degree the raising operator is strictly increasing. -/
theorem macaulayRaise_strictMono {d : ℕ} (hd : 0 < d) : StrictMono (macaulayRaise d) :=
  strictMono_of_isMacaulayExpansion_map hd fun a =>
    (isMacaulayExpansion_macaulayCoeffs hd a).macaulayRaise_map

/-- A number below `m.choose d`, with `d < m`, has lower operator below `(m - 1).choose d`. -/
theorem macaulayLower_lt_choose {d m a : ℕ} (hm : d < m) (ha : a < m.choose d) :
    macaulayLower d a < (m - 1).choose d := by
  induction d generalizing m a with
  | zero => simp
  | succ d ih =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using Nat.choose_pos (show d + 1 ≤ m - 1 by omega)
    obtain ⟨b, a', hb, ha', rfl⟩ := exists_eq_choose_add (d := d) ha0
    have hbm : b < m := (Nat.choose_mono (d + 1)).reflect_lt (by omega)
    rw [macaulayLower_choose_add ha']
    have := ih (by omega) ha'
    have hPascal := Nat.choose_succ_succ' (b - 1) d
    rw [Nat.sub_add_cancel (show 1 ≤ b by omega)] at hPascal
    have := Nat.choose_le_choose (d + 1) (show b ≤ m - 1 by omega)
    omega

/-- A number `a` below `m.choose d` satisfies `a - a_⟨d⟩ + C(m - 1, d) ≤ C(m, d)`. -/
private theorem sub_macaulayLower_add_choose_le {d m a : ℕ} (ha : a < m.choose d) :
    a - macaulayLower d a + (m - 1).choose d ≤ m.choose d := by
  induction d generalizing m a with
  | zero =>
    obtain rfl : a = 0 := by simpa using ha
    simp
  | succ d ih =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using Nat.choose_le_choose (d + 1) (Nat.sub_le m 1)
    obtain ⟨b, a', hb, ha', rfl⟩ := exists_eq_choose_add (d := d) ha0
    have hbm : b < m := (Nat.choose_mono (d + 1)).reflect_lt (by omega)
    rw [choose_add_sub_macaulayLower hb ha']
    have := ih ha'
    have hPascal := Nat.choose_succ_succ' (m - 1) d
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hPascal
    have := Nat.choose_le_choose d (show b ≤ m - 1 by omega)
    omega

/-- The lower operator is monotone. -/
theorem macaulayLower_monotone (d : ℕ) : Monotone (macaulayLower d) := by
  induction d with
  | zero => intro a b _; simp
  | succ d ih =>
    refine monotone_iff_forall_lt.mpr fun a b hab => ?_
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    obtain ⟨m, a', l, b', hm, ha', hl, hb', rfl, rfl, hml | ⟨rfl, hab'⟩⟩ :=
      exists_choose_add_of_lt (d := d) hab ha0
    · rw [macaulayLower_choose_add ha', macaulayLower_choose_add hb']
      have := macaulayLower_lt_choose (show d < m by omega) ha'
      have hPascal := Nat.choose_succ_succ' (m - 1) d
      rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hPascal
      have := Nat.choose_le_choose (d + 1) (show m ≤ l - 1 by omega)
      omega
    · rw [macaulayLower_choose_add ha', macaulayLower_choose_add hb']
      exact Nat.add_le_add_left (ih hab'.le) _

/-- The difference `a - a_⟨d⟩` is monotone in `a`. -/
theorem monotone_sub_macaulayLower (d : ℕ) : Monotone fun a => a - macaulayLower d a := by
  induction d with
  | zero => intro a b h; simpa using h
  | succ d ih =>
    refine monotone_iff_forall_lt.mpr fun a b hab => ?_
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    obtain ⟨m, a', l, b', hm, ha', hl, hb', rfl, rfl, hml | ⟨rfl, hab'⟩⟩ :=
      exists_choose_add_of_lt (d := d) hab ha0
    · simp only [choose_add_sub_macaulayLower hm ha', choose_add_sub_macaulayLower hl hb']
      have := sub_macaulayLower_add_choose_le ha'
      have := Nat.choose_le_choose d (show m ≤ l - 1 by omega)
      omega
    · simp only [choose_add_sub_macaulayLower hm ha', choose_add_sub_macaulayLower hm hb']
      exact Nat.add_le_add_left (ih hab'.le) _

/-! ### Pascal's rule and one step down -/

/-- The difference `a - a_⟨d⟩` is the sum of the binomial terms of the expansion with both
entries lowered by one. -/
theorem IsMacaulayExpansion.sub_macaulayLower_eq {d a : ℕ} {s : List ℕ}
    (h : IsMacaulayExpansion d a s) :
    a - macaulayLower d a = (s.mapIdx fun k m => (m - 1).choose (d - k - 1)).sum := by
  induction h with
  | nil => simp
  | @cons d a m s hm hs hlt ih =>
    rw [choose_add_sub_macaulayLower hm (hs.lt_choose (by omega) hlt), ih]
    simp [List.mapIdx_cons]

/-- In positive degree, `a - a_⟨d⟩ = ∑ C(m_j - 1, j - 1)` over the expansion of `a`. -/
theorem sub_macaulayLower_eq_sum {d : ℕ} (hd : 0 < d) (a : ℕ) :
    a - macaulayLower d a =
      ((macaulayCoeffs d a).mapIdx fun k m => (m - 1).choose (d - k - 1)).sum :=
  (isMacaulayExpansion_macaulayCoeffs hd a).sub_macaulayLower_eq

/-- In degree one the lower operator subtracts one. -/
@[simp] theorem macaulayLower_one (a : ℕ) : macaulayLower 1 a = a - 1 := by
  simpa using macaulayLower_choose (d := 1) (m := a) one_pos

/-- In degree one the raising operator adds one to a nonzero number. -/
theorem macaulayRaise_one {a : ℕ} (ha : a ≠ 0) : macaulayRaise 1 a = a + 1 := by
  simpa using macaulayRaise_choose (d := 1) (m := a) one_pos (by omega)

/-- If `d < m`, then `(C(m, d) - 1)_⟨d⟩ = C(m - 1, d) - 1`, stated without subtraction on the
right. -/
theorem macaulayLower_choose_sub_one {d m : ℕ} (hm : d < m) :
    macaulayLower d (m.choose d - 1) + 1 = (m - 1).choose d := by
  rcases d with _ | d
  · simp
  induction d generalizing m with
  | zero =>
    simp only [Nat.zero_add, Nat.choose_one_right, macaulayLower_one]
    omega
  | succ d ih =>
    have hP := Nat.choose_succ_succ' (m - 1) (d + 1)
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hP
    have hpos := Nat.choose_pos (show d + 1 ≤ m - 1 by omega)
    rw [show m.choose (d + 1 + 1) - 1 =
        (m - 1).choose (d + 1 + 1) + ((m - 1).choose (d + 1) - 1) by omega,
      macaulayLower_choose_add (by omega)]
    have := ih (m := m - 1) (by omega)
    have hPascal := Nat.choose_succ_succ' (m - 1 - 1) (d + 1)
    rw [Nat.sub_add_cancel (show 1 ≤ m - 1 by omega)] at hPascal
    omega

/-- If the last top entry of an expansion is larger than its bottom entry, then
`(a - 1)_⟨d⟩ + 1 = a_⟨d⟩`. -/
theorem IsMacaulayExpansion.macaulayLower_sub_one_add_one {d a : ℕ} {s : List ℕ}
    (h : IsMacaulayExpansion d a s) (hs : s ≠ []) (hlast : d + 1 - s.length < s.getLast hs) :
    macaulayLower d (a - 1) + 1 = macaulayLower d a := by
  induction h with
  | nil => simp at hs
  | @cons d a m s hm hs' hlt ih =>
    have ha := hs'.lt_choose (by omega) hlt
    rcases eq_or_ne s [] with rfl | hne
    · obtain rfl : a = 0 := IsMacaulayExpansion.nil_iff.mp hs'
      simp only [List.getLast_singleton, List.length_singleton] at hlast
      simp only [Nat.add_zero]
      rw [macaulayLower_choose (show 0 < d + 1 by omega)]
      exact macaulayLower_choose_sub_one (by omega)
    · rw [List.getLast_cons hne, List.length_cons] at hlast
      obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hne
      have hpos := hs'.pos
      have key := ih hne (by omega)
      rw [show m.choose (d + 1) + a - 1 = m.choose (d + 1) + (a - 1) by omega,
        macaulayLower_choose_add (by omega), macaulayLower_choose_add ha]
      omega

/-- If the last entry `m_δ` of the expansion of `a` is larger than its bottom entry `δ`, then
`(a - 1)_⟨d⟩ = a_⟨d⟩ - 1`. -/
theorem macaulayLower_sub_one {d a : ℕ} (hs : macaulayCoeffs d a ≠ [])
    (hlast : d + 1 - (macaulayCoeffs d a).length < (macaulayCoeffs d a).getLast hs) :
    macaulayLower d (a - 1) = macaulayLower d a - 1 := by
  have hd : 0 < d := by
    rcases d with _ | d
    · simp at hs
    · omega
  have := (isMacaulayExpansion_macaulayCoeffs hd a).macaulayLower_sub_one_add_one hs hlast
  omega

/-! ### The raising operator -/

/-- Lowering the raised expansion gives back the represented number. -/
private theorem IsMacaulayExpansion.macaulayLower_macaulayRaise {d a : ℕ} {s : List ℕ}
    (h : IsMacaulayExpansion d a s) : macaulayLower d (macaulayRaise d a) = a := by
  induction h with
  | nil => simp
  | @cons d a m s hm hs hlt ih =>
    have hr := hs.macaulayRaise_map.lt_choose (m := m + 1) (by omega) (by simpa using hlt)
    rw [macaulayRaise_choose_add hm (hs.lt_choose (by omega) hlt),
      macaulayLower_choose_add hr, ih, Nat.add_sub_cancel]

/-- In positive degree, `(a^+)_⟨d⟩ = a`. -/
theorem macaulayLower_macaulayRaise {d : ℕ} (hd : 0 < d) (a : ℕ) :
    macaulayLower d (macaulayRaise d a) = a :=
  (isMacaulayExpansion_macaulayCoeffs hd a).macaulayLower_macaulayRaise

/-- Raising the lower operator does not exceed the represented number. -/
private theorem IsMacaulayExpansion.macaulayRaise_macaulayLower_le {d r : ℕ} {t : List ℕ}
    (h : IsMacaulayExpansion d r t) : macaulayRaise d (macaulayLower d r) ≤ r := by
  induction h with
  | nil => simp
  | @cons d r l t hl ht hlt ih =>
    have hr := ht.lt_choose (by omega) hlt
    have hlow := macaulayLower_lt_choose (show d < l by omega) hr
    rw [macaulayLower_choose_add hr]
    rcases (show l = d + 1 ∨ d + 1 < l by omega) with rfl | hl'
    · obtain h0 : macaulayLower d r = 0 := by simpa using hlow
      simp [h0]
    · rw [macaulayRaise_choose_add (by omega) hlow, Nat.sub_add_cancel (by omega : 1 ≤ l)]
      omega

/-- The inequality `(r_⟨d⟩)^+ ≤ r`. -/
theorem macaulayRaise_macaulayLower_le (d r : ℕ) : macaulayRaise d (macaulayLower d r) ≤ r := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact (isMacaulayExpansion_macaulayCoeffs hd r).macaulayRaise_macaulayLower_le

/-- In positive degree the raising operator and the lower operator form a Galois connection:
`a^+ ≤ r` exactly when `a ≤ r_⟨d⟩`. -/
theorem gc_macaulayRaise_macaulayLower {d : ℕ} (hd : 0 < d) :
    GaloisConnection (macaulayRaise d) (macaulayLower d) :=
  GaloisConnection.monotone_intro (macaulayLower_monotone d) (macaulayRaise_strictMono hd).monotone
    (fun a => (macaulayLower_macaulayRaise hd a).ge) (macaulayRaise_macaulayLower_le d)

/-- In positive degree, `a^+ ≤ r` exactly when `a ≤ r_⟨d⟩`. -/
theorem macaulayRaise_le_iff_le_macaulayLower {d a r : ℕ} (hd : 0 < d) :
    macaulayRaise d a ≤ r ↔ a ≤ macaulayLower d r :=
  gc_macaulayRaise_macaulayLower hd a r

/-- The raising operator in degree `d + 1 ≥ 2` on `n.choose (d + 1) + y` with
`y ≤ n.choose d`: the case `y = n.choose d` carries into the next binomial coefficient. -/
private theorem macaulayRaise_choose_add_of_le {d n y : ℕ} (hd : 0 < d) (hn : d + 1 ≤ n)
    (hy : y ≤ n.choose d) :
    macaulayRaise (d + 1) (n.choose (d + 1) + y) =
      (n + 1).choose (d + 1) + macaulayRaise d y := by
  rcases hy.lt_or_eq with hy | rfl
  · exact macaulayRaise_choose_add hn hy
  · have h1 := Nat.choose_succ_succ' n d
    have h2 := Nat.choose_succ_succ' (n + 1) d
    rw [show n.choose (d + 1) + n.choose d = (n + 1).choose (d + 1) by omega,
      macaulayRaise_choose (show 0 < d + 1 by omega) (by omega), macaulayRaise_choose hd (by omega)]
    omega

/-- In degree `d + 1 ≥ 2`, `a^+ = a + (a - a_⟨d+1⟩)^+`, where the second raising operator is
taken in degree `d`. -/
theorem macaulayRaise_succ {d : ℕ} (hd : 0 < d) (a : ℕ) :
    macaulayRaise (d + 1) a = a + macaulayRaise d (a - macaulayLower (d + 1) a) := by
  induction d generalizing a with
  | zero => omega
  | succ d ih =>
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    obtain ⟨m, a', hm, ha', rfl⟩ := exists_eq_choose_add (d := d + 1) ha0
    rw [choose_add_sub_macaulayLower hm ha', macaulayRaise_choose_add hm ha']
    have hf := sub_macaulayLower_add_choose_le ha'
    have hP := Nat.choose_succ_succ' (m - 1) d
    rw [Nat.sub_add_cancel (show 1 ≤ m by omega)] at hP
    have hP2 := Nat.choose_succ_succ' m (d + 1)
    rcases Nat.eq_zero_or_pos d with rfl | hd'
    · -- degree two: the operators of degree one are explicit
      simp only [Nat.zero_add, Nat.choose_one_right, Nat.choose_zero_right,
        macaulayLower_one] at hf hP hP2 ⊢
      generalize hy : a' - (a' - 1) = y at hf ⊢
      rw [macaulayRaise_one (show m - 1 + y ≠ 0 by omega)]
      rcases eq_or_ne a' 0 with rfl | ha'0
      · simp only [macaulayRaise_zero]
        omega
      · rw [macaulayRaise_one ha'0]
        omega
    · rw [macaulayRaise_choose_add_of_le hd' (by omega) (by omega),
        Nat.sub_add_cancel (by omega : 1 ≤ m), ih hd' a']
      omega

/-- If `a - a_⟨d+1⟩ ≤ c_⟨d⟩`, then `a ≤ (a + c)_⟨d+1⟩`. In degree `d + 1 = 1` the hypothesis
forces `a = 0`. -/
theorem le_macaulayLower_add {d a c : ℕ}
    (h : a - macaulayLower (d + 1) a ≤ macaulayLower d c) :
    a ≤ macaulayLower (d + 1) (a + c) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- in degree one the hypothesis forces `a = 0`
    simp only [Nat.zero_add, macaulayLower_one, macaulayLower_zero_degree] at h
    obtain rfl : a = 0 := by omega
    exact Nat.zero_le _
  rw [← macaulayRaise_le_iff_le_macaulayLower (show 0 < d + 1 by omega), macaulayRaise_succ hd]
  exact Nat.add_le_add_left ((macaulayRaise_le_iff_le_macaulayLower hd).mpr h) a

end Nat
