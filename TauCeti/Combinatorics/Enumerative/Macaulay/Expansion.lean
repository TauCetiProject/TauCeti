/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.List.Pairwise
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Macaulay expansions

Every natural number has a unique expansion as a sum of binomial coefficients in a positive
fixed degree, with strictly decreasing top entries and consecutive decreasing positive bottom
entries. These expansions give the numerical operators used in bounds on Hilbert functions.

`IsMacaulayExpansion` describes the admissible lists recursively; `macaulayCoeffs` computes
them greedily. The theorem `isMacaulayExpansion_iff` identifies the two descriptions.
The operators `macaulayUpper` and `macaulayLower` are evaluated on any admissible expansion
by `IsMacaulayExpansion.macaulayUpper_eq` and `IsMacaulayExpansion.macaulayLower_eq`.

The classical binomial representation is described in V. Gasharov, *Hilbert functions and
homogeneous generic forms II*, Compositio Math. 116 (1999), 167–172, §2, displays (1)–(2),
and G. Favacchio, *A numerical property of Hilbert functions and lex segment ideals*,
arXiv:1710.09358v3 (2018), §1. The greedy existence and tail-bound uniqueness argument follows
the proof of Favacchio's Lemma 2.6, adapted to this normal form; Pascal's identity bounds a
tail by the next binomial coefficient.
-/

public section

namespace Nat

/-- A Macaulay expansion of `a` in degree `d` has strictly decreasing top entries, at most
`d` terms, and top entry at least its positive bottom entry. The empty list represents zero.
The constructor adds the term `m.choose (d + 1)` to an expansion in degree `d`. -/
inductive IsMacaulayExpansion : ℕ → ℕ → List ℕ → Prop
  | nil (d : ℕ) : IsMacaulayExpansion d 0 []
  | cons {d a m : ℕ} {s : List ℕ} (hm : d + 1 ≤ m)
      (hs : IsMacaulayExpansion d a s) (hlt : ∀ x ∈ s, x < m) :
      IsMacaulayExpansion (d + 1) (m.choose (d + 1) + a) (m :: s)

private def macaulayTop (d a : ℕ) : ℕ :=
  Nat.findGreatest (fun m => m.choose (d + 1) ≤ a) (a + d)

/-- The greedy Macaulay coefficients. In positive degree choose the largest top entry whose
binomial coefficient fits, subtract it, and continue in the preceding degree. Both degree
zero and the expansion of zero return the empty list. -/
def macaulayCoeffs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | d + 1, a =>
    if a = 0 then [] else
      macaulayTop d a :: macaulayCoeffs d (a - (macaulayTop d a).choose (d + 1))

@[simp] theorem macaulayCoeffs_zero_degree (a : ℕ) : macaulayCoeffs 0 a = [] := (rfl)

@[simp] theorem macaulayCoeffs_zero (d : ℕ) : macaulayCoeffs d 0 = [] := by
  cases d <;> simp [macaulayCoeffs]

private theorem macaulayCoeffs_succ_of_ne_zero {d a : ℕ} (ha : a ≠ 0) :
    macaulayCoeffs (d + 1) a =
      macaulayTop d a :: macaulayCoeffs d (a - (macaulayTop d a).choose (d + 1)) := by
  rw [macaulayCoeffs, ite_eq_right ha]

namespace IsMacaulayExpansion

@[simp] theorem nil_iff {d a : ℕ} : IsMacaulayExpansion d a [] ↔ a = 0 := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .nil d

@[simp] theorem zero_degree_iff {a : ℕ} {s : List ℕ} :
    IsMacaulayExpansion 0 a s ↔ a = 0 ∧ s = [] := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .nil 0

/-- Removing the first term leaves precisely the expansion of the remainder. -/
@[simp] theorem cons_iff {d a m : ℕ} {s : List ℕ} :
    IsMacaulayExpansion (d + 1) a (m :: s) ↔
      d + 1 ≤ m ∧ m.choose (d + 1) ≤ a ∧
        IsMacaulayExpansion d (a - m.choose (d + 1)) s ∧ ∀ x ∈ s, x < m := by
  constructor
  · intro h
    cases h with
    | cons hm hs hlt => exact ⟨hm, Nat.le_add_right _ _, by simpa using hs, hlt⟩
  · rintro ⟨hm, ha, hs, hlt⟩
    simpa [Nat.add_sub_of_le ha] using cons hm hs hlt

/-- There are at most `d` binomial terms in an expansion of degree `d`. -/
theorem length_le {d a : ℕ} {s : List ℕ} (h : IsMacaulayExpansion d a s) : s.length ≤ d := by
  induction h with
  | nil => simp
  | cons hm hs hlt ih => simpa using Nat.succ_le_succ ih

/-- The top entries in a Macaulay expansion are strictly decreasing. -/
theorem pairwise {d a : ℕ} {s : List ℕ} (h : IsMacaulayExpansion d a s) :
    s.Pairwise (· > ·) := by
  induction h with
  | nil => simp
  | cons _ _ hlt ih => exact List.pairwise_cons.mpr ⟨hlt, ih⟩

/-- Every top entry is at least its corresponding bottom entry. -/
theorem le_getElem {d a : ℕ} {s : List ℕ} (h : IsMacaulayExpansion d a s)
    (k : ℕ) (hk : k < s.length) : d - k ≤ s[k] := by
  induction h generalizing k with
  | nil => simp at hk
  | @cons d _ m s hm _ _ ih =>
    cases k with
    | zero => simpa using hm
    | succ k => simpa using ih k (by simpa using hk)

/-- The binomial terms indexed by the list sum to the represented number. -/
theorem sum_choose {d a : ℕ} {s : List ℕ} (h : IsMacaulayExpansion d a s) :
    a = ∑ k : Fin s.length, s[k].choose (d - k) := by
  induction h with
  | nil => simp
  | @cons d a m s _ _ _ ih =>
    simpa [Fin.sum_univ_succ] using congrArg (m.choose (d + 1) + ·) ih

/-- The recursive predicate is equivalent to the usual decreasing-list definition of a
Macaulay expansion, including the length, entry bounds, and binomial sum. -/
theorem iff_length_pairwise_sum {d a : ℕ} {s : List ℕ} :
    IsMacaulayExpansion d a s ↔
      s.length ≤ d ∧ s.Pairwise (· > ·) ∧
        (∀ (k : ℕ) (hk : k < s.length), d - k ≤ s[k]) ∧
        a = ∑ k : Fin s.length, s[k].choose (d - k) := by
  constructor
  · intro h; exact ⟨h.length_le, h.pairwise, h.le_getElem, h.sum_choose⟩
  · intro h
    induction s generalizing d a with
    | nil => simpa using h.2.2.2
    | cons m s ih =>
      obtain ⟨hlen, hpair, hbounds, hsum⟩ := h
      cases d with
      | zero => simp at hlen
      | succ d =>
        let r := ∑ k : Fin s.length, s[k].choose (d - k)
        have hm : d + 1 ≤ m := by
          exact hbounds 0 (by simp)
        have hs : IsMacaulayExpansion d r s := by
          refine ih ⟨by simpa using hlen, (List.pairwise_cons.mp hpair).2, ?_, rfl⟩
          intro k hk
          have hks : k + 1 < (m :: s).length := by simpa using hk
          have hh := hbounds (k + 1) hks
          simpa only [List.getElem_cons_succ, Nat.add_sub_add_right] using hh
        have ha : a = m.choose (d + 1) + r := by
          simpa [Fin.sum_univ_succ, r] using hsum
        rw [ha]
        exact cons hm hs (List.pairwise_cons.mp hpair).1

/-- A tail with top entries below `m` represents a number strictly below `m.choose d`.
This is the binomial interval separating possible leading terms. -/
theorem lt_choose {d a m : ℕ} {s : List ℕ} (h : IsMacaulayExpansion d a s)
    (hm : d ≤ m) (hlt : ∀ x ∈ s, x < m) : a < m.choose d := by
  induction h generalizing m with
  | nil d => exact Nat.choose_pos hm
  | @cons d a b s hb _ hbs ih =>
    have hbm : b + 1 ≤ m := hlt b (by simp)
    have ha : a < b.choose d := ih (by omega) hbs
    have hp := Nat.choose_succ_succ' b d
    have hmono := Nat.choose_le_choose (d + 1) hbm
    omega

/-- The represented number lies below the next binomial after its leading term. -/
theorem lt_choose_succ {d a m : ℕ} {s : List ℕ}
    (h : IsMacaulayExpansion (d + 1) a (m :: s)) : a < (m + 1).choose (d + 1) := by
  cases h with
  | cons hm hs hlt =>
    have hrem := hs.lt_choose (Nat.le_of_succ_le hm) hlt
    rw [Nat.choose_succ_succ']
    omega

/-- A nonempty expansion represents a positive number. -/
theorem pos {d a m : ℕ} {s : List ℕ} (h : IsMacaulayExpansion d a (m :: s)) : 0 < a := by
  cases h with
  | cons hm hs hlt => exact Nat.add_pos_left (Nat.choose_pos hm) _

/-- Each top entry, placed in the leading degree, gives a binomial no larger than the total. -/
theorem choose_le {d a x : ℕ} {s : List ℕ} (h : IsMacaulayExpansion d a s)
    (hx : x ∈ s) : x.choose d ≤ a := by
  cases h with
  | nil => simp at hx
  | @cons d a m s hm hs hlt =>
    have hxm : x ≤ m := by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact le_rfl
      · exact (hlt x hx).le
    exact (Nat.choose_le_choose (d + 1) hxm).trans (Nat.le_add_right _ _)

end IsMacaulayExpansion

private theorem greedy_spec {d a : ℕ} (ha : 0 < a) :
    d + 1 ≤ macaulayTop d a ∧ (macaulayTop d a).choose (d + 1) ≤ a ∧
      a < (macaulayTop d a + 1).choose (d + 1) := by
  unfold macaulayTop
  let m := Nat.findGreatest (fun m => m.choose (d + 1) ≤ a) (a + d)
  have hb : d + 1 ≤ a + d := by omega
  have hself : (d + 1).choose (d + 1) ≤ a := by simpa
  have hm : d + 1 ≤ m := Nat.le_findGreatest hb hself
  have hle : m.choose (d + 1) ≤ a :=
    Nat.findGreatest_spec (P := fun m => m.choose (d + 1) ≤ a) hb hself
  have hlt : a < (m + 1).choose (d + 1) := by
    by_cases hnext : m + 1 ≤ a + d
    · exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest
        (P := fun m => m.choose (d + 1) ≤ a) (show m < m + 1 by omega) hnext)
    · have hbound : a < (a + d + 1).choose (d + 1) := by
        have hh := Nat.choose_le_choose a (show a + 1 ≤ a + d + 1 by omega)
        rw [Nat.choose_succ_self_right, ← Nat.choose_symm
          (show a ≤ a + d + 1 by omega)] at hh
        simpa [Nat.add_assoc] using Nat.lt_of_lt_of_le (Nat.lt_succ_self a) hh
      have hmb : m ≤ a + d := Nat.findGreatest_le _
      have heq : m + 1 = a + d + 1 := by omega
      simpa only [heq] using hbound
  exact ⟨hm, hle, hlt⟩

/-- The greedy coefficients form a Macaulay expansion in every positive degree. -/
theorem isMacaulayExpansion_macaulayCoeffs {d : ℕ} (hd : 0 < d) (a : ℕ) :
    IsMacaulayExpansion d a (macaulayCoeffs d a) := by
  induction d generalizing a with
  | zero => omega
  | succ d ih =>
    by_cases ha : a = 0
    · subst a; simp
    · rw [macaulayCoeffs_succ_of_ne_zero ha]
      obtain ⟨hm, hle, hnext⟩ := greedy_spec (d := d) (Nat.pos_of_ne_zero ha)
      generalize macaulayTop d a = m at *
      have hrem : a - m.choose (d + 1) < m.choose d := by
        have hp := Nat.choose_succ_succ' m d
        omega
      have hs : IsMacaulayExpansion d (a - m.choose (d + 1))
          (macaulayCoeffs d (a - m.choose (d + 1))) := by
        cases d with
        | zero =>
          simp only [macaulayCoeffs_zero_degree, IsMacaulayExpansion.nil_iff]
          simpa using hrem
        | succ d => exact ih (by omega) _
      apply IsMacaulayExpansion.cons_iff.mpr
      refine ⟨hm, hle, hs, ?_⟩
      intro x hx
      have hxle := hs.choose_le hx
      by_contra hxm
      have hmono : m.choose d ≤ x.choose d := Nat.choose_le_choose d (Nat.le_of_not_gt hxm)
      omega

/-- An admissible expansion agrees with the greedy computation. -/
theorem IsMacaulayExpansion.eq_macaulayCoeffs {d a : ℕ} {s : List ℕ}
    (h : IsMacaulayExpansion d a s) : s = macaulayCoeffs d a := by
  induction h with
  | nil => simp
  | @cons d a m s hm hs hlt ih =>
    have hpos : 0 < m.choose (d + 1) + a := Nat.add_pos_left (Nat.choose_pos hm) _
    rw [macaulayCoeffs_succ_of_ne_zero (Nat.ne_of_gt hpos)]
    obtain ⟨_, hle, hnext⟩ := greedy_spec (d := d) hpos
    generalize macaulayTop d (m.choose (d + 1) + a) = g at *
    have hbound := (IsMacaulayExpansion.cons hm hs hlt).lt_choose_succ
    have hmg : m = g := by
      rcases lt_trichotomy m g with h | h | h
      · have := Nat.choose_le_choose (d + 1) (show m + 1 ≤ g by omega)
        omega
      · exact h
      · have := Nat.choose_le_choose (d + 1) (show g + 1 ≤ m by omega)
        omega
    simpa only [← hmg, Nat.add_sub_cancel_left] using congrArg (m :: ·) ih

/-- Existence and uniqueness of the Macaulay expansion in positive degree. -/
theorem isMacaulayExpansion_iff {d a : ℕ} (hd : 0 < d) (s : List ℕ) :
    IsMacaulayExpansion d a s ↔ s = macaulayCoeffs d a :=
  ⟨fun h => h.eq_macaulayCoeffs, fun h => h ▸ isMacaulayExpansion_macaulayCoeffs hd a⟩

/-- In positive degree the greedy expansion is empty exactly for zero. -/
@[simp] theorem macaulayCoeffs_eq_nil_iff {d a : ℕ} (hd : 0 < d) :
    macaulayCoeffs d a = [] ↔ a = 0 := by
  constructor
  · intro h
    have hs := isMacaulayExpansion_macaulayCoeffs hd a
    rw [h] at hs
    exact IsMacaulayExpansion.nil_iff.mp hs
  · rintro rfl; exact macaulayCoeffs_zero d

/-- A single binomial coefficient has its singleton expansion when its top entry is at
least its positive bottom entry. -/
@[simp] theorem macaulayCoeffs_choose {d m : ℕ} (hd : 0 < d) (hm : d ≤ m) :
    macaulayCoeffs d (m.choose d) = [m] := by
  cases d with
  | zero => omega
  | succ d =>
    symm
    apply (isMacaulayExpansion_iff (by omega) [m]).mp
    simpa using IsMacaulayExpansion.cons hm (.nil d) (by simp)

/-- The upper Macaulay operator raises both entries in every binomial term of the
expansion. Its value is zero on zero and, by convention, in degree zero. -/
def macaulayUpper (d a : ℕ) : ℕ :=
  ((macaulayCoeffs d a).mapIdx fun k m => (m + 1).choose (d - k + 1)).sum

/-- The lower Macaulay operator lowers the top entry in every binomial term of the
expansion. Its value is zero on zero and, by convention, in degree zero. -/
def macaulayLower (d a : ℕ) : ℕ :=
  ((macaulayCoeffs d a).mapIdx fun k m => (m - 1).choose (d - k)).sum

/-- The upper operator can be evaluated on any admissible expansion. -/
theorem IsMacaulayExpansion.macaulayUpper_eq {d a : ℕ} {s : List ℕ}
    (h : IsMacaulayExpansion d a s) :
    macaulayUpper d a = (s.mapIdx fun k m => (m + 1).choose (d - k + 1)).sum := by
  rw [macaulayUpper, ← h.eq_macaulayCoeffs]

/-- The lower operator can be evaluated on any admissible expansion. -/
theorem IsMacaulayExpansion.macaulayLower_eq {d a : ℕ} {s : List ℕ}
    (h : IsMacaulayExpansion d a s) :
    macaulayLower d a = (s.mapIdx fun k m => (m - 1).choose (d - k)).sum := by
  rw [macaulayLower, ← h.eq_macaulayCoeffs]

@[simp] theorem macaulayUpper_zero_degree (a : ℕ) : macaulayUpper 0 a = 0 := by
  simp [macaulayUpper]

@[simp] theorem macaulayLower_zero_degree (a : ℕ) : macaulayLower 0 a = 0 := by
  simp [macaulayLower]

@[simp] theorem macaulayUpper_zero (d : ℕ) : macaulayUpper d 0 = 0 := by
  simp [macaulayUpper]

@[simp] theorem macaulayLower_zero (d : ℕ) : macaulayLower d 0 = 0 := by
  simp [macaulayLower]

/-- The upper operator on one binomial term raises both entries by one. -/
@[simp] theorem macaulayUpper_choose {d m : ℕ} (hd : 0 < d) :
    macaulayUpper d (m.choose d) = (m + 1).choose (d + 1) := by
  rcases le_or_gt d m with hm | hm
  · simp [macaulayUpper, macaulayCoeffs_choose hd hm]
  · simp [Nat.choose_eq_zero_of_lt hm, Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hm)]

/-- The lower operator on one binomial term lowers its top entry by one. -/
@[simp] theorem macaulayLower_choose {d m : ℕ} (hd : 0 < d) :
    macaulayLower d (m.choose d) = (m - 1).choose d := by
  rcases le_or_gt d m with hm | hm
  · simp [macaulayLower, macaulayCoeffs_choose hd hm]
  · simp [Nat.choose_eq_zero_of_lt hm,
      Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (Nat.sub_le m 1) hm)]

example : macaulayCoeffs 4 21 = [6, 4, 2, 1] := by decide

example : macaulayCoeffs 3 7 = [4, 3] := by decide

example : macaulayUpper 4 21 = 28 := by decide

example : macaulayLower 4 21 = 6 := by
  simp [macaulayLower, show macaulayCoeffs 4 21 = [6, 4, 2, 1] by decide]

end Nat
