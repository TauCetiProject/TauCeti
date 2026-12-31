/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Rotate
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Arithmetic theta cycles of cuspidal eigenforms

For an eigenform of filtration equal to its weight `k` with nonzero theta derivative,
the predicted filtrations of the first through the `(p - 1)`st theta iterates form an
ordered list. The starting point matters, even when two rows are cyclic permutations.

* `TauCeti.ThetaCycle.largeTable` gives the rows in characteristic greater than three.
  Its weight-one, ordinary and nonordinary equations give the ordered runs before rotation.
* `TauCeti.ThetaCycle.table` includes the exceptional characteristics two and three.
* `TauCeti.ThetaCycle.table_isSome_iff` and `TauCeti.ThetaCycle.length_of_table_eq_some`
  give the exact domain and size of the rows.
* `TauCeti.ThetaCycle.hasLargeShape_of_largeTable_eq_some` verifies the one-run or
  two-run description up to rotation.
* `TauCeti.ThetaCycle.hasLargeShape_congr` transports this description across rotations.

These are arithmetic tables. Identifying the filtrations of an actual form with the
entries requires the geometric theta operator and the filtration drop theorem.

## References

* B. Edixhoven, *The weight in Serre's conjectures on modular forms*, Invent. Math. 109
  (1992), §3.2, Proposition 3.3 (author DVI, pp. 8–9), for the cycle formulas.
-/

public section

namespace TauCeti.ThetaCycle

open List

/-- The large-prime table. The flag `ordinary` means that the eigenvalue at `p` is nonzero.
Each `range'` is a run of successive increases by `p + 1`. The table is executable so that
concrete rows can also be checked by kernel reduction. -/
@[expose] def largeTable (p k : ℕ) (ordinary : Bool) : Option (List ℕ) :=
  if p.Prime ∧ 3 < p ∧ 1 ≤ k ∧ k ≤ p + 1 ∧ (k = p + 1 → ordinary = true) then
    if k = 1 ∨ (ordinary = true ∧ k = p) then
      some (range' (p + 2) (p - 1) (p + 1))
    else if ordinary then
      if k = p + 1 then some (range' (2 * p + 2) (p - 1) (p + 1))
      else some (range' (k + p + 1) (p - k) (p + 1) ++
        range' (2 * p + 2 - k) (k - 1) (p + 1))
    else some (range' (k + p + 1) (p - k) (p + 1) ++
      range' (p + 3 - k) (k - 2) (p + 1) ++ [k])
  else none

/-- The full arithmetic table, with `true` for ordinary forms and `false` for nonordinary
forms. An absent row means that the indices are outside the table, including the impossible
nonordinary weight `p + 1`. The small rows are given explicitly for computation. -/
@[expose] def table (p k : ℕ) (ordinary : Bool) : Option (List ℕ) :=
  if p = 2 then
    match k, ordinary with
    | 1, _ => some [4]
    | 2, false => some [2]
    | 2, true => some [4]
    | 3, true => some [6]
    | _, _ => none
  else if p = 3 then
    match k, ordinary with
    | 1, _ => some [5, 9]
    | 2, false => some [6, 2]
    | 2, true => some [6, 6]
    | 3, false => some [3, 3]
    | 3, true => some [5, 9]
    | 4, true => some [8, 12]
    | _, _ => none
  else largeTable p k ordinary

variable {p k : ℕ} {ordinary : Bool} {row : List ℕ}

/-- Outside the two exceptional characteristics the full table uses the large table. -/
@[simp] theorem table_eq_largeTable (h₂ : p ≠ 2) (h₃ : p ≠ 3) :
    table p k ordinary = largeTable p k ordinary := by
  simp [table, h₂, h₃]

/-- Weight one gives the same progression for both ordinarity flags. -/
@[simp] theorem largeTable_one (hp : p.Prime) (hp₃ : 3 < p) :
    largeTable p 1 ordinary = some (range' (p + 2) (p - 1) (p + 1)) := by
  simp [largeTable, hp, hp₃, hp.ne_zero]

/-- The two successive runs of an ordinary row from weight one through `p`. -/
@[simp] theorem largeTable_ordinary (hp : p.Prime) (hp₃ : 3 < p) (hk : 1 ≤ k) (hkp : k ≤ p) :
    largeTable p k true = some (range' (k + p + 1) (p - k) (p + 1) ++
      range' (2 * p + 2 - k) (k - 1) (p + 1)) := by
  by_cases h₁ : k = 1
  · subst k
    simp [largeTable_one hp hp₃, show 1 + p + 1 = p + 2 by omega]
  by_cases h : k = p
  · subst k
    simp [largeTable, hp, hp₃, hk, show 2 * p + 2 - p = p + 2 by omega]
  unfold largeTable
  split_ifs <;> grind

/-- At weight `p` the ordinary row starts at the same filtration as at weight one. -/
@[simp] theorem largeTable_self_ordinary (hp : p.Prime) (hp₃ : 3 < p) :
    largeTable p p true = some (range' (p + 2) (p - 1) (p + 1)) := by
  rw [largeTable_ordinary hp hp₃ hp.pos le_rfl]
  simp [show 2 * p + 2 - p = p + 2 by omega]

/-- At weight `p + 1` the ordinary row starts at twice the step size. -/
@[simp] theorem largeTable_succ_ordinary (hp : p.Prime) (hp₃ : 3 < p) :
    largeTable p (p + 1) true = some (range' (2 * p + 2) (p - 1) (p + 1)) := by
  simp [largeTable, hp, hp₃, hp.ne_zero]

/-- A nonordinary row from weight two through `p` ends by returning to its weight. -/
@[simp] theorem largeTable_nonordinary (hp : p.Prime) (hp₃ : 3 < p) (hk : 2 ≤ k) (hkp : k ≤ p) :
    largeTable p k false = some (range' (k + p + 1) (p - k) (p + 1) ++
      range' (p + 3 - k) (k - 2) (p + 1) ++ [k]) := by
  unfold largeTable
  split_ifs <;> grind

/-- Exact domain of the large-prime formulas. -/
@[simp] theorem largeTable_isSome_iff :
    (largeTable p k ordinary).isSome ↔
      p.Prime ∧ 3 < p ∧ 1 ≤ k ∧ k ≤ p + 1 ∧ (k = p + 1 → ordinary = true) := by
  unfold largeTable
  split
  · rename_i h
    exact iff_of_true (by split_ifs <;> rfl) h
  · rename_i h
    exact iff_of_false (by decide) h

/-- Each admissible large-prime row records exactly one full cycle. -/
theorem length_of_largeTable_eq_some (h : largeTable p k ordinary = some row) :
    row.length = p - 1 := by
  obtain ⟨_, hp, hk, hkp, ht⟩ := largeTable_isSome_iff.mp (by rw [h]; rfl)
  unfold largeTable at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;>
    subst row <;> simp only [length_append, length_range', length_cons, length_nil] <;> grind

/-- The small-prime rows have the same admissibility criterion as the general rows. -/
@[simp] theorem table_isSome_iff :
    (table p k ordinary).isSome ↔
      p.Prime ∧ 1 ≤ k ∧ k ≤ p + 1 ∧ (k = p + 1 → ordinary = true) := by
  by_cases h₂ : p = 2
  · subst p
    cases ordinary <;> simp [table, Nat.prime_two] <;> split <;> grind
  by_cases h₃ : p = 3
  · subst p
    cases ordinary <;> simp [table, Nat.prime_three] <;> split <;> grind
  rw [table_eq_largeTable h₂ h₃, largeTable_isSome_iff]
  exact ⟨fun ⟨hp, _, h⟩ => ⟨hp, h⟩, fun ⟨hp, h⟩ => ⟨hp, by have := hp.two_le; omega, h⟩⟩

/-- Every row, including those at two and three, has one entry for each positive iterate
through the `(p - 1)`st. -/
theorem length_of_table_eq_some (h : table p k ordinary = some row) :
    row.length = p - 1 := by
  unfold table at h
  split at h
  · subst p
    split at h <;> cases h <;> rfl
  split at h
  · subst p
    split at h <;> cases h <;> rfl
  exact length_of_largeTable_eq_some h

/-! ### Exceptional rows -/

/-- Weight one in characteristic two is independent of ordinarity. -/
@[simp] theorem table_two_one : table 2 1 ordinary = some [4] := by
  cases ordinary <;> rfl

/-- At weight two in characteristic two the nonordinary row returns to two. -/
@[simp] theorem table_two_two :
    table 2 2 ordinary = some [if ordinary then 4 else 2] := by
  cases ordinary <;> rfl

/-- Only the ordinary row occurs in weight three in characteristic two. -/
@[simp] theorem table_two_three :
    table 2 3 ordinary = if ordinary then some [6] else none := by
  cases ordinary <;> rfl

/-- Both weight-one rows in characteristic three have two distinct entries. -/
@[simp] theorem table_three_one : table 3 1 ordinary = some [5, 9] := by
  cases ordinary <;> rfl

/-- The second entry at weight two in characteristic three detects ordinarity. -/
@[simp] theorem table_three_two :
    table 3 2 ordinary = some [6, if ordinary then 6 else 2] := by
  cases ordinary <;> rfl

/-- At weight three in characteristic three the nonordinary cycle is constant. -/
@[simp] theorem table_three_three :
    table 3 3 ordinary = some (if ordinary then [5, 9] else [3, 3]) := by
  cases ordinary <;> rfl

/-- Only the ordinary row occurs in weight four in characteristic three. -/
@[simp] theorem table_three_four :
    table 3 4 ordinary = if ordinary then some [8, 12] else none := by
  cases ordinary <;> rfl

/-! ### Shapes up to cyclic permutation -/

/-- The two possible large-prime shapes, up to rotation. In the second shape the run
starting at the lower filtration comes first. This description forgets which entry was
the first theta iterate. -/
def HasLargeShape (p : ℕ) (row : List ℕ) : Prop :=
  (∃ h : ℕ, h % p = 2 ∧ row ~r range' h (p - 1) (p + 1)) ∨
    ∃ h r : ℕ, h % p = r ∧ 3 ≤ r ∧ r ≤ (p + 3) / 2 ∧
      row ~r (range' h (p - r + 1) (p + 1) ++
        range' (h + p + 3 - 2 * r) (r - 2) (p + 1))

/-- The arithmetic description of a large-prime shape in terms of its one or two runs. -/
theorem hasLargeShape_iff :
    HasLargeShape p row ↔
      (∃ h : ℕ, h % p = 2 ∧ row ~r range' h (p - 1) (p + 1)) ∨
        ∃ h r : ℕ, h % p = r ∧ 3 ≤ r ∧ r ≤ (p + 3) / 2 ∧
          row ~r (range' h (p - r + 1) (p + 1) ++
            range' (h + p + 3 - 2 * r) (r - 2) (p + 1)) := by
  rfl

/-- Changing the starting point of a cycle preserves its large-prime shape. -/
theorem hasLargeShape_congr {row' : List ℕ} (h : row ~r row') :
    HasLargeShape p row ↔ HasLargeShape p row' := by
  simp only [hasLargeShape_iff, rel_congr_left h]

-- The two starts have the same offset (zero or p) from complementary indices
-- r and p + 3 - r. If the second index is smaller, interchange the runs.
private theorem shape_of_two_runs {r d : ℕ} (hp : 3 < p) (hr : 3 ≤ r) (hrp : r ≤ p)
    (hd : d = 0 ∨ d = p)
    (hrow : row ~r (range' (d + r) (p - r + 1) (p + 1) ++
      range' (d + (p + 3 - r)) (r - 2) (p + 1))) :
    HasLargeShape p row := by
  have hmod (i : ℕ) (hi : i < p) : (d + i) % p = i := by
    rcases hd with rfl | rfl <;> simp [Nat.mod_eq_of_lt hi]
  refine hasLargeShape_iff.mpr (.inr ?_)
  by_cases h : r ≤ (p + 3) / 2
  · refine ⟨d + r, r, hmod r (by omega), hr, h, ?_⟩
    rw [show d + r + p + 3 - 2 * r = d + (p + 3 - r) by omega]
    exact hrow
  · refine ⟨d + (p + 3 - r), p + 3 - r, hmod _ (by omega), by omega, by omega, ?_⟩
    rw [show p - (p + 3 - r) + 1 = r - 2 by omega,
      show d + (p + 3 - r) + p + 3 - 2 * (p + 3 - r) = d + r by omega,
      show p + 3 - r - 2 = p - r + 1 by omega]
    exact hrow.trans isRotated_append

-- In a nonordinary row of weight at least two the last entry returns to k.
-- Rotate it to the front to restore the initial run.
private theorem shape_nonordinary (hp : 3 < p) (hk : 2 ≤ k) (hkp : k ≤ p) :
    HasLargeShape p (range' (k + p + 1) (p - k) (p + 1) ++
      range' (p + 3 - k) (k - 2) (p + 1) ++ [k]) := by
  have hrot := isRotated_concat k (range' (k + p + 1) (p - k) (p + 1) ++
    range' (p + 3 - k) (k - 2) (p + 1))
  by_cases h : k = 2
  · subst k
    refine hasLargeShape_iff.mpr (.inl ?_)
    refine ⟨2, Nat.mod_eq_of_lt (by omega), ?_⟩
    rw [show p - 1 = p - 2 + 1 by omega, range'_succ]
    simpa [Nat.add_assoc] using hrot
  · apply shape_of_two_runs (r := k) (d := 0) hp (by omega) hkp (.inl rfl)
    rw [range'_succ]
    simpa [Nat.add_assoc] using hrot

/-- Every arithmetic row for a prime greater than three has one of the two predicted
shapes up to cyclic permutation, with the smaller start normalized in the two-run case. -/
theorem hasLargeShape_of_largeTable_eq_some (h : largeTable p k ordinary = some row) :
    HasLargeShape p row := by
  obtain ⟨_, hp, hk, hkp, ht⟩ := largeTable_isSome_iff.mp (by rw [h]; rfl)
  unfold largeTable at h
  split_ifs at h <;> simp only [Option.some.injEq] at h <;> subst row
  · refine hasLargeShape_iff.mpr (.inl ⟨p + 2, ?_, .refl _⟩)
    simp [Nat.mod_eq_of_lt (show 2 < p by omega)]
  · refine hasLargeShape_iff.mpr (.inl ?_)
    refine ⟨2 * p + 2, ?_, .refl _⟩
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  · apply shape_of_two_runs (r := k + 1) (d := p) hp (by grind) (by grind) (.inr rfl)
    rw [show p + (k + 1) = k + p + 1 by omega,
      show p - (k + 1) + 1 = p - k by grind,
      show p + (p + 3 - (k + 1)) = 2 * p + 2 - k by omega,
      show k + 1 - 2 = k - 1 by omega]
  · exact shape_nonordinary hp (by grind) (by grind)

end TauCeti.ThetaCycle
