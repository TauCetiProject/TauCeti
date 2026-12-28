/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.Data.Nat.Bit.Pack

/-!
# Tables of permutations

A table of a permutation `σ` of `Fin n` is a natural number whose field `x` of a fixed width is
the number of the point `σ x`. This file computes with permutations through their tables: an
equation between two words in some generators is checked by comparing the tables of the two sides.

The kernel evaluates the table of a word one operation at a time, with arithmetic on numerals.
When the word is applied to every point instead, the kernel unfolds the product and the
permutation at each letter for each point, and multiplies out every power. Here a power `σ ^ k`
takes at most `2 * log₂ k` products of tables, and the kernel can reuse the table of a part that
occurs several times in a word.

The tables are found by instance search. A file with permutations `a` and `b` of `Fin 6156` gives
instances for `a` and `b`, and for `a⁻¹` and `b⁻¹` if they occur in the words, all with the same
three numbers:
```
instance : Equiv.Perm.HasTable 13 76 81 a := .ofPerm a (by decide)
```
If the images of `a` are the fields of a stored number, `HasTable.ofBitField` is faster. Then
`Equiv.Perm.eq_one_of_table (by decide +kernel)` proves that a word is `1`, and
`Equiv.Perm.eq_of_table (by decide +kernel)` that two words are equal.

Instance search gives up on words of more than about `60` letters. For a longer word, give an
instance for a part of it, stated for a definition that stands for that part.

## Main declarations

* `Equiv.Perm.HasTable`: a table of a permutation of `Fin n`, with instances for products, powers,
  commutators and their inverses.
* `Equiv.Perm.HasTable.ofBitField`, `Equiv.Perm.HasTable.ofPerm`: the table of a permutation that
  reads its values from a stored number, and of any permutation from its values.
* `Equiv.Perm.eq_of_table`, `Equiv.Perm.eq_one_of_table`: equality of permutations from their
  tables.
* `Equiv.Perm.table_eq_table_iff`, `Equiv.Perm.table_eq_oneTable_iff`: a permutation determines its
  table, so these criteria are equivalences.
-/

public section

open scoped commutatorElement

namespace Equiv.Perm

variable {w r m n : ℕ}

/-- The table of a product of permutations with tables `T` and `U`. -/
@[expose] def mulTable (w r m T U : ℕ) : ℕ :=
  Nat.force T fun T ↦ Nat.force U fun U ↦
    Nat.packRows w r m fun i ↦ Nat.readField w T (Nat.readField w U i)

/-- The table of the identity. -/
@[expose] def oneTable (w r m : ℕ) : ℕ :=
  Nat.packRows w r m fun i ↦ i

/-- The table of the `k`-th power of a permutation with table `T`, by repeated squaring. The first
argument `l` after `T` bounds the depth of the recursion; the value is meant for `k ≤ l`. -/
@[expose] def powTable (w r m T : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => oneTable w r m
  | l + 1, k =>
    if k = 0 then oneTable w r m else if k = 1 then T else
      Nat.force (powTable w r m T l (k / 2)) fun U ↦
        if k % 2 = 0 then mulTable w r m U U else mulTable w r m (mulTable w r m U U) T

/-- A table of the permutation `σ` of `Fin n`: a natural number whose field `x` of width `w` is
the number of the point `σ x`, with no bits beyond the `n` fields, so that `σ` determines it. The
numbers `r` and `m` with `n = r * m` say how products are written: as `m` rows of `r` fields, best
with `r` and `m` close to each other. They and `w` are found from the permutation, so all the
letters of a word need instances with the same three numbers. -/
class HasTable (w r m : outParam ℕ) (σ : Perm (Fin n)) where
  /-- The table. -/
  table : ℕ
  /-- The table has `m` rows of `r` fields, and the number of a point fits in a field. -/
  size : n = r * m ∧ n ≤ 2 ^ w
  /-- Field `x` of the table is the number of the image of `x`. -/
  bitField_table (x : Fin n) : Nat.bitField w table x = σ x
  /-- The table has no bits beyond its `n` fields. -/
  table_lt : table < 2 ^ (w * n)

attribute [simp] HasTable.bitField_table

namespace HasTable

variable {σ τ : Perm (Fin n)}

private theorem forall_lt_two_pow {f : ℕ → ℕ} (hn : n = r * m ∧ n ≤ 2 ^ w)
    (h : ∀ x : Fin n, f x = σ x) : ∀ i < r * m, f i < 2 ^ w := fun i hi ↦
  h ⟨i, hi.trans_eq hn.1.symm⟩ ▸ (σ _).isLt.trans_le hn.2

private theorem bitField_packRows {f : ℕ → ℕ} (hn : n = r * m ∧ n ≤ 2 ^ w)
    (h : ∀ x : Fin n, f x = σ x) (x : Fin n) : Nat.bitField w (Nat.packRows w r m f) x = σ x := by
  rw [Nat.bitField_packRows (forall_lt_two_pow hn h) (x.isLt.trans_eq hn.1), h]

private theorem packRows_lt {f : ℕ → ℕ} (hn : n = r * m ∧ n ≤ 2 ^ w)
    (h : ∀ x : Fin n, f x = σ x) : Nat.packRows w r m f < 2 ^ (w * n) :=
  (Nat.packRows_lt (forall_lt_two_pow hn h)).trans_eq (by rw [← hn.1])

/-- Field `x` of `oneTable w r m` is `x`. -/
theorem bitField_oneTable (hn : n = r * m ∧ n ≤ 2 ^ w) (x : Fin n) :
    Nat.bitField w (oneTable w r m) x = (1 : Perm (Fin n)) x :=
  bitField_packRows hn (fun _ ↦ rfl) x

/-- The table of the identity has no bits beyond its `n` fields. -/
theorem oneTable_lt (hn : n = r * m ∧ n ≤ 2 ^ w) : oneTable w r m < 2 ^ (w * n) :=
  packRows_lt (σ := 1) hn fun _ ↦ rfl

/-- The fields of `mulTable w r m T U` are the images under `σ * τ`, if those of `T` and `U` are
the images under `σ` and `τ`. -/
theorem bitField_mulTable {T U : ℕ} (hn : n = r * m ∧ n ≤ 2 ^ w)
    (hT : ∀ x : Fin n, Nat.bitField w T x = σ x) (hU : ∀ x : Fin n, Nat.bitField w U x = τ x)
    (x : Fin n) : Nat.bitField w (mulTable w r m T U) x = (σ * τ) x := by
  rw [mulTable, Nat.force_eq, Nat.force_eq]
  exact bitField_packRows hn (fun x ↦ by simp [hU x, hT]) x

/-- The table of a product has no bits beyond its `n` fields. -/
theorem mulTable_lt {T U : ℕ} (hn : n = r * m ∧ n ≤ 2 ^ w)
    (hT : ∀ x : Fin n, Nat.bitField w T x = σ x) (hU : ∀ x : Fin n, Nat.bitField w U x = τ x) :
    mulTable w r m T U < 2 ^ (w * n) := by
  rw [mulTable, Nat.force_eq, Nat.force_eq]
  exact packRows_lt (σ := σ * τ) hn fun x ↦ by simp [hU x, hT]

/-- The fields of `powTable w r m T l k` are the images under `σ ^ k`, if those of `T` are the
images under `σ` and `k ≤ l`. -/
theorem bitField_powTable {T : ℕ} (hn : n = r * m ∧ n ≤ 2 ^ w)
    (hT : ∀ x : Fin n, Nat.bitField w T x = σ x) {l k : ℕ} (hl : k ≤ l) :
    ∀ x : Fin n, Nat.bitField w (powTable w r m T l k) x = (σ ^ k) x := by
  induction l generalizing k with
  | zero =>
    rw [Nat.le_zero.mp hl, pow_zero, powTable]
    exact bitField_oneTable hn
  | succ l ih =>
    simp only [powTable, Nat.force_eq]
    split_ifs with h₀ h₁ h₂
    · rw [h₀, pow_zero]
      exact bitField_oneTable hn
    · rwa [h₁, pow_one]
    all_goals
      have h := ih (k := k / 2) (by omega)
      have hsq := bitField_mulTable hn h h
      rw [← pow_add] at hsq
    · rwa [show k / 2 + k / 2 = k by omega] at hsq
    · have hmul := bitField_mulTable hn hsq hT
      rwa [← pow_succ, show k / 2 + k / 2 + 1 = k by omega] at hmul

/-- The table of a power has no bits beyond its `n` fields. -/
theorem powTable_lt {T : ℕ} (hn : n = r * m ∧ n ≤ 2 ^ w)
    (hT : ∀ x : Fin n, Nat.bitField w T x = σ x) (hT' : T < 2 ^ (w * n)) {l k : ℕ} (hl : k ≤ l) :
    powTable w r m T l k < 2 ^ (w * n) := by
  cases l with
  | zero => exact oneTable_lt hn
  | succ l =>
    have h := bitField_powTable hn hT (l := l) (k := k / 2) (by omega)
    simp only [powTable, Nat.force_eq]
    split_ifs
    · exact oneTable_lt hn
    · exact hT'
    · exact mulTable_lt hn h h
    · exact mulTable_lt hn (bitField_mulTable hn h h) hT

/-- The table of a permutation whose images are given by a function `f` on the numbers of the
points. -/
@[expose, implicit_reducible]
def ofImage (f : ℕ → ℕ) (hn : n = r * m ∧ n ≤ 2 ^ w) (h : ∀ x : Fin n, f x = σ x) :
    HasTable w r m σ where
  table := Nat.packRows w r m f
  size := hn
  -- `by exact`: the exposed body cannot mention a private lemma
  bitField_table := by exact bitField_packRows hn h
  table_lt := by exact packRows_lt hn h

/-- The table of a permutation that reads the image of a point from the field of width `v` of a
stored number `T`. The kernel reads each field by binary arithmetic, without evaluating `σ`. -/
@[expose, implicit_reducible]
def ofBitField (v T : ℕ) [NeZero n] (hn : n = r * m ∧ n ≤ 2 ^ w)
    (h : ∀ x : Fin n, σ x = Fin.ofNat n (Nat.bitField v T x)) : HasTable w r m σ :=
  ofImage (fun i ↦ Nat.mod (Nat.readField v T i) n) hn fun x ↦ by
    rw [h, Fin.val_ofNat, Nat.readField_eq_bitField]
    -- `Nat.mod` is the function behind `%`
    rfl

/-- The table of a permutation from its values. The kernel evaluates `σ` at each point. -/
@[expose, implicit_reducible]
def ofPerm (σ : Perm (Fin n)) [NeZero n] (hn : n = r * m ∧ n ≤ 2 ^ w) : HasTable w r m σ :=
  ofImage (fun i ↦ σ (Fin.ofNat n i)) hn fun x ↦ by simp

/-- A table of `σ` is a table of every permutation equal to `σ`. -/
@[expose, implicit_reducible]
def copy (s : HasTable w r m σ) (h : τ = σ) : HasTable w r m τ where
  table := s.table
  size := s.size
  bitField_table := h ▸ s.bitField_table
  table_lt := s.table_lt

instance [s : HasTable w r m σ] [t : HasTable w r m τ] : HasTable w r m (σ * τ) where
  table := mulTable w r m s.table t.table
  size := s.size
  bitField_table := bitField_mulTable s.size s.bitField_table t.bitField_table
  table_lt := mulTable_lt s.size s.bitField_table t.bitField_table

instance (k : ℕ) [s : HasTable w r m σ] : HasTable w r m (σ ^ k) where
  table := Nat.force s.table fun T ↦ powTable w r m T k k
  size := s.size
  bitField_table := by
    rw [Nat.force_eq]
    exact bitField_powTable s.size s.bitField_table le_rfl
  table_lt := by
    rw [Nat.force_eq]
    exact powTable_lt s.size s.bitField_table s.table_lt le_rfl

instance [s : HasTable w r m σ] : HasTable w r m σ⁻¹⁻¹ :=
  s.copy (inv_inv σ)

instance [HasTable w r m σ⁻¹] [HasTable w r m τ⁻¹] : HasTable w r m (σ * τ)⁻¹ :=
  (inferInstance : HasTable w r m (τ⁻¹ * σ⁻¹)).copy (mul_inv_rev σ τ)

instance (k : ℕ) [HasTable w r m σ⁻¹] : HasTable w r m (σ ^ k)⁻¹ :=
  (inferInstance : HasTable w r m (σ⁻¹ ^ k)).copy (inv_pow σ k).symm

instance [HasTable w r m σ] [HasTable w r m τ] [HasTable w r m σ⁻¹] [HasTable w r m τ⁻¹] :
    HasTable w r m ⁅σ, τ⁆ :=
  (inferInstance : HasTable w r m (σ * τ * σ⁻¹ * τ⁻¹)).copy (commutatorElement_def σ τ)

instance [HasTable w r m σ] [HasTable w r m τ] [HasTable w r m σ⁻¹] [HasTable w r m τ⁻¹] :
    HasTable w r m ⁅σ, τ⁆⁻¹ :=
  (inferInstance : HasTable w r m ⁅τ, σ⁆).copy (commutatorElement_inv σ τ)

/-- A number without bits beyond its `n` fields is the table of `σ` if its fields are the images
under `σ`. -/
theorem table_eq [HasTable w r m σ] {T : ℕ} (hT : ∀ x : Fin n, Nat.bitField w T x = σ x)
    (hT' : T < 2 ^ (w * n)) : table σ = T := by
  refine Nat.eq_of_testBit_eq fun p ↦ ?_
  rcases lt_or_ge p (w * n) with hp | hp
  · -- bit `p` is bit `p % w` of field `p / w`
    have hw : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; simp at hp)
    have h := congrArg (·.testBit (p % w)) <|
      (bitField_table (σ := σ) ⟨p / w, Nat.div_lt_of_lt_mul hp⟩).trans (hT _).symm
    simpa [Nat.testBit_bitField, Nat.mod_lt _ hw, Nat.div_add_mod] using h
  · have hle := Nat.pow_le_pow_right Nat.two_pos hp
    rw [Nat.testBit_lt_two_pow ((table_lt (σ := σ)).trans_le hle),
      Nat.testBit_lt_two_pow (hT'.trans_le hle)]

instance : Subsingleton (HasTable w r m σ) where
  allEq s t := by
    have h : s.table = t.table := s.table_eq t.bitField_table t.table_lt
    cases s
    cases t
    congr

end HasTable

open HasTable

/-- Two permutations with the same table are equal. -/
theorem eq_of_table {r' m' : ℕ} {σ τ : Perm (Fin n)} [HasTable w r m σ] [HasTable w r' m' τ]
    (h : table σ = table τ) : σ = τ :=
  Equiv.ext fun x ↦ Fin.ext <| by rw [← bitField_table, ← bitField_table, h]

/-- Two permutations have the same table exactly if they are equal. -/
theorem table_eq_table_iff {r' m' : ℕ} {σ τ : Perm (Fin n)} [s : HasTable w r m σ]
    [t : HasTable w r' m' τ] : table σ = table τ ↔ σ = τ :=
  ⟨eq_of_table, by rintro rfl; exact s.table_eq t.bitField_table t.table_lt⟩

/-- A permutation is the identity if its table is the table of the identity. -/
theorem eq_one_of_table {σ : Perm (Fin n)} [HasTable w r m σ] (h : table σ = oneTable w r m) :
    σ = 1 :=
  Equiv.ext fun x ↦ Fin.ext <| by rw [← bitField_table, h, bitField_oneTable (size σ)]

/-- The table of a permutation is the table of the identity exactly if it is the identity. -/
theorem table_eq_oneTable_iff {σ : Perm (Fin n)} [HasTable w r m σ] :
    table σ = oneTable w r m ↔ σ = 1 :=
  ⟨eq_one_of_table, by
    rintro rfl
    exact table_eq (bitField_oneTable (size (1 : Perm (Fin n)))) (oneTable_lt (size 1))⟩

end Equiv.Perm
