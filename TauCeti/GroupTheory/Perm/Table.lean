/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.Algebra.Group.End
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
the number of the point `σ x`. The numbers `r` and `m` with `n = r * m` say how products are
written: as `m` rows of `r` fields, best with `r` and `m` close to each other. They and `w` are
found from the permutation, so all the letters of a word need instances with the same three
numbers. -/
class HasTable (w r m : outParam ℕ) (σ : Perm (Fin n)) where
  /-- The table. -/
  table : ℕ
  /-- The table has `m` rows of `r` fields, and the number of a point fits in a field. -/
  size : n = r * m ∧ n ≤ 2 ^ w
  /-- Field `x` of the table is the number of the image of `x`. -/
  bitField_table (x : Fin n) : Nat.bitField w table x = σ x

namespace HasTable

variable {σ τ : Perm (Fin n)}

private theorem bitField_packRows {f : ℕ → ℕ} (hn : n = r * m ∧ n ≤ 2 ^ w)
    (h : ∀ x : Fin n, f x = σ x) (x : Fin n) : Nat.bitField w (Nat.packRows w r m f) x = σ x := by
  have hf (y : Fin n) : f y < 2 ^ w := h y ▸ (σ y).isLt.trans_le hn.2
  rw [Nat.bitField_packRows (fun i hi ↦ hf ⟨i, hi.trans x.isLt⟩) (x.isLt.trans_eq hn.1),
    Nat.mod_eq_of_lt (hf x), h]

private theorem bitField_oneTable (hn : n = r * m ∧ n ≤ 2 ^ w) (x : Fin n) :
    Nat.bitField w (oneTable w r m) x = (1 : Perm (Fin n)) x :=
  bitField_packRows hn (fun _ ↦ rfl) x

private theorem bitField_mulTable {T U : ℕ} (hn : n = r * m ∧ n ≤ 2 ^ w)
    (hT : ∀ x : Fin n, Nat.bitField w T x = σ x) (hU : ∀ x : Fin n, Nat.bitField w U x = τ x)
    (x : Fin n) : Nat.bitField w (mulTable w r m T U) x = (σ * τ) x := by
  rw [mulTable, Nat.force_eq, Nat.force_eq]
  exact bitField_packRows hn (fun x ↦ by simp [hU x, hT]) x

private theorem bitField_powTable {T : ℕ} (hn : n = r * m ∧ n ≤ 2 ^ w)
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

/- The proofs of `bitField_table` below are written `by exact …`: they use private lemmas, which
the exposed bodies cannot mention. -/

/-- The table of a permutation whose images are given by a function `f` on the numbers of the
points. -/
@[expose, implicit_reducible]
def ofImage (f : ℕ → ℕ) (hn : n = r * m ∧ n ≤ 2 ^ w) (h : ∀ x : Fin n, f x = σ x) :
    HasTable w r m σ where
  table := Nat.packRows w r m f
  size := hn
  bitField_table := by exact bitField_packRows hn h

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

instance [s : HasTable w r m σ] [t : HasTable w r m τ] : HasTable w r m (σ * τ) where
  table := mulTable w r m s.table t.table
  size := s.size
  bitField_table := by exact bitField_mulTable s.size s.bitField_table t.bitField_table

instance (k : ℕ) [s : HasTable w r m σ] : HasTable w r m (σ ^ k) where
  table := Nat.force s.table fun T ↦ powTable w r m T k k
  size := s.size
  bitField_table := by
    rw [Nat.force_eq]
    exact bitField_powTable s.size s.bitField_table le_rfl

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
  (inferInstance : HasTable w r m ⁅τ, σ⁆).copy (by simp [commutatorElement_def, mul_assoc])

end HasTable

open HasTable

/-- Two permutations with the same table are equal. -/
theorem eq_of_table {r' m' : ℕ} {σ τ : Perm (Fin n)} [HasTable w r m σ] [HasTable w r' m' τ]
    (h : table σ = table τ) : σ = τ :=
  Equiv.ext fun x ↦ Fin.ext <| by rw [← bitField_table, ← bitField_table, h]

/-- A permutation is the identity if its table is the table of the identity. -/
theorem eq_one_of_table {σ : Perm (Fin n)} [HasTable w r m σ] (h : table σ = oneTable w r m) :
    σ = 1 :=
  Equiv.ext fun x ↦ Fin.ext <| by rw [← bitField_table, h, bitField_oneTable (size σ)]

end Equiv.Perm
