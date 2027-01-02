/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Data.Nat.Bit.Field
public import TauCeti.Data.Nat.Bit.Mod
public import TauCeti.Data.Nat.Bit.Pack
public import TauCeti.Data.Nat.SumRange
import TauCeti.Data.Nat.Digits

/-!
# Packed square matrices with entries modulo `m`

A square matrix of size `n` whose entries are natural numbers less than `m` can be stored in one
natural number: every entry occupies a field of `w` bits, the `n` fields of a row are consecutive,
and so are the `n` rows. This file defines the type `TauCeti.PackedMatrix m n` of such packed
matrices, with a multiplication that is the matrix product over a semiring of characteristic `m`,
and the monoid homomorphism to Mathlib's matrices over any such semiring.

The modulus is nonzero in everything that is proved about entries. The definitions are stated for
every `m`, but for `m = 0` nothing is reduced, a value need not fit in its field, and the packed
number does not determine a table of entries. So the bound `TauCeti.PackedMatrix.entry_lt`, the
other statements on the entries, the monoid structure and the maps to matrices all assume
`NeZero m`, and the descriptions below of entries less than `m` and of fields that do not overflow
are for `m ≠ 0`. Only the lemmas that unfold a definition, and
`TauCeti.PackedMatrix.row_eq_sum`, which writes a row as the word of its entries, hold for every
`m`.

The point is evaluation by the kernel. The product of two matrices of `Matrix (Fin n) (Fin n)
(ZMod m)` is a sum over `Fin n` for each of the `n * n` entries, each term a multiplication in
`ZMod m`; this is far too slow to decide for `n` beyond a few dozen. Here a product `A * B` is
first computed without reduction, as the sum over `j` of `n` products of natural numbers: column `j`
of `A`, with one entry at the start of each row, times the packed row `j` of `B`. The width `w` is
chosen so that `n * (m - 1) ^ 2 < 2 ^ w` (`TauCeti.PackedMatrix.mul_sq_lt_two_pow_width`): no field
overflows into the next one, and field `k` of row `i` of the sum is the sum of the products of the
entries `(i, j)` and `(j, k)`. All `n * n` fields are then reduced modulo `m` at once, by
`Nat.modBitFields`. No step runs over the entries. For `m ≠ 0`, an equation between
words in matrices over `ZMod m` is thus decided by `decide +kernel` on the packed side and
transported along `TauCeti.PackedMatrix.toMatrixHom`, or along `TauCeti.PackedMatrix.toGL` for
invertible matrices.

The definitions that the kernel evaluates apply the binary operations of `ℕ` themselves, such as
`Nat.mul` and `Nat.shiftRight`, and sum with `Nat.sumRange`: the kernel evaluates these on binary
representations in one step, where notation has to be unfolded first. A product of two matrices of
size `133` modulo `5` takes the kernel about a twentieth of a second in this form. Reasoning does
not see these forms: the lemmas
`TauCeti.PackedMatrix.pack_def`, `TauCeti.PackedMatrix.pack_eq_sum`, `TauCeti.PackedMatrix.row_def`,
`TauCeti.PackedMatrix.entry_def`, `TauCeti.PackedMatrix.mul_def` and
`TauCeti.PackedMatrix.one_def` restate them with sums over `Finset.range n` and `Nat.bitField`.

For `m = 2` the type `TauCeti.BitMatrix` is more efficient: it stores one bit for each entry and
adds by exclusive-or.

## Main definitions

* `TauCeti.PackedMatrix`: square matrices with entries modulo `m` packed in a natural number, with
  decidable equality, and a monoid for `m ≠ 0`.
* `TauCeti.PackedMatrix.ofFn`: the packed matrix with given entries, reduced modulo `m`.
* `TauCeti.PackedMatrix.ofNat`: the packed matrix whose entries are, for `m ≠ 0`, the digits in
  base `m` of a natural number.
* `TauCeti.PackedMatrix.entry`: the entries of a packed matrix, as natural numbers; they are less
  than `m` for `m ≠ 0`.
* `TauCeti.PackedMatrix.toMatrix`, `TauCeti.PackedMatrix.toMatrixHom`: the matrix of a packed
  matrix, as a function and, over a semiring of characteristic `m ≠ 0`, as a monoid homomorphism.
* `TauCeti.PackedMatrix.toGL`: the induced homomorphism from the invertible packed matrices to the
  general linear group, for `m ≠ 0`.

## Main results

All of these assume `m ≠ 0`, as an instance of `NeZero m`.

* `TauCeti.PackedMatrix.entry_ofFn`, `TauCeti.PackedMatrix.entry_ofNat`: the entries of the packed
  matrices `ofFn m n f` and `ofNat m n M`.
* `TauCeti.PackedMatrix.entry_mul`: the entries of a packed product are the sums
  `∑ j, A.entry i j * B.entry j k`, reduced modulo `m`.
* `TauCeti.PackedMatrix.toMatrix_mul`, `TauCeti.PackedMatrix.toMatrix_one`: the packed product and
  unit are the matrix product and the identity matrix.
* `TauCeti.PackedMatrix.toMatrix_injective`, `TauCeti.PackedMatrix.toGL_injective`: a packed matrix
  is determined by its matrix over a ring of characteristic `m`.
-/

public section

namespace TauCeti

namespace PackedMatrix

variable {m n : ℕ}

/-! ### The packed number of a table of entries -/

/-- **The width in bits of the field of one entry** of a packed matrix of size `n` with entries
modulo `m`: the least `w` with `n * (m - 1) ^ 2 < 2 ^ w` if that product is positive, and `1`
otherwise. A sum of `n` products of two numbers less than `m` then fits in one field. -/
@[expose]
def width (m n : ℕ) : ℕ :=
  Nat.log2 (n * (m - 1) ^ 2) + 1

/-- A sum of `n` products of two numbers less than `m` fits in a field of `width m n` bits. -/
theorem mul_sq_lt_two_pow_width (m n : ℕ) : n * (m - 1) ^ 2 < 2 ^ width m n :=
  Nat.lt_log2_self

/-- A number less than `m` fits in a field of `width m n` bits, for `n ≠ 0`. -/
theorem lt_two_pow_width {x : ℕ} (hn : n ≠ 0) (hx : x < m) : x < 2 ^ width m n := by
  refine lt_of_le_of_lt ?_ (mul_sq_lt_two_pow_width m n)
  have h1 : x ≤ m - 1 := by omega
  exact (h1.trans (Nat.le_self_pow two_ne_zero _)).trans
    (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hn))

/-- **The packed number of the table `f`**, with the values reduced modulo `m`: row `i < n` is the
number with `f i k % m` in the bits `width m n * k` to `width m n * k + width m n - 1` for `k < n`,
and the rows are placed one after the other, row `i` in the bits from `width m n * n * i` on.
This describes the case `m ≠ 0`: for `m = 0` the values are not reduced, and a value that does not
fit in its field of one bit carries into the next fields. The operations of `ℕ` are applied
without notation, which costs the kernel fewer reduction steps; `pack_def` and `pack_eq_sum` are
the forms to reason with. -/
@[expose]
def pack (m n : ℕ) (f : ℕ → ℕ → ℕ) : ℕ :=
  Nat.packRow (Nat.mul (width m n) n) (fun i ↦
    Nat.packRow (width m n) (fun k ↦ Nat.mod (f i k) m) n) n

/-- The packed number of a table is the row (`Nat.packRow`) of its packed rows. -/
protected theorem pack_def (m n : ℕ) (f : ℕ → ℕ → ℕ) :
    pack m n f = Nat.packRow (width m n * n) (fun i ↦
      Nat.packRow (width m n) (fun k ↦ f i k % m) n) n :=
  -- `pack` applies the functions `Nat.mul` and `Nat.mod` themselves, which are the operations `*`
  -- and `%` of `ℕ` by unfolding the instances.
  (rfl)

/-- The packed number of a table, as the value of the word of its rows in base
`2 ^ (width m n * n)`, each row the value of the word of its reduced entries in base
`2 ^ width m n`. -/
theorem pack_eq_sum (m n : ℕ) (f : ℕ → ℕ → ℕ) :
    pack m n f = ∑ i ∈ Finset.range n,
      (∑ k ∈ Finset.range n, f i k % m * (2 ^ width m n) ^ k) * (2 ^ (width m n * n)) ^ i := by
  simp only [PackedMatrix.pack_def, Nat.packRow_eq_sum]

/-- The packed number depends only on the values `f i k` modulo `m` for `i, k < n`. -/
theorem pack_congr {f g : ℕ → ℕ → ℕ} (h : ∀ i < n, ∀ k < n, f i k % m = g i k % m) :
    pack m n f = pack m n g := by
  rw [pack_eq_sum, pack_eq_sum]
  refine Finset.sum_congr rfl fun i hi ↦ congrArg (· * _) (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [h i (Finset.mem_range.1 hi) k (Finset.mem_range.1 hk)]

end PackedMatrix

/-- A square matrix of size `n` with entries in `{0, …, m - 1}`, packed in a natural number: the
entry in row `i` and column `k` is field `k` of row `i` of `toNat`, where a row has
`PackedMatrix.width m n * n` bits and a field has `PackedMatrix.width m n` bits.

This is the meaning of the type for `m ≠ 0`, where the entries are less than `m`
(`PackedMatrix.entry_lt`) and determine the packed matrix (`PackedMatrix.ext_of_entry`), and where
the packed matrices form a monoid. The type is defined for `m = 0` as well, but then the packed
table is not reduced, its values can overflow their fields, and nothing is proved about the
entries. -/
@[ext]
structure PackedMatrix (m n : ℕ) where
  /-- The packed entries: `PackedMatrix.entry` reads the entry in row `i` and column `k`. -/
  toNat : ℕ
  /-- The packed number is the packed number of a table of entries. For `m ≠ 0` this says that its
  fields hold numbers less than `m` and that it has no bits beyond the `n * n` fields; for `m = 0`
  the table is not reduced, and neither holds in general. -/
  exists_pack_eq : ∃ f, PackedMatrix.pack m n f = toNat

namespace PackedMatrix

variable {m n : ℕ} {R : Type*}

/-- Equality of packed matrices is decided on the packed numbers, by one comparison of natural
numbers. -/
instance : DecidableEq (PackedMatrix m n) := fun A B ↦
  decidable_of_iff (A.toNat = B.toNat) PackedMatrix.ext_iff.symm

/-- **The packed matrix with the entries `f i k % m`** for `i, k < n`. These are its entries for
`m ≠ 0` (`entry_ofFn`); for `m = 0` it is the packed number of the unreduced table, whose values
need not fit in their fields. -/
@[expose]
def ofFn (m n : ℕ) (f : ℕ → ℕ → ℕ) : PackedMatrix m n :=
  ⟨pack m n f, f, rfl⟩

/-- The packed number of `ofFn m n f` is the packed number of the table `f`. -/
@[simp]
theorem toNat_ofFn (m n : ℕ) (f : ℕ → ℕ → ℕ) : (ofFn m n f).toNat = pack m n f :=
  (rfl)

/-- Every packed matrix is `ofFn m n f` for some table `f`. -/
theorem exists_eq_ofFn (A : PackedMatrix m n) : ∃ f, A = ofFn m n f :=
  A.exists_pack_eq.imp fun _ hf ↦ PackedMatrix.ext hf.symm

/-- The packed matrix `ofFn m n f` depends only on the values `f i k` modulo `m` for `i, k < n`. -/
theorem ofFn_congr {f g : ℕ → ℕ → ℕ} (h : ∀ i < n, ∀ k < n, f i k % m = g i k % m) :
    ofFn m n f = ofFn m n g :=
  PackedMatrix.ext (pack_congr h)

/-! ### Rows and entries -/

/-- **Row `i` of a packed matrix**, as the natural number whose field `k` of `width m n` bits is
the entry in row `i` and column `k`: field `i` of `width m n * n` bits of the packed number. The
operations of `ℕ` are applied without notation, for the kernel; `row_def` is the form to reason
with. -/
@[expose]
def row (A : PackedMatrix m n) (i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight A.toNat (Nat.mul (Nat.mul (width m n) n) i))
    (Nat.pow 2 (Nat.mul (width m n) n))

/-- **The entry in row `i` and column `k` of a packed matrix**: field `k` of `width m n` bits of
row `i`, a natural number that is less than `m` when `m ≠ 0` (`entry_lt`). For `m = 0` it is only
less than `2 ^ width m n = 2`. The operations of `ℕ` are applied without
notation, for the kernel; `entry_def` is the form to reason with. -/
@[expose]
def entry (A : PackedMatrix m n) (i k : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight (A.row i) (Nat.mul (width m n) k)) (Nat.pow 2 (width m n))

/-- Row `i` of a packed matrix is field `i` of `width m n * n` bits of its packed number. -/
theorem row_def (A : PackedMatrix m n) (i : ℕ) :
    A.row i = Nat.bitField (width m n * n) A.toNat i := by
  -- `row` applies the functions `Nat.mod`, `Nat.shiftRight`, `Nat.mul` and `Nat.pow` themselves,
  -- which are the operations `%`, `>>>`, `*` and `^` of `ℕ` by unfolding the instances. No lemma
  -- rewrites `Nat.mod a b` to `a % b`, so `change` restates the definition in notation.
  change A.toNat >>> (width m n * n * i) % 2 ^ (width m n * n) = _
  rw [Nat.bitField]

/-- The entry in row `i` and column `k` is field `k` of `width m n` bits of row `i`. -/
theorem entry_def (A : PackedMatrix m n) (i k : ℕ) :
    A.entry i k = Nat.bitField (width m n) (A.row i) k := by
  -- `entry` applies the functions `Nat.mod`, `Nat.shiftRight`, `Nat.mul` and `Nat.pow` themselves,
  -- which are the operations `%`, `>>>`, `*` and `^` of `ℕ` by unfolding the instances. No lemma
  -- rewrites `Nat.mod a b` to `a % b`, so `change` restates the definition in notation.
  change A.row i >>> (width m n * k) % 2 ^ width m n = _
  rw [Nat.bitField]

/-- Row `i` of a packed matrix is the value of the word of its entries in base
`2 ^ width m n`. -/
theorem row_eq_sum (A : PackedMatrix m n) (i : ℕ) :
    A.row i = ∑ k ∈ Finset.range n, A.entry i k * (2 ^ width m n) ^ k := by
  simp only [entry_def]
  rw [← Nat.packRow_eq_sum, Nat.packRow_bitField (A.row_def i ▸ Nat.bitField_lt _ _ i)]

section NeZero

variable [NeZero m]

/-- Row `i < n` of `ofFn m n f` is the value of the word of the reduced entries `f i k % m` in
base `2 ^ width m n`, and the rows from `n` on are zero. -/
theorem row_ofFn (f : ℕ → ℕ → ℕ) (i : ℕ) :
    (ofFn m n f).row i =
      if i < n then ∑ k ∈ Finset.range n, f i k % m * (2 ^ width m n) ^ k else 0 := by
  rw [row_def, toNat_ofFn, PackedMatrix.pack_def, Nat.bitField_packRow, Nat.packRow_eq_sum]
  exact fun j _ ↦ Nat.packRow_lt fun k _ ↦
    lt_two_pow_width (by omega) (Nat.mod_lt _ (NeZero.pos m))

/-- **The entries of `ofFn m n f`** are the values of `f` reduced modulo `m`, and zero outside the
square. -/
@[simp]
theorem entry_ofFn (f : ℕ → ℕ → ℕ) (i k : ℕ) :
    (ofFn m n f).entry i k = if i < n ∧ k < n then f i k % m else 0 := by
  rw [entry_def, row_ofFn]
  by_cases hi : i < n
  · rw [ite_eq_left hi, ← Nat.packRow_eq_sum, Nat.bitField_packRow fun k _ ↦
      lt_two_pow_width (by omega) (Nat.mod_lt _ (NeZero.pos m))]
    simp [hi]
  · simp [hi]

/-- The entries of a packed matrix with entries modulo `m` are less than `m`. -/
theorem entry_lt (A : PackedMatrix m n) (i k : ℕ) : A.entry i k < m := by
  obtain ⟨f, rfl⟩ := A.exists_eq_ofFn
  rw [entry_ofFn]
  split_ifs
  · exact Nat.mod_lt _ (NeZero.pos m)
  · exact NeZero.pos m

/-- Outside the square of the indices less than `n`, the entries of a packed matrix are zero. -/
theorem entry_eq_zero (A : PackedMatrix m n) {i k : ℕ} (h : ¬(i < n ∧ k < n)) :
    A.entry i k = 0 := by
  obtain ⟨f, rfl⟩ := A.exists_eq_ofFn
  rw [entry_ofFn, ite_eq_right h]

/-- A packed matrix is the packed matrix of its entries. -/
@[simp]
theorem ofFn_entry (A : PackedMatrix m n) : ofFn m n A.entry = A := by
  obtain ⟨f, rfl⟩ := A.exists_eq_ofFn
  refine ofFn_congr fun i hi k hk ↦ ?_
  rw [entry_ofFn, ite_eq_left ⟨hi, hk⟩, Nat.mod_mod]

/-- Two packed matrices with the same entries in the square are equal. -/
theorem ext_of_entry {A B : PackedMatrix m n}
    (h : ∀ i < n, ∀ k < n, A.entry i k = B.entry i k) : A = B := by
  rw [← ofFn_entry A, ← ofFn_entry B]
  exact ofFn_congr fun i hi k hk ↦ by rw [h i hi k hk]

end NeZero

/-! ### Matrices given by their digits in base `m` -/

/-- **The packed matrix whose entries are the digits of `M` in base `m`**: for `m ≠ 0`, the entry
in row `i` and column `k` is digit `n * i + k` (`entry_ofNat`). For the kernel, the digit is read
from the number formed by the `n` digits of row `i`, which is much smaller than `M`, and the
operations of `ℕ` are applied without notation. -/
@[expose]
def ofNat (m n M : ℕ) : PackedMatrix m n :=
  ofFn m n fun i k ↦
    Nat.div (Nat.mod (Nat.div M (Nat.pow (Nat.pow m n) i)) (Nat.pow m n)) (Nat.pow m k)

/-- **The entries of `ofNat m n M`** are the digits of `M` in base `m`: the entry in row `i` and
column `k` is digit `n * i + k`. -/
@[simp]
theorem entry_ofNat [NeZero m] (M i k : ℕ) :
    (ofNat m n M).entry i k = if i < n ∧ k < n then M / m ^ (n * i + k) % m else 0 := by
  -- `ofNat` applies the functions `Nat.div`, `Nat.mod` and `Nat.pow` themselves, which are the
  -- operations `/`, `%` and `^` of `ℕ` by unfolding the instances. No lemma rewrites `Nat.div a b`
  -- to `a / b` or `Nat.mod a b` to `a % b`, so `change` restates the definition in notation.
  change (ofFn m n fun i k ↦ M / (m ^ n) ^ i % m ^ n / m ^ k).entry i k = _
  rw [entry_ofFn]
  split_ifs with h
  · -- Digit `k` of the `n` digits of row `i` is digit `n * i + k` of `M`.
    exact Nat.div_pow_pow_mod_pow_div_pow_mod m M i h.2
  · rfl

/-! ### The product and the unit -/

/-- A sum of `n` products of entries fits in a field: each of them is at most `(m - 1) ^ 2`. -/
private theorem sum_entry_mul_entry_lt [NeZero m] (A B : PackedMatrix m n) (i k : ℕ) :
    ∑ j ∈ Finset.range n, A.entry i j * B.entry j k < 2 ^ width m n := by
  refine lt_of_le_of_lt ?_ (mul_sq_lt_two_pow_width m n)
  have hle : ∀ j ∈ Finset.range n, A.entry i j * B.entry j k ≤ (m - 1) ^ 2 := fun j _ ↦ by
    have h1 := A.entry_lt i j
    have h2 := B.entry_lt j k
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  simpa using Finset.sum_le_card_nsmul _ _ _ hle

/-- Row `i` of a product before the reduction is the word, in base `2 ^ width m n`, of the sums of
products of entries. -/
private theorem sum_entry_mul_row (A B : PackedMatrix m n) (i : ℕ) :
    ∑ j ∈ Finset.range n, A.entry i j * B.row j = ∑ k ∈ Finset.range n,
      (∑ j ∈ Finset.range n, A.entry i j * B.entry j k) * (2 ^ width m n) ^ k := by
  simp only [row_eq_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- **The packed number of the product**, for `m ≠ 0` (`mulNat_eq_pack`). Column `j` of `A`, with
its entries in the first fields of the rows, times row `j` of `B` is the table of the products of
the entries `(i, j)` of `A` and `(j, k)` of `B`. The sum of these `n` products of numbers is thus
the packed table of the unreduced entries of the product, and `Nat.modBitFields` reduces all of
them at once. The operations of `ℕ` are applied without notation, for the kernel. -/
@[expose]
def mulNat (A B : PackedMatrix m n) : ℕ :=
  Nat.modBitFields (width m n) m (Nat.mul n n)
    (Nat.sumRange (fun j ↦
      Nat.mul (Nat.bitFieldStripe (width m n) n j n A.toNat) (B.row j)) n)

/-- For `m ≠ 0`, the number `mulNat A B` is the packed number of the table whose row `i` consists
of the `n` fields of the sum of the products of the entry `(i, j)` of `A` and row `j` of `B`. -/
theorem mulNat_eq_pack [NeZero m] (A B : PackedMatrix m n) :
    mulNat A B = pack m n fun i k ↦
      Nat.bitField (width m n) (∑ j ∈ Finset.range n, A.entry i j * B.row j) k := by
  set w := width m n
  set r : ℕ → ℕ := fun i ↦ ∑ j ∈ Finset.range n, A.entry i j * B.row j
  -- No row of the unreduced product overflows into the next one.
  have hr : ∀ i < n, r i < 2 ^ (w * n) := fun i _ ↦ by
    simp only [r]
    rw [sum_entry_mul_row, pow_mul]
    exact Nat.sum_range_mul_pow_lt fun k _ ↦ sum_entry_mul_entry_lt A B i k
  have hlt : Nat.packRow (w * n) r n < 2 ^ (w * (n * n)) := by
    rw [← mul_assoc]
    exact Nat.packRow_lt hr
  have hsum : ∑ j ∈ Finset.range n, Nat.bitFieldStripe w n j n A.toNat * B.row j =
      Nat.packRow (w * n) r n := by
    rw [Nat.packRow_eq_sum, Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    rw [Nat.bitFieldStripe_eq_packRow w (Nat.ne_zero_of_lt hj'), Nat.packRow_eq_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [entry_def, A.row_def, Nat.bitField_bitField_mul _ _ i hj', mul_right_comm]
  -- `mulNat` applies the operations of `ℕ` themselves; `change` restores the notation.
  change Nat.modBitFields w m (n * n)
    (Nat.sumRange (fun j ↦ Nat.bitFieldStripe w n j n A.toNat * B.row j) n) = _
  rw [Nat.sumRange_eq_sum_range, hsum, Nat.modBitFields_eq_packRow w m hlt,
    ← Nat.packRows_eq_packRow, Nat.packRows_def, pack_eq_sum]
  simp only [Nat.packRow_eq_sum (w * n) _ n, Nat.packRow_eq_sum w _ n]
  refine Finset.sum_congr rfl fun i hi ↦ congrArg (· * _) (Finset.sum_congr rfl fun k hk ↦ ?_)
  rw [← Nat.packRow_eq_sum, ← Nat.bitField_bitField_mul w _ i (Finset.mem_range.1 hk),
    Nat.bitField_packRow hr, ite_eq_left (Finset.mem_range.1 hi)]

/-- The product of packed matrices. For `m ≠ 0` it is computed as one table, `mulNat A B`, with `n`
products of large numbers and a reduction of all entries at once. For `m = 0` the rows of this
table could overflow into each other, so there each row is computed by itself, and the entry
`(i, k)` is read from the sum of the products of the entries `(i, j)` of `A` and the rows `j` of
`B`. This formula describes the product for every `m` (`PackedMatrix.mul_def`), but for `m = 0`
fields can overflow and it is not a matrix product; the entries of the product (`entry_mul`) and
the monoid structure are for `m ≠ 0` only. -/
instance : Mul (PackedMatrix m n) where
  mul A B :=
    if h : m = 0 then
      ofFn m n fun i k ↦ Nat.mod
        (Nat.shiftRight (Nat.sumRange (fun j ↦ Nat.mul (A.entry i j) (B.row j)) n)
          (Nat.mul (width m n) k))
        (Nat.pow 2 (width m n))
    else
      have : NeZero m := ⟨h⟩
      ⟨mulNat A B, _, (mulNat_eq_pack A B).symm⟩

/-- The packed identity matrix: the table with `1` on the diagonal and `0` elsewhere, reduced
modulo `m`. Its entries are computed for `m ≠ 0` (`entry_one`), and it is the unit of the monoid
of packed matrices for `m ≠ 0`. -/
instance : One (PackedMatrix m n) where
  one := ofFn m n fun i k ↦ if i = k then 1 else 0

/-- For `m ≠ 0`, the packed number of a product is `mulNat A B`, the number that the kernel
computes. -/
theorem toNat_mul [NeZero m] (A B : PackedMatrix m n) : (A * B).toNat = mulNat A B :=
  -- The instance `Mul` is a case distinction on `m = 0`. Unfolding it makes `A * B` a `dite`, and
  -- `dite_eq_right` selects the case `m ≠ 0`, a structure with the packed number `mulNat A B`.
  congrArg toNat (dite_eq_right (NeZero.ne m))

/-- The product unfolded: the entry `(i, k)` is field `k` of `width m n` bits of the sum over `j`
of the products of the entry `(i, j)` of the left factor and row `j` of the right factor, reduced
modulo `m`. -/
protected theorem mul_def (A B : PackedMatrix m n) :
    A * B = ofFn m n fun i k ↦
      Nat.bitField (width m n) (∑ j ∈ Finset.range n, A.entry i j * B.row j) k := by
  by_cases h : m = 0
  · -- The instance `Mul` is a case distinction on `m = 0`. Unfolding it makes `A * B` a `dite`, and
    -- `dite_eq_left` selects the case `m = 0`.
    refine (dite_eq_left h).trans ?_
    -- The product is defined with the functions `Nat.mul`, `Nat.mod`, `Nat.pow` and
    -- `Nat.shiftRight` themselves, which are the operations `*`, `%`, `^` and `>>>` of `ℕ` by
    -- unfolding the instances. No lemma rewrites `Nat.mod a b` to `a % b`, so `change` restates
    -- the product in notation, for the rewriting below.
    change ofFn m n (fun i k ↦
      Nat.sumRange (fun j ↦ A.entry i j * B.row j) n >>> (width m n * k) % 2 ^ width m n) = _
    simp only [Nat.sumRange_eq_sum_range, Nat.bitField]
  · have : NeZero m := ⟨h⟩
    exact PackedMatrix.ext (by rw [toNat_mul, mulNat_eq_pack, toNat_ofFn])

/-- The unit unfolded: the entries are `1` on the diagonal and `0` elsewhere, reduced modulo
`m`. -/
protected theorem one_def : (1 : PackedMatrix m n) = ofFn m n fun i k ↦ if i = k then 1 else 0 :=
  (rfl)

section NeZero

variable [NeZero m]

/-- **The entries of a packed product**: the entry `(i, k)` of `A * B` is the sum over `j < n` of
the products of the entries `(i, j)` of `A` and `(j, k)` of `B`, reduced modulo `m`. -/
@[simp]
theorem entry_mul (A B : PackedMatrix m n) (i k : ℕ) :
    (A * B).entry i k = (∑ j ∈ Finset.range n, A.entry i j * B.entry j k) % m := by
  by_cases h : i < n ∧ k < n
  swap
  · -- Outside the square both sides vanish.
    have hzero : ∑ j ∈ Finset.range n, A.entry i j * B.entry j k = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rcases not_and_or.1 h with hi | hk
        · rw [A.entry_eq_zero fun h ↦ hi h.1, zero_mul]
        · rw [B.entry_eq_zero fun h ↦ hk h.2, mul_zero]
    rw [(A * B).entry_eq_zero h, hzero, Nat.zero_mod]
  rw [PackedMatrix.mul_def, entry_ofFn, ite_eq_left h, Nat.bitField_eq_div_mod, pow_mul]
  congr 1
  rw [sum_entry_mul_row, Nat.sum_range_mul_pow_div_pow_mod
    fun l _ ↦ sum_entry_mul_entry_lt A B i l, ite_eq_left h.2]

/-- The entries of the packed unit. -/
@[simp]
theorem entry_one (i k : ℕ) :
    (1 : PackedMatrix m n).entry i k =
      if i < n ∧ k < n then (if i = k then 1 else 0) % m else 0 := by
  rw [PackedMatrix.one_def, entry_ofFn]

end NeZero

/-! ### The matrix of a packed matrix -/

/-- **The matrix of a packed matrix**, over any type with natural-number literals: the entry in
row `i` and column `j` is the entry `A.entry i j`, a natural number that is less than `m` when
`m ≠ 0`. The definition makes sense for every `m`; that it respects products and units is proved
for `m ≠ 0` over a semiring of characteristic `m`, and that it is injective when addition is
moreover cancellative. -/
def toMatrix (R : Type*) [NatCast R] (A : PackedMatrix m n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (A.entry i j : R)

/-- The entries of the matrix of a packed matrix. -/
@[simp]
theorem toMatrix_apply [NatCast R] (A : PackedMatrix m n) (i j : Fin n) :
    toMatrix R A i j = (A.entry i j : R) :=
  (rfl)

section NeZero

variable [NeZero m]

/-- The entries of the matrix of `ofFn m n f` are the values of `f`, in characteristic `m`. -/
theorem toMatrix_ofFn_apply [AddMonoidWithOne R] [CharP R m] (f : ℕ → ℕ → ℕ) (i j : Fin n) :
    toMatrix R (ofFn m n f) i j = (f i j : R) := by
  rw [toMatrix_apply, entry_ofFn, ite_eq_left ⟨i.isLt, j.isLt⟩, ← CharP.cast_eq_mod]

/-- The entries of the matrix of `ofNat m n M` are the digits of `M` in base `m`. -/
theorem toMatrix_ofNat_apply [NatCast R] (M : ℕ) (i j : Fin n) :
    toMatrix R (ofNat m n M) i j = ((M / m ^ (n * i + j) % m : ℕ) : R) := by
  rw [toMatrix_apply, entry_ofNat, ite_eq_left ⟨i.isLt, j.isLt⟩]

/-- The packed unit is the identity matrix. -/
@[simp]
theorem toMatrix_one [AddMonoidWithOne R] [CharP R m] : toMatrix R (1 : PackedMatrix m n) = 1 := by
  ext i j
  rw [PackedMatrix.one_def, toMatrix_ofFn_apply, Matrix.one_apply]
  simp [Fin.ext_iff]

/-- **The packed product is the matrix product** over a semiring of characteristic `m`. -/
@[simp]
theorem toMatrix_mul [NonAssocSemiring R] [CharP R m] (A B : PackedMatrix m n) :
    toMatrix R (A * B) = toMatrix R A * toMatrix R B := by
  ext i k
  rw [toMatrix_apply, entry_mul, ← CharP.cast_eq_mod, Matrix.mul_apply,
    Finset.sum_range]
  simp

/-- A packed matrix is determined by its matrix over an additive monoid with one of
characteristic `m` in which addition is cancellative, for instance a ring of characteristic `m`. -/
theorem toMatrix_injective [AddMonoidWithOne R] [IsRightCancelAdd R] [CharP R m] :
    Function.Injective (toMatrix R : PackedMatrix m n → Matrix (Fin n) (Fin n) R) := by
  intro A B h
  refine ext_of_entry fun i hi k hk ↦ ?_
  exact CharP.natCast_injOn_Iio R m (A.entry_lt i k) (B.entry_lt i k)
    (congrFun (congrFun h ⟨i, hi⟩) ⟨k, hk⟩)

/-- Two packed matrices have the same matrix over a ring of characteristic `m`, or any additive
monoid with one of characteristic `m` in which addition is cancellative, exactly when they are
equal. -/
@[simp]
theorem toMatrix_inj [AddMonoidWithOne R] [IsRightCancelAdd R] [CharP R m]
    {A B : PackedMatrix m n} : toMatrix R A = toMatrix R B ↔ A = B :=
  toMatrix_injective.eq_iff

/-- Swapping the two indices of the entry function of a packed matrix transposes its matrix, in
characteristic `m`. -/
theorem toMatrix_ofFn_swap [AddMonoidWithOne R] [CharP R m] (f : ℕ → ℕ → ℕ) :
    toMatrix R (ofFn m n fun i k ↦ f k i) = (toMatrix R (ofFn m n f)).transpose := by
  ext i k
  rw [Matrix.transpose_apply, toMatrix_ofFn_apply, toMatrix_ofFn_apply]

/-- A packed matrix with a packed left inverse is invertible over a commutative ring of
characteristic `m`. -/
theorem isUnit_toMatrix_of_mul_eq_one [CommRing R] [CharP R m] {g B : PackedMatrix m n}
    (h : g * B = 1) : IsUnit (toMatrix R B) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse (B := toMatrix R g) (by
    rw [← toMatrix_mul, h, toMatrix_one]))

/-! ### The monoid of packed matrices -/

/-- Packed matrices modulo `m ≠ 0` form a monoid under the packed product. The laws are those of
the matrices over `ZMod m`, to which the packed matrices map injectively. -/
instance : Monoid (PackedMatrix m n) where
  mul_assoc A B C := toMatrix_injective (R := ZMod m) (by simp only [toMatrix_mul, mul_assoc])
  one_mul A := toMatrix_injective (R := ZMod m) (by simp only [toMatrix_mul, toMatrix_one, one_mul])
  mul_one A := toMatrix_injective (R := ZMod m) (by simp only [toMatrix_mul, toMatrix_one, mul_one])

/-- **The matrix of a packed matrix as a monoid homomorphism**, over a semiring of characteristic
`m ≠ 0`. -/
def toMatrixHom (R : Type*) [Semiring R] [CharP R m] :
    PackedMatrix m n →* Matrix (Fin n) (Fin n) R where
  toFun := toMatrix R
  map_one' := toMatrix_one
  map_mul' := toMatrix_mul

/-- The homomorphism `toMatrixHom` is the function `toMatrix`. -/
@[simp]
theorem coe_toMatrixHom [Semiring R] [CharP R m] :
    ⇑(toMatrixHom R : PackedMatrix m n →* Matrix (Fin n) (Fin n) R) = toMatrix R :=
  (rfl)

/-- The matrix of a power of a packed matrix. -/
@[simp]
theorem toMatrix_pow [Semiring R] [CharP R m] (A : PackedMatrix m n) (k : ℕ) :
    toMatrix R (A ^ k) = toMatrix R A ^ k :=
  map_pow (toMatrixHom R) A k

/-- **The invertible matrix of an invertible packed matrix**: the homomorphism from the units of
the packed matrices to the general linear group over a semiring of characteristic `m ≠ 0`. -/
def toGL (R : Type*) [Semiring R] [CharP R m] : (PackedMatrix m n)ˣ →* GL (Fin n) R :=
  Units.map (toMatrixHom R)

/-- The underlying matrix of `toGL R u` is the matrix of the packed matrix `u`. -/
@[simp]
theorem coe_toGL [Semiring R] [CharP R m] (u : (PackedMatrix m n)ˣ) :
    (toGL R u : Matrix (Fin n) (Fin n) R) = toMatrix R (u : PackedMatrix m n) :=
  (rfl)

/-- An invertible packed matrix is determined by its invertible matrix, over a ring of
characteristic `m` or any semiring of characteristic `m` in which addition is cancellative. -/
theorem toGL_injective [Semiring R] [IsRightCancelAdd R] [CharP R m] :
    Function.Injective (toGL R : (PackedMatrix m n)ˣ → GL (Fin n) R) :=
  Units.map_injective toMatrix_injective

end NeZero

end PackedMatrix

end TauCeti
