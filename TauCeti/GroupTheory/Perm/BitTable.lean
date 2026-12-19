/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.GroupTheory.Perm.Basic
public import TauCeti.Data.Nat.Bit.Field

/-!
# Bit-table encoded permutations of `Fin n`

A function `Fin n → Fin n` can be stored in a single natural number `N` as an array of `w`-bit
fields, with the value at `i` occupying bits `w * i` to `w * i + w - 1` (for example, a table `l`
of values below `2 ^ w` is encoded as `Nat.ofDigits (2 ^ w) l`). `TauCeti.bitTableApply` reads
that field with `Nat.readField` and reduces it modulo `n` with `Nat.mod`, both of which the kernel
evaluates directly on literals.

`Equiv.Perm.ofBitTables` turns a pair of encoded forward and inverse tables into a permutation of
`Fin n` once the inverse table is a left inverse to the forward table (the right-inverse condition
follows automatically by finiteness, via `Equiv.ofLeftInverseOfCardLE`), and falls back to `1`
otherwise.

## Main declarations

* `TauCeti.bitTableApply`: evaluation of a function `Fin n → Fin n` encoded in `w`-bit fields.
* `TauCeti.val_bitTableApply`: its underlying natural number in terms of `Nat.bitField`.
* `Equiv.Perm.ofBitTables`: the permutation of `Fin n` built from encoded forward and inverse
  tables, or `1` when the inverse condition fails.
* `Equiv.Perm.ofBitTables_apply`, `Equiv.Perm.ofBitTables_symm_apply`: evaluation of `ofBitTables`
  and its inverse under the left-inverse hypothesis.
* `Equiv.Perm.ofBitTables_eq_one_of_not_leftInverse`: the fallback to `1` when the left-inverse
  condition fails.
-/

public section

namespace TauCeti

/-- Evaluate the function `Fin n → Fin n` whose table of values is encoded by `N` in `w`-bit
fields: the image of `i` is `Nat.readField w N i.val`, reduced modulo `n`. A list `l` of values
below `2 ^ w` is encoded as `Nat.ofDigits (2 ^ w) l`, so that its `k`-th entry occupies bits
`w * k` to `w * k + w - 1`. Arbitrary `N` need not encode a bijection; for a permutation, pair
`N` with an inverse table in `Equiv.Perm.ofBitTables`. Written with `Nat.readField` and
`Nat.mod`, which the kernel evaluates directly on literals. -/
@[expose] def bitTableApply (w n N : ℕ) (i : Fin n) : Fin n :=
  ⟨Nat.mod (Nat.readField w N i.val) n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The underlying natural number of `bitTableApply w n N i` is the `i`-th `w`-bit field of `N`,
reduced modulo `n`. -/
@[simp]
theorem val_bitTableApply (w n N : ℕ) (i : Fin n) :
    (bitTableApply w n N i).val = Nat.bitField w N i.val % n := by
  simp only [bitTableApply, Nat.readField_eq_bitField]
  rfl

end TauCeti

namespace Equiv.Perm

/-- The permutation of `Fin n` with forward and inverse value tables encoded by `N` and `M` in
`w`-bit fields (see `TauCeti.bitTableApply`) when `TauCeti.bitTableApply w n M` is a left inverse
to `TauCeti.bitTableApply w n N` (and hence also a right inverse, since `Fin n` is finite), or
`1` otherwise. -/
@[expose] def ofBitTables (w n N M : ℕ) : Equiv.Perm (Fin n) :=
  if h : ∀ i : Fin n, TauCeti.bitTableApply w n M (TauCeti.bitTableApply w n N i) = i then
    Equiv.ofLeftInverseOfCardLE le_rfl (TauCeti.bitTableApply w n N)
      (TauCeti.bitTableApply w n M) h
  else 1

/-- When `TauCeti.bitTableApply w n M` is a left inverse to `TauCeti.bitTableApply w n N`,
`ofBitTables w n N M` acts as `TauCeti.bitTableApply w n N`. -/
@[simp]
theorem ofBitTables_apply {w n N M : ℕ}
    (h : Function.LeftInverse (TauCeti.bitTableApply w n M) (TauCeti.bitTableApply w n N))
    (i : Fin n) : ofBitTables w n N M i = TauCeti.bitTableApply w n N i := by
  rw [ofBitTables, dite_eq_left (fun j ↦ h j), Equiv.ofLeftInverseOfCardLE_apply]

/-- When `TauCeti.bitTableApply w n M` is a left inverse to `TauCeti.bitTableApply w n N`,
`(ofBitTables w n N M).symm` acts as `TauCeti.bitTableApply w n M`. -/
@[simp]
theorem ofBitTables_symm_apply {w n N M : ℕ}
    (h : Function.LeftInverse (TauCeti.bitTableApply w n M) (TauCeti.bitTableApply w n N))
    (i : Fin n) : (ofBitTables w n N M).symm i = TauCeti.bitTableApply w n M i := by
  rw [ofBitTables, dite_eq_left (fun j ↦ h j), Equiv.ofLeftInverseOfCardLE_symm_apply]

/-- When `TauCeti.bitTableApply w n M` is not a left inverse to `TauCeti.bitTableApply w n N`,
`ofBitTables w n N M` falls back to `1`. -/
@[simp]
theorem ofBitTables_eq_one_of_not_leftInverse {w n N M : ℕ}
    (h : ¬ Function.LeftInverse (TauCeti.bitTableApply w n M) (TauCeti.bitTableApply w n N)) :
    ofBitTables w n N M = 1 := by
  have h' : ¬ ∀ i : Fin n, TauCeti.bitTableApply w n M (TauCeti.bitTableApply w n N i) = i := h
  rw [ofBitTables, dite_eq_right h']

end Equiv.Perm
