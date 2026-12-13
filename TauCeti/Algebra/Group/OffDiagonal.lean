/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Defs
public import Mathlib.Data.Sym.Sym2

/-!
# Splitting symmetric families on pairs of distinct indices

A family `c i j` of elements of a monoid, indexed by pairs of distinct indices and symmetric in
them, is a product `κ i j * κ j i` for some family `κ`: choose one orientation of every unordered
pair, put `c` on it and `1` on the other.

## Main results

* `TauCeti.exists_mul_swap_eq_of_symm`: a symmetric family on pairs of distinct indices is the
  product of a family and its transpose.
-/

public section

namespace TauCeti

/-- **A symmetric family on pairs of distinct indices is the product of a family and its
transpose**: for `c i j = c j i` there is `κ` with `κ i j * κ j i = c i j`. -/
theorem exists_mul_swap_eq_of_symm {ι M : Type*} [MulOneClass M] (c : ∀ i j : ι, i ≠ j → M)
    (hc : ∀ i j (h : i ≠ j), c i j h = c j i h.symm) :
    ∃ κ : ∀ i j : ι, i ≠ j → M, ∀ i j (h : i ≠ j), κ i j h * κ j i h.symm = c i j h := by
  classical
  -- Put `c` on the orientation chosen by `Quot.out` of the unordered pair, and `1` on the other.
  refine ⟨fun i j h ↦ if (s(i, j) : Sym2 ι).out = (i, j) then c i j h else 1, fun i j h ↦ ?_⟩
  have hswap : (s(j, i) : Sym2 ι).out = (s(i, j) : Sym2 ι).out := by rw [Sym2.eq_swap]
  obtain hij | hji : (s(i, j) : Sym2 ι).out = (i, j) ∨ (s(i, j) : Sym2 ι).out = (j, i) :=
    Sym2.mk_eq_mk_iff.mp (Sym2.mk_fst_out_snd_out _)
  · simp [hswap, hij, h]
  · simp [hswap, hji, h, hc j i h.symm]

end TauCeti
