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
pair, put `c` on it and `1` on the other. If `c` is given on all pairs, `κ` can be extended by `1`
to the diagonal, and each of its values is `1` or the value of `c`.

## Main results

* `TauCeti.exists_diag_eq_one_mul_swap_eq_of_symm`: the family `κ` for a family on all pairs, with
  the value `1` on the diagonal and all values in `{1, c i j}`.
* `TauCeti.exists_mul_swap_eq_of_symm`: a symmetric family on pairs of distinct indices is the
  product of a family and its transpose.
-/

public section

namespace TauCeti

/-- **Splitting a symmetric family.** If `s i j = s j i` for `i ≠ j`, there is a family `σ` with
`σ i i = 1` and `σ i j * σ j i = s i j` for `i ≠ j`, each of whose values `σ i j` is `1` or
`s i j`. -/
theorem exists_diag_eq_one_mul_swap_eq_of_symm {ι M : Type*} [MulOneClass M] (s : ι → ι → M)
    (hs : ∀ i j, i ≠ j → s i j = s j i) :
    ∃ σ : ι → ι → M, (∀ i, σ i i = 1) ∧ (∀ i j, σ i j = 1 ∨ σ i j = s i j) ∧
      ∀ i j, i ≠ j → σ i j * σ j i = s i j := by
  classical
  -- Put `s` on the orientation chosen by `Quot.out` of the unordered pair, and `1` on the other.
  refine ⟨fun i j ↦ if i ≠ j ∧ (s(i, j) : Sym2 ι).out = (i, j) then s i j else 1,
    fun i ↦ by simp, fun i j ↦ (ite_eq_or_eq _ _ _).symm, fun i j h ↦ ?_⟩
  have hswap : (s(j, i) : Sym2 ι).out = (s(i, j) : Sym2 ι).out := by rw [Sym2.eq_swap]
  obtain hij | hji : (s(i, j) : Sym2 ι).out = (i, j) ∨ (s(i, j) : Sym2 ι).out = (j, i) :=
    Sym2.mk_eq_mk_iff.mp (Sym2.mk_fst_out_snd_out _)
  · simp [hswap, hij, h]
  · simp [hswap, hji, h, h.symm, hs j i h.symm]

/-- **A symmetric family on pairs of distinct indices is the product of a family and its
transpose**: for `c i j = c j i` there is `κ` with `κ i j * κ j i = c i j`. -/
theorem exists_mul_swap_eq_of_symm {ι M : Type*} [MulOneClass M] (c : ∀ i j : ι, i ≠ j → M)
    (hc : ∀ i j (h : i ≠ j), c i j h = c j i h.symm) :
    ∃ κ : ∀ i j : ι, i ≠ j → M, ∀ i j (h : i ≠ j), κ i j h * κ j i h.symm = c i j h := by
  classical
  obtain ⟨κ, -, -, hκ⟩ := exists_diag_eq_one_mul_swap_eq_of_symm
    (fun i j ↦ if h : i = j then 1 else c i j h) fun i j h ↦ by
      simpa [h, h.symm] using hc i j h
  exact ⟨fun i j _ ↦ κ i j, fun i j h ↦ by simp [hκ i j h, h]⟩

end TauCeti
