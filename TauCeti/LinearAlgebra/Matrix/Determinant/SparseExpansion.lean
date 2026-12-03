/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Expanding a determinant along a sparse row and column

If the row and the column of an index `v` of a square matrix `M` vanish outside two indices `v`
and `u`, then expanding the determinant along that row, and the one surviving off-diagonal minor
along its column, leaves two terms:

`det M = M v v * det M[{v}ᶜ] - M v u * M u v * det M[{u, v}ᶜ]`,

where `M[s]` is the principal submatrix of `M` on the indices in `s`. For a matrix indexed by
`Fin (k + 2)` with `v = 0` and `u = 1` this is `Matrix.det_succ_succ_eq_of_row_column_eq_zero`;
over an arbitrary finite index type it is `Matrix.det_eq_of_row_column_eq_zero`. Applied to the
characteristic matrix of the adjacency matrix of a graph at a vertex of degree one, it gives the
recursion of the characteristic polynomial at a pendant vertex.

A principal minor along an injective map of index types depends only on the image of that map
(`Matrix.det_submatrix_eq_of_range_eq`); this identifies the minors of a reindexed matrix with
those of the original one.

## References

* D. Cvetković, P. Rowlinson, S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), proof of Theorem 2.2.1.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- **Expansion along a sparse first row and column.** If row `0` and column `0` of a square
matrix `A` indexed by `Fin (k + 2)` vanish beyond their first two entries, then
`det A = A₀₀ det A[≥ 1] - A₀₁ A₁₀ det A[≥ 2]`, where `A[≥ i]` deletes the rows and columns of
index less than `i`. -/
theorem det_succ_succ_eq_of_row_column_eq_zero {k : ℕ} (A : Matrix (Fin (k + 2)) (Fin (k + 2)) R)
    (hrow : ∀ j : Fin k, A 0 j.succ.succ = 0) (hcol : ∀ i : Fin k, A i.succ.succ 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det -
      A 0 1 * A 1 0 * (A.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  -- Along row `0` only the entries in columns `0` and `1` survive.
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [hrow, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succ_zero_eq_one,
    Fin.succAbove_zero, Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_mul]
  -- The minor of the entry `A₀₁` is expanded along its column `0`, where only `A₁₀` survives.
  rw [det_succ_column_zero (A.submatrix Fin.succ (Fin.succAbove 1)), Fin.sum_univ_succ]
  simp only [submatrix_apply, Fin.one_succAbove_zero, hcol, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul, Fin.succ_zero_eq_one,
    Fin.succAbove_zero, submatrix_submatrix]
  have hcomp : (1 : Fin (k + 2)).succAbove ∘ Fin.succ = Fin.succ ∘ Fin.succ :=
    funext Fin.one_succAbove_succ
  rw [hcomp]
  ring

/-- The principal minor of a matrix along an injective map of index types depends only on the
range of the map: it is the principal minor on that range. -/
theorem det_submatrix_eq_of_range_eq {ι n : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq n]
    {f : ι → n} (hf : f.Injective) {s : Set n} [Fintype s] (hs : Set.range f = s)
    (M : Matrix n n R) :
    (M.submatrix f f).det = (M.submatrix ((↑) : s → n) (↑)).det := by
  let e : ι ≃ s := (Equiv.ofInjective f hf).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hs])
  have he : M.submatrix f f = (M.submatrix ((↑) : s → n) (↑)).submatrix e e := by
    ext i j
    simp [e]
  rw [he, det_submatrix_equiv_self]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Expansion along a sparse row and column.** If row `v` and column `v` of a square matrix `M`
vanish outside the indices `u` and `v`, then
`det M = M v v * det M[{v}ᶜ] - M v u * M u v * det M[{u, v}ᶜ]`, where `M[s]` is the principal
submatrix of `M` on the indices in `s`. -/
theorem det_eq_of_row_column_eq_zero (M : Matrix n n R) {u v : n} (huv : u ≠ v)
    (hrow : ∀ x, x ≠ u → x ≠ v → M v x = 0) (hcol : ∀ x, x ≠ u → x ≠ v → M x v = 0) :
    M.det = M v v * (M.submatrix ((↑) : ({v}ᶜ : Set n) → n) (↑)).det -
      M v u * M u v * (M.submatrix ((↑) : ({u, v}ᶜ : Set n) → n) (↑)).det := by
  -- List the indices as `v, u` followed by an enumeration `g` of the others.
  set s : Set n := {u, v}ᶜ
  let g : Fin (Fintype.card s) → n := (↑) ∘ (Fintype.equivFin s).symm
  have hg : g.Injective := Subtype.val_injective.comp (Fintype.equivFin s).symm.injective
  have hgr : Set.range g = s := by
    simp [g, Set.range_comp, (Fintype.equivFin s).symm.surjective.range_eq]
  let f₁ : Fin (Fintype.card s + 1) → n := Fin.cons u g
  let f : Fin (Fintype.card s + 2) → n := Fin.cons v f₁
  have hf₁ : f₁.Injective := Fin.cons_injective_iff.2 ⟨by simp [hgr, s], hg⟩
  have hf₁r : Set.range f₁ = ({v}ᶜ : Set n) := by
    ext x
    by_cases hx : x = u <;> simp [f₁, Fin.range_cons, hgr, s, hx, huv]
  have hf : f.Injective := Fin.cons_injective_iff.2 ⟨by simp [hf₁r], hf₁⟩
  have hfr : Set.range f = Set.univ := by
    ext x
    by_cases hx : x = v <;> simp [f, Fin.range_cons, hf₁r, hx]
  have hbij : f.Bijective := ⟨hf, Set.range_eq_univ.1 hfr⟩
  have hf₁f : f ∘ Fin.succ = f₁ := funext fun i ↦ Fin.cons_succ _ _ i
  have hgf : f ∘ Fin.succ ∘ Fin.succ = g := funext fun i ↦ by simp [f, f₁]
  have hgs (j : Fin (Fintype.card s)) : g j ≠ u ∧ g j ≠ v := by
    simpa [s, not_or] using (hgr ▸ Set.mem_range_self j : g j ∈ s)
  have hrow' (j : Fin (Fintype.card s)) : M.submatrix f f 0 j.succ.succ = 0 := by
    simpa [f, f₁] using hrow _ (hgs j).1 (hgs j).2
  have hcol' (i : Fin (Fintype.card s)) : M.submatrix f f i.succ.succ 0 = 0 := by
    simpa [f, f₁] using hcol _ (hgs i).1 (hgs i).2
  -- Reindex `M` along the bijection `f` and expand along row and column `0`; the two surviving
  -- minors are the principal minors on the ranges `{v}ᶜ` of `f₁` and `{u, v}ᶜ` of `g`.
  rw [← det_submatrix_equiv_self (Equiv.ofBijective f hbij) M, Equiv.coe_ofBijective,
    det_succ_succ_eq_of_row_column_eq_zero _ hrow' hcol', submatrix_submatrix,
    submatrix_submatrix, hf₁f, hgf, det_submatrix_eq_of_range_eq hf₁ hf₁r,
    det_submatrix_eq_of_range_eq hg hgr]
  simp only [submatrix_apply, f, f₁, Fin.cons_zero, Fin.cons_one]
  -- The two sides differ only in the `Fintype` instances on the index sets of the minors.
  congr!

end Matrix
