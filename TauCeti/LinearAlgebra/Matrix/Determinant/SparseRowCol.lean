/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Minor

/-!
# Determinants with a sparse row and column

Let `M` be a square matrix over a commutative ring indexed by `Fin (k + 2)` whose row `0` and
column `0` vanish beyond their first two entries. Expanding along row `0` and then along the
column `0` of the one surviving off-diagonal minor gives
`det M = M₀₀ det M[≥1] - M₀₁ M₁₀ det M[≥2]`, where `M[≥i]` deletes the first `i` rows and
columns.

Over an arbitrary finite index type, if the row and the column of an index `v` vanish outside `v`
and a second index `u`, the same expansion reads
`det M = M v v * det M[{v}ᶜ] - M v u * M u v * det M[{u, v}ᶜ]`, where `M[s]` is the principal
submatrix on the indices in `s`. It reduces to the case of `Fin (k + 2)` by listing the indices as
`v, u` followed by the others, and identifies the minors of the reindexed matrix with those of `M`
through `Matrix.det_submatrix_eq_of_range_eq`.

## Main results

* `Matrix.det_succ_succ_eq_sub_of_sparse_row_col`: the two-term expansion on `Fin (k + 2)`.
* `Matrix.det_eq_sub_of_sparse_row_col`: the two-term expansion over any finite index type.

## References

* D. Cvetković, P. Rowlinson, S. Simić, *An Introduction to the Theory of Graph Spectra*,
  Cambridge University Press (2010), proof of Theorem 2.2.1.

The proof on `Fin (k + 2)` is adapted from `ASGT.Matrix.det_of_sparse_zero_row_col` in
`ASGT/GraphPolynomials/Characteristic.lean` of the project `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT).
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R]

/-- **The sparse expansion.** If the row `0` and the column `0` of `M` vanish beyond their first
two entries, then `det M = M₀₀ det M[≥1] - M₀₁ M₁₀ det M[≥2]`, where `M[≥1]` and `M[≥2]` delete
the first one and the first two rows and columns. -/
theorem det_succ_succ_eq_sub_of_sparse_row_col {k : ℕ}
    (M : Matrix (Fin (k + 2)) (Fin (k + 2)) R)
    (hrow : ∀ i : Fin k, M 0 i.succ.succ = 0) (hcol : ∀ i : Fin k, M i.succ.succ 0 = 0) :
    M.det = M 0 0 * (M.submatrix Fin.succ Fin.succ).det -
      M 0 1 * M 1 0 * (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
  have hB : (M.submatrix Fin.succ (1 : Fin (k + 2)).succAbove).det =
      M 1 0 * (M.submatrix (Fin.succ ∘ Fin.succ) (Fin.succ ∘ Fin.succ)).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    simp [submatrix_submatrix, submatrix_apply, hcol, Fin.succ_zero_eq_one, Function.comp_def]
  rw [det_succ_row_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [hrow, Fin.succ_zero_eq_one, hB, sub_eq_add_neg, mul_assoc]

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The sparse expansion over any finite index type.** If row `v` and column `v` of a square
matrix `M` vanish outside the indices `u` and `v`, then
`det M = M v v * det M[{v}ᶜ] - M v u * M u v * det M[{u, v}ᶜ]`, where `M[s]` is the principal
submatrix of `M` on the indices in `s`. -/
theorem det_eq_sub_of_sparse_row_col (M : Matrix n n R) {u v : n} (huv : u ≠ v)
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
    det_succ_succ_eq_sub_of_sparse_row_col _ hrow' hcol', submatrix_submatrix,
    submatrix_submatrix, hf₁f, hgf, det_submatrix_eq_of_range_eq hf₁ hf₁r,
    det_submatrix_eq_of_range_eq hg hgr]
  simp only [submatrix_apply, f, f₁, Fin.cons_zero, Fin.cons_one]
  -- The two sides differ only in the `Fintype` instances on the index sets of the minors.
  congr!

end Matrix
