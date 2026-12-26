/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier

/-!
# Similitudes of the standard alternating form in `Fin (m + m)` coordinates

A matrix `M` is a similitude of the standard alternating form `Jₘ = TauCeti.JFin m R` with
multiplier `r` when `M Jₘ Mᵀ = r Jₘ`. This file records two facts about this condition. Since
`Jₘ² = -1`, the row convention `M Jₘ Mᵀ = r Jₘ` and the column convention `Mᵀ Jₘ M = r Jₘ` agree
for a unit multiplier. In rank two, `m = 1`, the multiplier is forced to be the determinant: this
is `Matrix.transpose_mul_J_mul_eq_smul_iff` (`TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier`),
read through the reindexing along `finSumFinEquiv` that defines `Jₘ`. A diagonal matrix is a
similitude with multiplier `c` exactly when the entries of each hyperbolic pair multiply to `c`.

## Main results

* `TauCeti.transpose_mul_JFin_mul_eq_smul`: a similitude `M Jₘ Mᵀ = r Jₘ` with unit multiplier
  is one in the column form `Mᵀ Jₘ M = r Jₘ`.
* `TauCeti.mul_JFin_mul_transpose_eq_smul_iff`: the similitude condition read in
  `Fin m ⊕ Fin m` coordinates.
* `TauCeti.mul_JFin_one_mul_transpose_eq_smul_iff`: in rank two, `M J₁ Mᵀ = d J₁` exactly when
  `det M = d`; the case `d = det M` is `Matrix.mul_JFin_one_mul_transpose_eq_det_smul`.
* `TauCeti.diagonal_mul_JFin_mul_transpose_eq_smul_iff`: `diag(x) Jₘ diag(x)ᵀ = c Jₘ` exactly
  when `x_i x_(m+i) = c` for every `i`.
-/

public section

open Matrix

namespace TauCeti

variable {m : ℕ} {R : Type*} [CommRing R]

/-- **The column form of the similitude condition**: if `M Jₘ Mᵀ = r Jₘ` with `r` a unit, then
`Mᵀ Jₘ M = r Jₘ`. -/
theorem transpose_mul_JFin_mul_eq_smul {M : Matrix (Fin (m + m)) (Fin (m + m)) R} (r : Rˣ)
    (h : M * JFin m R * Mᵀ = (r : R) • JFin m R) :
    Mᵀ * JFin m R * M = (r : R) • JFin m R :=
  Matrix.transpose_mul_mul_eq_smul_of_mul_mul_transpose_eq_smul (JFin_mul_self m R) r h

/-- The similitude condition `M Jₘ Mᵀ = d Jₘ` is Mathlib's `Aᵀ J A = d J` for `A = Mᵀ` read in
`Fin m ⊕ Fin m` coordinates. -/
theorem mul_JFin_mul_transpose_eq_smul_iff {M : Matrix (Fin (m + m)) (Fin (m + m)) R} {d : R} :
    M * JFin m R * Mᵀ = d • JFin m R ↔
      (Mᵀ.submatrix finSumFinEquiv finSumFinEquiv)ᵀ * J (Fin m) R *
          Mᵀ.submatrix finSumFinEquiv finSumFinEquiv = d • J (Fin m) R := by
  rw [Matrix.transpose_submatrix, Matrix.transpose_transpose, ← JFin_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  -- `(d • X).submatrix e e` is `d • X.submatrix e e` by `Matrix.submatrix_smul`, which is `rfl`.
  exact (Matrix.submatrix_injective finSumFinEquiv.surjective
    finSumFinEquiv.surjective).eq_iff.symm

/-- **In rank two the similitude multiplier is the determinant**: `M J₁ Mᵀ = d J₁` exactly when
`det M = d`. This is `Matrix.transpose_mul_J_mul_eq_smul_iff` read through the reindexing. -/
theorem mul_JFin_one_mul_transpose_eq_smul_iff
    {M : Matrix (Fin (1 + 1)) (Fin (1 + 1)) R} {d : R} :
    M * JFin 1 R * Mᵀ = d • JFin 1 R ↔ M.det = d := by
  rw [mul_JFin_mul_transpose_eq_smul_iff, Matrix.transpose_mul_J_mul_eq_smul_iff,
    Matrix.det_submatrix_equiv_self, Matrix.det_transpose]

/-- **Diagonal similitudes of the standard alternating form**: `diag(x) Jₘ diag(x)ᵀ = c Jₘ`
exactly when the entries `x_i` and `x_(m+i)` of each hyperbolic pair multiply to `c`. The entries
and the scalar need not be units. -/
theorem diagonal_mul_JFin_mul_transpose_eq_smul_iff {x : Fin (m + m) → R} {c : R} :
    diagonal x * JFin m R * (diagonal x)ᵀ = c • JFin m R ↔
      ∀ i : Fin m, x (Fin.castAdd m i) * x (i.addNat m) = c := by
  have hinr (i : Fin m) : finSumFinEquiv.symm (i.addNat m) = Sum.inr i := by
    rw [← Fin.natAdd_eq_addNat, finSumFinEquiv_symm_apply_natAdd]
  simp only [diagonal_transpose, ← Matrix.ext_iff, mul_diagonal, diagonal_mul, Matrix.smul_apply,
    smul_eq_mul]
  refine ⟨fun h i ↦ ?_, fun h i j ↦ ?_⟩
  · simpa [JFin_eq_submatrix, Matrix.J, hinr] using h (Fin.castAdd m i) (i.addNat m)
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j => simp [JFin_eq_submatrix, Matrix.J]
    | right j =>
      by_cases hij : i = j
      · subst hij
        simp [JFin_eq_submatrix, Matrix.J, hinr, ← h i]
      · simp [JFin_eq_submatrix, Matrix.J, hinr, hij]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      by_cases hij : i = j
      · subst hij
        simp [JFin_eq_submatrix, Matrix.J, hinr, ← h i, mul_comm]
      · simp [JFin_eq_submatrix, Matrix.J, hinr, hij]
    | right j => simp [JFin_eq_submatrix, Matrix.J, hinr]

end TauCeti
