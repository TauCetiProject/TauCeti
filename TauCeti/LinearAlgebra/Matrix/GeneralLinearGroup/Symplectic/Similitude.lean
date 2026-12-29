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
multiplier `r` when `M Jₘ Mᵀ = r Jₘ`. This file records some facts about this condition. Since
`Jₘ² = -1`, the row convention `M Jₘ Mᵀ = r Jₘ` and the column convention `Mᵀ Jₘ M = r Jₘ` agree
for a unit multiplier. In rank two, `m = 1`, the multiplier is forced to be the determinant: this
is `Matrix.transpose_mul_J_mul_eq_smul_iff` (`TauCeti.LinearAlgebra.Matrix.SymplecticMultiplier`),
read through the reindexing along `finSumFinEquiv` that defines `Jₘ`. A diagonal matrix is a
similitude with multiplier `c` exactly when the entries of each hyperbolic pair multiply to `c`;
this is `Matrix.diagonal_mul_J_mul_transpose_eq_smul_iff`, read through the same reindexing.
Conjugation by an invertible similitude `g` of multiplier `r` preserves the isometries `A` of `Jₘ`,
and changes the bilinear form `Jₘ A` by the congruence along `g⁻¹` and the factor `r`.

## Main results

* `TauCeti.transpose_mul_JFin_mul_eq_smul`: a similitude `M Jₘ Mᵀ = r Jₘ` with unit multiplier
  is one in the column form `Mᵀ Jₘ M = r Jₘ`.
* `TauCeti.mul_JFin_mul_transpose_eq_smul_iff`: the similitude condition read in
  `Fin m ⊕ Fin m` coordinates.
* `TauCeti.mul_JFin_one_mul_transpose_eq_smul_iff`: in rank two, `M J₁ Mᵀ = d J₁` exactly when
  `det M = d`; the case `d = det M` is `Matrix.mul_JFin_one_mul_transpose_eq_det_smul`.
* `TauCeti.diagonal_mul_JFin_mul_transpose_eq_smul_iff`: `diag(x) Jₘ diag(x)ᵀ = c Jₘ` exactly
  when `x_i x_(m+i) = c` for every `i`.
* `TauCeti.mul_self_eq_neg_smul_one_of_isSymm`: a similitude `A` of multiplier `r` for which `Jₘ A`
  is symmetric satisfies `A² = -r`.
* `TauCeti.JFin_mul_conj`: `Jₘ (g A g⁻¹) = r (g⁻¹)ᵀ (Jₘ A) g⁻¹` for a similitude `g` of
  multiplier `r`.
* `TauCeti.conj_mul_JFin_mul_transpose`: similitudes conjugate isometries of `Jₘ` to isometries.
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
and the scalar need not be units. This is `Matrix.diagonal_mul_J_mul_transpose_eq_smul_iff` read
through the reindexing along `finSumFinEquiv`, and the `JFin` analogue of
`TauCeti.diagonal_mul_JAntidiag_mul_transpose_eq_smul_iff`. -/
theorem diagonal_mul_JFin_mul_transpose_eq_smul_iff {x : Fin (m + m) → R} {c : R} :
    diagonal x * JFin m R * (diagonal x)ᵀ = c • JFin m R ↔
      ∀ i : Fin m, x (Fin.castAdd m i) * x (i.addNat m) = c := by
  have h := Matrix.diagonal_mul_J_mul_transpose_eq_smul_iff (x := x ∘ finSumFinEquiv) (c := c)
  rw [diagonal_transpose] at h
  rw [mul_JFin_mul_transpose_eq_smul_iff, diagonal_transpose, submatrix_diagonal_equiv,
    diagonal_transpose, h]
  simp [Fin.natAdd_eq_addNat]

/-- A similitude `A` of multiplier `r` for which the form `Jₘ A` is symmetric has square `-r`. -/
theorem mul_self_eq_neg_smul_one_of_isSymm {A : Matrix (Fin (m + m)) (Fin (m + m)) R} {r : R}
    (hA : A * JFin m R * Aᵀ = r • JFin m R) (hsymm : (JFin m R * A).IsSymm) :
    A * A = -(r • 1) := by
  have h : JFin m R * Aᵀ = -(A * JFin m R) := by
    -- Multiply `Aᵀ Jₘᵀ = Jₘ A` by `Jₘ` on both sides.
    have h := congrArg (JFin m R * · * JFin m R) hsymm.eq
    simp only [transpose_mul, JFin_transpose, Matrix.mul_neg, Matrix.neg_mul,
      ← Matrix.mul_assoc, JFin_mul_self, Matrix.one_mul] at h
    simpa [Matrix.mul_assoc, JFin_mul_self] using h
  refine (isUnit_JFin m R).mul_right_cancel ?_
  rw [Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, ← hA, Matrix.mul_assoc A (JFin m R), h,
    Matrix.mul_neg, neg_neg, Matrix.mul_assoc]

/-- **Conjugation by a similitude and the form `Jₘ A`**: for a similitude `g` of multiplier `r`,
`Jₘ (g A g⁻¹)` is the congruate of `Jₘ A` along `g⁻¹`, times `r`. -/
theorem JFin_mul_conj {g : GL (Fin (m + m)) R} {r : R}
    (hg : g.val * JFin m R * g.valᵀ = r • JFin m R) (A : Matrix (Fin (m + m)) (Fin (m + m)) R) :
    JFin m R * (g.val * A * g⁻¹.val) = r • (g⁻¹.valᵀ * (JFin m R * A) * g⁻¹.val) := by
  have h : JFin m R * g.val = r • (g⁻¹.valᵀ * JFin m R) := by
    have h : g.val * JFin m R = r • (JFin m R * g⁻¹.valᵀ) := by
      rw [← Matrix.smul_mul, ← hg, Matrix.mul_assoc _ g.valᵀ, ← transpose_mul, Units.inv_mul,
        transpose_one, Matrix.mul_one]
    -- Multiply by `Jₘ` on both sides, with `Jₘ * Jₘ = -1`.
    have h := congrArg (JFin m R * · * JFin m R) h
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, JFin_mul_self] at h
    simpa [Matrix.mul_assoc, JFin_mul_self] using h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h]
  simp only [Matrix.smul_mul, Matrix.mul_assoc]

/-- **Similitudes conjugate isometries of `Jₘ` to isometries of `Jₘ`.** -/
theorem conj_mul_JFin_mul_transpose {g : GL (Fin (m + m)) R} {r : R}
    (hg : g.val * JFin m R * g.valᵀ = r • JFin m R)
    {A : Matrix (Fin (m + m)) (Fin (m + m)) R} (hA : A * JFin m R * Aᵀ = JFin m R) :
    g.val * A * g⁻¹.val * JFin m R * (g.val * A * g⁻¹.val)ᵀ = JFin m R := by
  have h : r • (g⁻¹.val * JFin m R * g⁻¹.valᵀ) = JFin m R := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← hg,
      mul_mul_mul_transpose_mul_transpose_of_mul_eq_one g.inv_mul]
  -- For `m ≠ 0` the multiplier is a unit, because `Jₘ` has determinant `1`.
  obtain rfl | hm := eq_or_ne m 0
  · exact Matrix.ext fun i ↦ i.elim0
  have hr : IsUnit r := by
    have hdet := congrArg det h
    rw [det_smul, det_JFin, Fintype.card_fin] at hdet
    exact (isUnit_pow_iff (by omega)).1 (.of_mul_eq_one _ hdet)
  refine hr.smul_left_cancel.1 ?_
  calc _ = g.val * (A * (r • (g⁻¹.val * JFin m R * g⁻¹.valᵀ)) * Aᵀ) * g.valᵀ := by
        simp only [transpose_mul, Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [h, hA, hg]

end TauCeti
