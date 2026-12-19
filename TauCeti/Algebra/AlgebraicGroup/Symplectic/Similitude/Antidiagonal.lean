/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.IsotropicFlag.Antidiagonal.Basic

/-!
# Diagonal similitudes of the antidiagonal form

The similitudes of the antidiagonal alternating form `Q = TauCeti.JAntidiag m R` on `Fin (m + m)`
are the points of `TauCeti.ConstantFormSimilitude.pointsSubgroup R (m + m) (JAntidiag m R) A`:
the pairs `(h, c)` of an invertible matrix and a unit with `h Q hᵀ = c Q`. As `Q` is `-JFin`
permuted by the flag order (`TauCeti.JAntidiag_eq_neg_submatrix_flagOrder`), this is the group
`TauCeti.SymplecticSimilitude.pointsSubgroup` of `GSp₂ₘ` written in the basis `u_i = e_i`,
`f_i = e_(2m-1-i)`, in which `Q(u_i, f_j) = δ_ij`.

A diagonal matrix with unit entries `x` is such a similitude, with multiplier `c`, exactly when
`x(u_i) x(f_i) = c` for every `i`. For `m = 2` this describes the diagonal torus of `GSp₄` in the
antidiagonal basis: `diag(x₁, x₂, x₃, x₄)` is a similitude exactly when `x₁x₄ = x₂x₃`, and the
common value is its multiplier.

## Main results

* `TauCeti.ConstantFormSimilitude.mk_diagonal_mem_pointsSubgroup_JAntidiag_iff`: the diagonal
  similitudes of the antidiagonal form and their multipliers.
* `TauCeti.ConstantFormSimilitude.mk_diagonal_mem_pointsSubgroup_JAntidiag_two_iff`: the case
  `m = 2`, in the entries `x₁, x₂, x₃, x₄`.
-/

public section

open Matrix

namespace TauCeti.ConstantFormSimilitude

variable {m : ℕ} {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- **Diagonal similitudes of the antidiagonal form**: the diagonal matrix with unit entries `x`
is a similitude of `Q = JAntidiag m` with multiplier `c` exactly when its entries at `u_i` and
`f_i` multiply to `c` for every `i`. -/
theorem mk_diagonal_mem_pointsSubgroup_JAntidiag_iff {x : Fin (m + m) → Aˣ} {c : Aˣ} :
    (GeneralLinearGroup.diagonal x, c) ∈ pointsSubgroup R (m + m) (JAntidiag m R) A ↔
      ∀ i : Fin m, x (i.castAdd m) * x (i.rev.addNat m) = c := by
  simp only [mem_pointsSubgroup_iff, JAntidiag_map, GeneralLinearGroup.coe_diagonal_apply,
    diagonal_mul_JAntidiag_mul_transpose_eq_smul_iff, ← Units.val_mul, Units.val_inj]

/-- **Diagonal similitudes of the antidiagonal form on `A⁴`**: `diag(x₁, x₂, x₃, x₄)` is a
similitude of `JAntidiag 2` with multiplier `c` exactly when `x₁x₄ = c` and `x₂x₃ = c`. -/
theorem mk_diagonal_mem_pointsSubgroup_JAntidiag_two_iff {x₁ x₂ x₃ x₄ c : Aˣ} :
    (GeneralLinearGroup.diagonal (![x₁, x₂, x₃, x₄] : Fin (2 + 2) → Aˣ), c) ∈
        pointsSubgroup R (2 + 2) (JAntidiag 2 R) A ↔ x₁ * x₄ = c ∧ x₂ * x₃ = c := by
  rw [mk_diagonal_mem_pointsSubgroup_JAntidiag_iff, Fin.forall_fin_two]
  simp [Fin.rev]

end TauCeti.ConstantFormSimilitude
