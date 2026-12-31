/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantForm.Similitude
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.IsotropicFlag.Antidiagonal.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Similitude.Basic

/-!
# Similitudes of the antidiagonal form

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

The form `Q` pairs `e_k` only with `e_(2m-1-k)`, whose index is `k.rev`, so the orthogonal of `e_k`
is the hyperplane where the coordinate `k.rev` vanishes. A similitude that maps `e_a` to a multiple
of `e_b` therefore maps the hyperplane orthogonal to `e_a` into the one orthogonal to `e_b`.

## Main results

* `TauCeti.ConstantFormSimilitude.mk_diagonal_mem_pointsSubgroup_JAntidiag_iff`: the diagonal
  similitudes of the antidiagonal form and their multipliers.
* `TauCeti.ConstantFormSimilitude.mk_diagonal_mem_pointsSubgroup_JAntidiag_two_iff`: the case
  `m = 2`, in the entries `x₁, x₂, x₃, x₄`.
* `TauCeti.ConstantFormSimilitude.apply_rev_eq_zero_of_forall_apply_eq_zero`: if a similitude maps
  `e_a` to a multiple of `e_b`, then its row with index `b.rev` vanishes outside the column `a.rev`.
* `TauCeti.ConstantFormSimilitude.apply_eq_zero_iff_inv_apply_rev_eq_zero`: the entry of a
  similitude at `(b, a)` vanishes exactly when the entry of its inverse at `(a.rev, b.rev)` does.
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

/-- **Similitudes of the antidiagonal form preserve orthogonality.** If a similitude `(h, c)` of
`Q = JAntidiag m` maps `e_a` to a multiple of `e_b`, then it maps the orthogonal complement of `e_a`
into that of `e_b`: the row of `h` with index `b.rev` vanishes outside the column `a.rev`. This is
`TauCeti.GSp.apply_swap_eq_zero_of_forall_apply_eq_zero` in the antidiagonal coordinates. -/
theorem apply_rev_eq_zero_of_forall_apply_eq_zero {p : GL (Fin (m + m)) A × Aˣ}
    (hp : p ∈ pointsSubgroup R (m + m) (JAntidiag m R) A) {a b : Fin (m + m)}
    (hM : ∀ k, k ≠ b → (p.1 : Matrix (Fin (m + m)) (Fin (m + m)) A) k a = 0) {e : Fin (m + m)}
    (he : e ≠ a.rev) : (p.1 : Matrix (Fin (m + m)) (Fin (m + m)) A) b.rev e = 0 := by
  set E := antidiagEquiv m
  set h := (p.1 : Matrix (Fin (m + m)) (Fin (m + m)) A)
  -- `E` carries the pairing `Sum.swap` of Mathlib's coordinates to `Fin.rev`
  have hE (x : Fin m ⊕ Fin m) : E x.swap = (E x).rev := by 
    rcases x with x | x <;> simp [E, Fin.rev_castAdd, Fin.rev_addNat]
  -- in Mathlib's coordinates, `Q` becomes `-Matrix.J` and `h` a similitude of `Matrix.J`
  have hJ : h.submatrix E E * J (Fin m) A * (h.submatrix E E)ᵀ = (p.2 : A) • J (Fin m) A := by
    have key : h.submatrix E E * -J (Fin m) A * (h.submatrix E E)ᵀ =
        (h * JAntidiag m A * hᵀ).submatrix E E := by
      rw [← JAntidiag_submatrix_antidiagEquiv, transpose_submatrix, submatrix_mul_equiv,
        submatrix_mul_equiv]
    rw [mem_pointsSubgroup_iff, JAntidiag_map] at hp
    rwa [hp, submatrix_smul, Pi.smul_apply, Pi.smul_apply, JAntidiag_submatrix_antidiagEquiv,
      Matrix.mul_neg, Matrix.neg_mul, smul_neg, neg_inj] at key
  obtain ⟨a, rfl⟩ := E.surjective a
  obtain ⟨b, rfl⟩ := E.surjective b
  obtain ⟨e, rfl⟩ := E.surjective e
  rw [← hE] at he ⊢
  simpa using GSp.apply_swap_eq_zero_of_forall_apply_eq_zero (M := GSp.ofMatrix _ p.2 hJ)
    (a := a) (b := b) (fun k hk ↦ by simpa using hM _ (E.injective.ne hk)) (ne_of_apply_ne E he)

/-- **Zero entries of a similitude and of its inverse.** For a similitude `(h, c)` of
`Q = JAntidiag m`, the entry `h_{b a}` vanishes exactly when the entry of `h⁻¹` at
`(a.rev, b.rev)` does: `Q hᵀ = c h⁻¹ Q`, and `Q` pairs `e_k` only with `e_(2m-1-k)`. -/
theorem apply_eq_zero_iff_inv_apply_rev_eq_zero {p : GL (Fin (m + m)) A × Aˣ}
    (hp : p ∈ pointsSubgroup R (m + m) (JAntidiag m R) A) {b a : Fin (m + m)} :
    (p.1 : Matrix (Fin (m + m)) (Fin (m + m)) A) b a = 0 ↔
      ((p.1⁻¹ : GL (Fin (m + m)) A) : Matrix (Fin (m + m)) (Fin (m + m)) A) a.rev b.rev = 0 := by
  set h := (p.1 : Matrix (Fin (m + m)) (Fin (m + m)) A)
  set g := ((p.1⁻¹ : GL (Fin (m + m)) A) : Matrix (Fin (m + m)) (Fin (m + m)) A)
  rw [mem_pointsSubgroup_iff, JAntidiag_map] at hp
  -- `Q hᵀ = c h⁻¹ Q`
  have H : JAntidiag m A * hᵀ = (p.2 : A) • (g * JAntidiag m A) := by
    calc JAntidiag m A * hᵀ = g * (h * JAntidiag m A * hᵀ) := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, Matrix.one_mul]
      _ = _ := by rw [hp, Matrix.mul_smul]
  -- at the entry `(a.rev, b)`, each side has a single nonzero term
  have E := congrFun (congrFun H a.rev) b
  rw [Matrix.mul_apply, Finset.sum_eq_single a (fun k _ hk ↦
      mul_eq_zero_of_left (JAntidiag_apply_of_ne_rev A (by rwa [Fin.rev_rev])) _) (by simp),
    Matrix.smul_apply, Matrix.mul_apply, Finset.sum_eq_single b.rev (fun k _ hk ↦
      mul_eq_zero_of_right _ (JAntidiag_apply_of_ne_rev A (Fin.rev_ne_iff.mp (Ne.symm hk))))
      (by simp), transpose_apply, smul_eq_mul] at E
  have hq (j : Fin (m + m)) : JAntidiag m A j.rev j * JAntidiag m A j.rev j = 1 := by
    simpa using JAntidiag_rev_mul_self A j.rev
  constructor
  · intro h0
    have := congrArg (fun x ↦ ((p.2⁻¹ : Aˣ) : A) * x * JAntidiag m A b.rev b) E
    simp only [h0, mul_zero, zero_mul] at this
    rw [eq_comm, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_assoc,
      hq b, mul_one] at this
    exact this
  · intro h0
    have := congrArg (fun x ↦ JAntidiag m A a.rev a * x) E
    simp only [h0, zero_mul, mul_zero] at this
    rwa [← mul_assoc, hq a, one_mul] at this

end TauCeti.ConstantFormSimilitude
