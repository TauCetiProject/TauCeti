/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
public import Mathlib.Basic.Real.Basic

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The determinantal identity for projections

Let `A` be a `p × E` matrix, `M = A Aᵀ` its Gram matrix and, when `M` is invertible,
`Q = Aᵀ M⁻¹ A` the matrix of the orthogonal projection onto the row space of `A`. By the
Cauchy–Binet formula `det M = ∑_s pl_s(A)²`, the sum running over the `p`-element sets `s` of
columns and `pl_s(A)` being the maximal minor of `A` on `s`. Over `ℝ` and for `A` of rank `p`, the
weights `pl_s(A)² / det M` are therefore a probability measure on the bases of the column matroid
of `A`, a *determinantal measure*. This file computes its generating function: for every set `S`
of columns and every `x : E → ℝ`,

`∑_s pl_s(A)² ∏_{e ∈ S} ([e ∈ s] + x_e) = det M · det (Q + diag x)_{S, S}`.

At `x = 0` this says that the probability that a random basis contains `S` is the principal minor
`det Q_{S, S}`, and other values of `x` give the probabilities of the mixed events in which some
columns lie in the basis and others do not. The identity holds for every real `A`: when `M` is
singular every maximal minor vanishes and both sides are `0`. Applied to the weighted incidence
matrix of a network it gives the joint law of the edges of the weighted uniform spanning tree.

Over any commutative ring in which `det M` is a unit, the weighted Cauchy–Binet formula and
Sylvester's determinant identity give the multiplicative form
`∑_s pl_s(A)² ∏_{e ∈ S} (1 + [e ∈ s] y_e) = det M · det (1 + diag(y) Q_{S, S})` for every
`y : E → R`. Writing `[e ∈ s] + x_e = x_e (1 + [e ∈ s] x_e⁻¹)` turns it into the identity above
when no `x_e` with `e ∈ S` vanishes, and both sides of the identity are continuous in `x`.

## Main results

* `Matrix.sum_plucker_sq_mul_prod_one_add_eq`: the multiplicative form, over a commutative ring
  when `det (A Aᵀ)` is a unit.
* `Matrix.sum_plucker_sq_mul_prod_eq_of_ne_zero`: the determinantal identity over a field, when
  `det (A Aᵀ)` and every `x_e` with `e ∈ S` are nonzero.
* `Matrix.sum_plucker_sq_mul_prod_eq`: the determinantal identity for every real matrix.

## References

* R. Lyons, *Determinantal probability measures*, Publ. Math. IHÉS 98 (2003), 167–212, (5.1) and
  Theorem 5.1, (5.2)–(5.3).
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Exercise 4.41.
-/

public section

open Finset Set.powersetCard TauCeti

namespace Matrix

variable {E : Type*} [Fintype E] [LinearOrder E] {p : ℕ}

/-- **The determinantal identity, multiplicative form.** If the Gram determinant `det (A Aᵀ)` is a
unit, then for every set `S` of columns and every `y : E → R`,
`∑_s pl_s(A)² ∏_{e ∈ S} (1 + [e ∈ s] y_e) = det (A Aᵀ) · det (1 + diag(y) Q_{S, S})`, the sum
running over the `p`-element sets `s` of columns, where `Q = Aᵀ (A Aᵀ)⁻¹ A`. -/
theorem sum_plucker_sq_mul_prod_one_add_eq {R : Type*} [CommRing R] (A : Matrix (Fin p) E R)
    (hA : IsUnit (A * Aᵀ).det) (S : Finset E) (y : E → R) :
    ∑ s : Set.powersetCard E p,
        plucker A.row s ^ 2 * ∏ e ∈ S, (1 + if e ∈ (s : Finset E) then y e else 0) =
      (A * Aᵀ).det * (1 + diagonal (fun e : S ↦ y e) *
        (Aᵀ * (A * Aᵀ)⁻¹ * A).submatrix (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))).det := by
  -- The columns of `A` in `S`.
  set U : Matrix (Fin p) S R := A.submatrix id (fun e : S ↦ (e : E))
  -- Weighting the columns by `1 + y` on `S` adds `U diag(y) Uᵀ` to the Gram matrix.
  have hsplit : A * diagonal (fun e ↦ 1 + if e ∈ S then y e else 0) * Aᵀ =
      A * Aᵀ + U * (diagonal (fun e : S ↦ y e) * Uᵀ) := by
    rw [show diagonal (fun e ↦ 1 + if e ∈ S then y e else 0) =
        1 + diagonal (fun e ↦ if e ∈ S then y e else 0) by rw [← diagonal_one, diagonal_add],
      Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
    congr 1
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, diagonal_mul, transpose_apply, submatrix_apply, id_eq, U]
    simp_rw [Finset.sum_coe_sort S (fun e ↦ A i e * (y e * A j e)), mul_ite, ite_mul, mul_zero,
      zero_mul]
    rw [sum_ite_mem, univ_inter]
    exact sum_congr rfl fun _ _ ↦ by ring
  -- The weight `1 + y e` on `S` and `1` off `S`, multiplied over `s`, is the factor of `s`.
  have hprod (s : Finset E) :
      ∏ e ∈ s, (1 + if e ∈ S then y e else 0) = ∏ e ∈ S, (1 + if e ∈ s then y e else 0) := by
    have h (t u : Finset E) :
        ∏ e ∈ t, (1 + if e ∈ u then y e else 0) = ∏ e ∈ t ∩ u, (1 + y e) := by
      rw [← prod_ite_mem]
      exact prod_congr rfl fun e _ ↦ by split_ifs <;> simp
    rw [h, h, inter_comm]
  -- `Uᵀ (A Aᵀ)⁻¹ U` is the block of `Q` on `S`.
  have hQ : Uᵀ * (A * Aᵀ)⁻¹ * U =
      (Aᵀ * (A * Aᵀ)⁻¹ * A).submatrix (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E)) := by
    rw [submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_mul _ _ _ id _
      Function.bijective_id, submatrix_id_id, transpose_submatrix]
  simp_rw [← hprod, ← det_mul_diagonal_mul_transpose_eq_sum_plucker_sq,
    hsplit, det_add_mul _ _ hA, ← hQ, Matrix.mul_assoc]

/-- **The determinantal identity over a field, for nonzero `x`.** If the Gram determinant
`det (A Aᵀ)` is nonzero and no `x e` with `e ∈ S` vanishes, then
`∑_s pl_s(A)² ∏_{e ∈ S} ([e ∈ s] + x_e) = det (A Aᵀ) · det (Aᵀ (A Aᵀ)⁻¹ A + diag x)_{S, S}`. -/
theorem sum_plucker_sq_mul_prod_eq_of_ne_zero {K : Type*} [Field K]
    (A : Matrix (Fin p) E K) (hA : (A * Aᵀ).det ≠ 0) (S : Finset E) {x : E → K}
    (hx : ∀ e ∈ S, x e ≠ 0) :
    ∑ s : Set.powersetCard E p,
        plucker A.row s ^ 2 * ∏ e ∈ S, ((if e ∈ (s : Finset E) then 1 else 0) + x e) =
      (A * Aᵀ).det * ((Aᵀ * (A * Aᵀ)⁻¹ * A + diagonal x).submatrix
        (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))).det := by
  set Q := Aᵀ * (A * Aᵀ)⁻¹ * A
  -- Factor `x e` out of each `[e ∈ s] + x e`.
  have hfac (s : Finset E) : ∏ e ∈ S, ((if e ∈ s then 1 else 0) + x e) =
      (∏ e ∈ S, x e) * ∏ e ∈ S, (1 + if e ∈ s then (x e)⁻¹ else 0) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun e he ↦ ?_
    split_ifs
    · field_simp [hx e he]
      ring
    · ring
  -- `Q_{S, S} + diag x = diag x · (1 + diag(x⁻¹) Q_{S, S})`.
  have hmat : (Q + diagonal x).submatrix (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E)) =
      diagonal (fun e : S ↦ x e) * (1 + diagonal (fun e : S ↦ (x e)⁻¹) *
        Q.submatrix (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))) := by
    have hone : diagonal (fun e : S ↦ x e) * diagonal (fun e : S ↦ (x e)⁻¹) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun e ↦ mul_inv_cancel₀ (hx e e.property))
    rw [submatrix_add, Pi.add_apply, Pi.add_apply, submatrix_diagonal _ _ Subtype.val_injective,
      Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hone, Matrix.one_mul, add_comm]
    -- `x ∘ Subtype.val` and `fun e ↦ x e` agree by unfolding the composition.
    rfl
  simp_rw [hfac, mul_left_comm _ (∏ e ∈ S, x e), ← mul_sum,
    sum_plucker_sq_mul_prod_one_add_eq A (Ne.isUnit hA), hmat, det_mul, det_diagonal,
    Finset.prod_coe_sort S x]
  ring

/-- **The determinantal identity for projections.** For a real `p × E` matrix `A`, every set `S`
of columns and every `x : E → ℝ`,
`∑_s pl_s(A)² ∏_{e ∈ S} ([e ∈ s] + x_e) = det (A Aᵀ) · det (Aᵀ (A Aᵀ)⁻¹ A + diag x)_{S, S}`,
the sum running over the `p`-element sets `s` of columns and `pl_s(A)` being the maximal minor of
`A` on `s`. No hypothesis on `A` is needed: when `A Aᵀ` is singular both sides are `0`. -/
theorem sum_plucker_sq_mul_prod_eq (A : Matrix (Fin p) E ℝ) (S : Finset E) (x : E → ℝ) :
    ∑ s : Set.powersetCard E p,
        plucker A.row s ^ 2 * ∏ e ∈ S, ((if e ∈ (s : Finset E) then 1 else 0) + x e) =
      (A * Aᵀ).det * ((Aᵀ * (A * Aᵀ)⁻¹ * A + diagonal x).submatrix
        (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))).det := by
  by_cases hA : (A * Aᵀ).det = 0
  · -- The squared maximal minors add up to `det (A Aᵀ) = 0`, so each of them vanishes.
    have h := det_mul_transpose_eq_sum_plucker_sq A
    rw [hA, eq_comm, sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
    simp [h, hA]
  -- Shift every `x e` by a common `t`: both sides are continuous in `t`, and they agree whenever
  -- no `x e + t` with `e ∈ S` vanishes, that is off a finite set.
  have key := Continuous.ext_on (dense_univ.sdiff_finset (S.image fun e ↦ -x e))
    (f := fun t : ℝ ↦ ∑ s : Set.powersetCard E p,
      plucker A.row s ^ 2 * ∏ e ∈ S, ((if e ∈ (s : Finset E) then 1 else 0) + (x e + t)))
    (g := fun t : ℝ ↦ (A * Aᵀ).det * ((Aᵀ * (A * Aᵀ)⁻¹ * A + diagonal fun e ↦ x e + t).submatrix
      (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))).det) (by fun_prop) (by fun_prop)
    fun t ht ↦ sum_plucker_sq_mul_prod_eq_of_ne_zero A hA S fun e he h ↦
      ht.2 (mem_image.2 ⟨e, he, by linarith⟩)
  simpa using congrFun key 0

end Matrix
