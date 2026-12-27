/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Plucker
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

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
columns lie in the basis and others do not. The identity holds for every `A` over a linearly
ordered field, such as `ℝ`: when `M` is singular every maximal minor vanishes and both sides are
`0`. Applied to the weighted grounded incidence matrix of a finite connected network (the row of
one vertex removed, each column scaled by the square root of its conductance), it gives the joint
law of the edges of the weighted uniform spanning tree.

Over any commutative ring in which `det M` is a unit, the weighted Cauchy–Binet formula and
Sylvester's determinant identity give the multiplicative form
`∑_s pl_s(A)² ∏_{e ∈ S} (1 + [e ∈ s] y_e) = det M · det (1 + diag(y) Q_{S, S})` for every
`y : E → R`. Writing `[e ∈ s] + x_e = x_e (1 + [e ∈ s] x_e⁻¹)` turns it into the identity above
when every `x_e` with `e ∈ S` is a unit. For general `x`, replace `x_e` by `1 + X (x_e - 1)` over
`R[X]`: these become units in `R⟦X⟧`, into which `R[X]` embeds, and evaluating at `X = 1` gives
the identity for `x`, over every commutative ring in which `det M` is a unit.

## Main results

* `Matrix.sum_plucker_sq_mul_prod_one_add_eq`: the multiplicative form, over a commutative ring
  when `det (A Aᵀ)` is a unit.
* `Matrix.sum_plucker_sq_mul_prod_eq_of_isUnit`: the determinantal identity over a commutative
  ring, for every `x`, when `det (A Aᵀ)` is a unit.
* `Matrix.sum_plucker_sq_mul_prod_eq`: the determinantal identity for every matrix over a linearly
  ordered field, such as `ℝ`.
* `Matrix.plucker_sq_eq_det_mul_transpose`: the squared maximal minor of `A` on the columns `s` is
  the Gram determinant `det (A_s A_sᵀ)`, which needs no order on the rows or the columns.
* `Matrix.det_mul_transpose_eq_sum_powersetCard` and
  `Matrix.sum_powersetCard_det_mul_prod_eq`: the Cauchy–Binet formula and the determinantal
  identity in these terms, for rows and columns indexed by arbitrary finite types.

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
    rw [transpose_submatrix, submatrix_mul_mul_submatrix]
  simp_rw [← hprod, ← det_mul_diagonal_mul_transpose_eq_sum_plucker_sq,
    hsplit, det_add_mul _ _ hA, ← hQ, Matrix.mul_assoc]

/-- The left side of the determinantal identity commutes with ring homomorphisms. -/
private theorem map_sum_plucker_sq_mul_prod {R R' : Type*} [CommRing R] [CommRing R']
    (f : R →+* R') (A : Matrix (Fin p) E R) (S : Finset E) (x : E → R) :
    f (∑ s : Set.powersetCard E p,
        plucker A.row s ^ 2 * ∏ e ∈ S, ((if e ∈ (s : Finset E) then 1 else 0) + x e)) =
      ∑ s : Set.powersetCard E p,
        plucker (A.map f).row s ^ 2 *
          ∏ e ∈ S, ((if e ∈ (s : Finset E) then 1 else 0) + f (x e)) := by
  simp [map_sum, map_prod, apply_ite, plucker_row_map]

omit [LinearOrder E] in
/-- The Gram determinant commutes with ring homomorphisms. -/
private theorem det_map_mul_transpose_map {R R' : Type*} [CommRing R] [CommRing R']
    (f : R →+* R') (A : Matrix (Fin p) E R) : (A.map f * (A.map f)ᵀ).det = f (A * Aᵀ).det := by
  rw [← transpose_map, ← Matrix.map_mul, RingHom.map_det, RingHom.mapMatrix_apply]

/-- The right side of the determinantal identity commutes with ring homomorphisms, when the Gram
determinant is a unit. -/
private theorem map_det_mul_det {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    (A : Matrix (Fin p) E R) (hA : IsUnit (A * Aᵀ).det) (S : Finset E) (x : E → R) :
    f ((A * Aᵀ).det * ((Aᵀ * (A * Aᵀ)⁻¹ * A + diagonal x).submatrix
        (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))).det) =
      (A.map f * (A.map f)ᵀ).det * ((((A.map f)ᵀ * (A.map f * (A.map f)ᵀ)⁻¹ * A.map f +
        diagonal fun e ↦ f (x e))).submatrix (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))).det := by
  have hinv : (A.map f * (A.map f)ᵀ)⁻¹ = (A * Aᵀ)⁻¹.map f := by
    rw [← transpose_map, ← Matrix.map_mul]
    simpa only [← nonsing_inv_eq_ringInverse, RingHom.mapMatrix_apply] using
      (((isUnit_iff_isUnit_det _).2 hA).map_ringInverse f.mapMatrix).symm
  rw [map_mul, det_map_mul_transpose_map, hinv]
  congr 1
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← submatrix_map, Matrix.map_add _ (map_add f),
    Matrix.map_mul, Matrix.map_mul, transpose_map, diagonal_map f.map_zero]

/-- The determinantal identity when every `x e` with `e ∈ S` is a unit: it follows from the
multiplicative form at `y = x⁻¹`. -/
private theorem sum_plucker_sq_mul_prod_eq_of_isUnit_apply {R : Type*} [CommRing R]
    (A : Matrix (Fin p) E R) (hA : IsUnit (A * Aᵀ).det) (S : Finset E) {x : E → R}
    (hx : ∀ e ∈ S, IsUnit (x e)) :
    ∑ s : Set.powersetCard E p,
        plucker A.row s ^ 2 * ∏ e ∈ S, ((if e ∈ (s : Finset E) then 1 else 0) + x e) =
      (A * Aᵀ).det * ((Aᵀ * (A * Aᵀ)⁻¹ * A + diagonal x).submatrix
        (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))).det := by
  set Q := Aᵀ * (A * Aᵀ)⁻¹ * A
  -- Factor `x e` out of each `[e ∈ s] + x e`.
  have hfac (s : Finset E) : ∏ e ∈ S, ((if e ∈ s then 1 else 0) + x e) =
      (∏ e ∈ S, x e) * ∏ e ∈ S, (1 + if e ∈ s then Ring.inverse (x e) else 0) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun e he ↦ ?_
    split_ifs
    · rw [mul_add, mul_one, Ring.mul_inverse_cancel _ (hx e he), add_comm]
    · ring
  -- `Q_{S, S} + diag x = diag x · (1 + diag(x⁻¹) Q_{S, S})`.
  have hmat : (Q + diagonal x).submatrix (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E)) =
      diagonal (fun e : S ↦ x e) * (1 + diagonal (fun e : S ↦ Ring.inverse (x e)) *
        Q.submatrix (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))) := by
    have hone : diagonal (fun e : S ↦ x e) * diagonal (fun e : S ↦ Ring.inverse (x e)) = 1 := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext fun e ↦ Ring.mul_inverse_cancel _ (hx e e.property))
    rw [submatrix_add, Pi.add_apply, Pi.add_apply, submatrix_diagonal _ _ Subtype.val_injective,
      Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, hone, Matrix.one_mul, add_comm]
    -- `x ∘ Subtype.val` and `fun e ↦ x e` agree by unfolding the composition.
    rfl
  simp_rw [hfac, mul_left_comm _ (∏ e ∈ S, x e), ← mul_sum,
    sum_plucker_sq_mul_prod_one_add_eq A hA, hmat, det_mul, det_diagonal,
    Finset.prod_coe_sort S x]
  ring

/-- **The determinantal identity over a commutative ring.** If the Gram determinant `det (A Aᵀ)`
is a unit, then for every set `S` of columns and every `x : E → R`,
`∑_s pl_s(A)² ∏_{e ∈ S} ([e ∈ s] + x_e) = det (A Aᵀ) · det (Aᵀ (A Aᵀ)⁻¹ A + diag x)_{S, S}`. -/
theorem sum_plucker_sq_mul_prod_eq_of_isUnit {R : Type*} [CommRing R]
    (A : Matrix (Fin p) E R) (hA : IsUnit (A * Aᵀ).det) (S : Finset E) (x : E → R) :
    ∑ s : Set.powersetCard E p,
        plucker A.row s ^ 2 * ∏ e ∈ S, ((if e ∈ (s : Finset E) then 1 else 0) + x e) =
      (A * Aᵀ).det * ((Aᵀ * (A * Aᵀ)⁻¹ * A + diagonal x).submatrix
        (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))).det := by
  -- Over `R[X]`, replace `x e` by `y e = 1 + X (x e - 1)`. It becomes a unit in `R⟦X⟧`, where the
  -- identity holds, so it holds in `R[X]`, and evaluating at `X = 1` gives back `x`.
  set C := Polynomial.C (R := R)
  set y : E → Polynomial R := fun e ↦ 1 + Polynomial.X * C (x e - 1)
  set ι := Polynomial.coeToPowerSeries.ringHom (R := R)
  have hAC : IsUnit (A.map C * (A.map C)ᵀ).det := by
    rw [det_map_mul_transpose_map]
    exact hA.map C
  have hy : ∀ e ∈ S, IsUnit (ι (y e)) := fun e _ ↦
    PowerSeries.isUnit_iff_constantCoeff.2 (by simp [y, ι])
  have hP := sum_plucker_sq_mul_prod_eq_of_isUnit_apply ((A.map C).map ι)
    (by rw [det_map_mul_transpose_map]; exact hAC.map ι) S hy
  rw [← map_sum_plucker_sq_mul_prod, ← map_det_mul_det _ _ hAC] at hP
  have h1 := congrArg (Polynomial.evalRingHom 1) (Polynomial.coe_injective R hP)
  have hA1 : (A.map C).map (Polynomial.evalRingHom 1) = A := by ext; simp [C]
  have hy1 (e : E) : Polynomial.evalRingHom 1 (y e) = x e := by simp [y, C]
  rw [map_sum_plucker_sq_mul_prod, map_det_mul_det _ _ hAC, hA1] at h1
  simpa only [hy1] using h1

/-- **The determinantal identity for projections.** For a `p × E` matrix `A` over a linearly
ordered field `K` (such as `ℝ`), every set `S` of columns and every `x : E → K`,
`∑_s pl_s(A)² ∏_{e ∈ S} ([e ∈ s] + x_e) = det (A Aᵀ) · det (Aᵀ (A Aᵀ)⁻¹ A + diag x)_{S, S}`,
the sum running over the `p`-element sets `s` of columns and `pl_s(A)` being the maximal minor of
`A` on `s`. No hypothesis on `A` is needed: when `A Aᵀ` is singular both sides are `0`. -/
theorem sum_plucker_sq_mul_prod_eq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (A : Matrix (Fin p) E K) (S : Finset E) (x : E → K) :
    ∑ s : Set.powersetCard E p,
        plucker A.row s ^ 2 * ∏ e ∈ S, ((if e ∈ (s : Finset E) then 1 else 0) + x e) =
      (A * Aᵀ).det * ((Aᵀ * (A * Aᵀ)⁻¹ * A + diagonal x).submatrix
        (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))).det := by
  by_cases hA : (A * Aᵀ).det = 0
  · -- The squared maximal minors add up to `det (A Aᵀ) = 0`, so each of them vanishes.
    have h := det_mul_transpose_eq_sum_plucker_sq A
    rw [hA, eq_comm, sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at h
    simp [h, hA]
  exact sum_plucker_sq_mul_prod_eq_of_isUnit A (Ne.isUnit hA) S x

/-! ### Arbitrary finite index types -/

omit [Fintype E] in
/-- The square of the maximal minor of `A` on a set `s` of columns is the Gram determinant
`det (A_s A_sᵀ)`, where `A_s` consists of the columns of `A` in `s`. -/
theorem plucker_sq_eq_det_mul_transpose {R : Type*} [CommRing R] (A : Matrix (Fin p) E R)
    (s : Set.powersetCard E p) :
    plucker A.row s ^ 2 =
      (A.submatrix id (fun e : (s : Finset E) ↦ (e : E)) *
        (A.submatrix id (fun e : (s : Finset E) ↦ (e : E)))ᵀ).det := by
  let c : Fin p ≃ (s : Finset E) := ((s : Finset E).orderIsoOfFin s.property).toEquiv
  have hc : (Matrix.of fun i j ↦ A.row i (ofFinEmbEquiv.symm s j)) =
      (A.submatrix id (fun e : (s : Finset E) ↦ (e : E))).submatrix id c := by
    ext i j
    simp only [of_apply, row_apply, submatrix_apply, id_eq, ofFinEmbEquiv_symm_apply]
    exact congrArg (A i) (Finset.coe_orderIsoOfFin_apply _ _ _).symm
  rw [plucker_apply, hc, sq]
  nth_rw 2 [← det_transpose]
  rw [← det_mul, transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]

variable {m F : Type*} [Fintype m] [DecidableEq m] [Fintype F]

/-- A sum over the `p`-element sets of columns weighted by squared maximal minors, in terms of Gram
determinants. The right side involves neither the enumeration `r` of the rows nor the order on the
columns. -/
private theorem sum_plucker_sq_mul_eq_sum_powersetCard {R : Type*} [CommRing R]
    [LinearOrder F] (A : Matrix m F R) (r : Fin (Fintype.card m) ≃ m) (f : Finset F → R) :
    ∑ s : Set.powersetCard F (Fintype.card m), plucker (A.submatrix r id).row s ^ 2 * f s =
      ∑ B ∈ Finset.powersetCard (Fintype.card m) univ,
        (A.submatrix id (fun e : B ↦ (e : F)) * (A.submatrix id (fun e : B ↦ (e : F)))ᵀ).det *
          f B := by
  refine sum_bij (fun s _ ↦ (s : Finset F))
    (fun s _ ↦ mem_powersetCard.2 ⟨subset_univ _, s.property⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun B hB ↦ ⟨⟨B, (mem_powersetCard.1 hB).2⟩, mem_univ _, rfl⟩) fun s _ ↦ ?_
  rw [plucker_sq_eq_det_mul_transpose, ← det_submatrix_equiv_self r, transpose_submatrix,
    submatrix_submatrix, submatrix_mul _ _ r id r Function.bijective_id]
  simp only [transpose_submatrix, submatrix_submatrix, Function.comp_id, Function.id_comp]

/-- **The Cauchy–Binet formula for a Gram determinant**, for rows and columns indexed by arbitrary
finite types: `det (A Aᵀ)` is the sum of the Gram determinants `det (A_B A_Bᵀ)` over the sets `B`
of as many columns as there are rows, where `A_B` consists of the columns of `A` in `B`. -/
theorem det_mul_transpose_eq_sum_powersetCard {R : Type*} [CommRing R] (A : Matrix m F R) :
    (A * Aᵀ).det = ∑ B ∈ Finset.powersetCard (Fintype.card m) (univ : Finset F),
      (A.submatrix id (fun e : B ↦ (e : F)) * (A.submatrix id (fun e : B ↦ (e : F)))ᵀ).det := by
  let := LinearOrder.lift' (Fintype.equivFin F) (Fintype.equivFin F).injective
  let r := (Fintype.equivFin m).symm
  have h := sum_plucker_sq_mul_eq_sum_powersetCard A r fun _ ↦ 1
  simp only [mul_one] at h
  rw [← h, ← det_mul_transpose_eq_sum_plucker_sq, transpose_submatrix,
    ← submatrix_mul _ _ _ _ _ Function.bijective_id, det_submatrix_equiv_self]

/-- **The determinantal identity for projections**, for rows and columns indexed by arbitrary finite
types. For a matrix `A` over a linearly ordered field `K`, every set `S` of columns and every
`x : F → K`,
`∑_B det (A_B A_Bᵀ) ∏_{e ∈ S} ([e ∈ B] + x_e) = det (A Aᵀ) · det (Aᵀ (A Aᵀ)⁻¹ A + diag x)_{S, S}`,
the sum running over the sets `B` of as many columns as there are rows, and `A_B` consisting of the
columns of `A` in `B`. No hypothesis on `A` is needed: when `A Aᵀ` is singular both sides are
`0`. -/
theorem sum_powersetCard_det_mul_prod_eq [DecidableEq F] {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (A : Matrix m F K) (S : Finset F) (x : F → K) :
    ∑ B ∈ Finset.powersetCard (Fintype.card m) univ,
        (A.submatrix id (fun e : B ↦ (e : F)) * (A.submatrix id (fun e : B ↦ (e : F)))ᵀ).det *
          ∏ e ∈ S, ((if e ∈ B then 1 else 0) + x e) =
      (A * Aᵀ).det * ((Aᵀ * (A * Aᵀ)⁻¹ * A + diagonal x).submatrix
        (fun e : S ↦ (e : F)) (fun e : S ↦ (e : F))).det := by
  let := LinearOrder.lift' (Fintype.equivFin F) (Fintype.equivFin F).injective
  let r := (Fintype.equivFin m).symm
  -- Enumerating the rows of `A` changes neither its Gram determinant nor its projection.
  have hAA : A.submatrix r id * (A.submatrix r id)ᵀ = (A * Aᵀ).submatrix r r := by
    rw [transpose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id]
  have hQ : (A.submatrix r id)ᵀ * (A.submatrix r id * (A.submatrix r id)ᵀ)⁻¹ * A.submatrix r id =
      Aᵀ * (A * Aᵀ)⁻¹ * A := by
    rw [hAA, inv_submatrix_equiv, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
      submatrix_id_id]
  have h := sum_plucker_sq_mul_prod_eq (A.submatrix r id) S x
  rw [hQ, hAA, det_submatrix_equiv_self] at h
  -- `convert` reconciles the given decidable equality with that of the linear order.
  convert h using 1
  · convert (sum_plucker_sq_mul_eq_sum_powersetCard A r
      fun B ↦ ∏ e ∈ S, ((if e ∈ B then 1 else 0) + x e)).symm
  · congr!

end Matrix
