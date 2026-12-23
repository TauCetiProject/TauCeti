/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.Algebra.Star.StarProjection
public import TauCeti.Data.Matrix.Lift
import Mathlib.Algebra.Module.BigOperators

/-!
# Star-closed families of matrix units

A star-closed family of matrix units in a star algebra `K`, indexed by a possibly infinite type
`κ`, is a family `e : κ → κ → K` with `e i j * e j k = e i k`, `e i j * e k l = 0` for `j ≠ k`, and
`star (e i j) = e j i` (`TauCeti.IsStarMatrixUnits`). Its diagonal members are projections, and
its restriction along an embedding `n ↪ κ` is again a family of matrix units.

`TauCeti.IsMatrixUnits` is the notion for a semiring without a star: there the index type is finite
and the diagonal members sum to `1`. A finite star-closed family whose diagonal members sum to `1`
is also one in that sense (`TauCeti.IsStarMatrixUnits.isMatrixUnits`).

For a finite type `n` and a star algebra `K` over a commutative star semiring `R`, a family of
matrix units gives a star homomorphism `M_n(R) → K`, `M ↦ ∑ i j, M i j • e i j`
(`TauCeti.IsStarMatrixUnits.matrixHom`). It need not be unital. It is injective when no nonzero
scalar annihilates a diagonal member (`TauCeti.IsStarMatrixUnits.matrixHom_injective`).
-/

public section

noncomputable section

namespace TauCeti

/-- A **star-closed system of matrix units** in a star algebra: a family `e i j`, indexed by a
possibly infinite type, with `e i j * e j k = e i k`, `e i j * e k l = 0` for `j ≠ k` and
`star (e i j) = e j i`. The sum of the diagonal members need not be `1`, or even be defined.

`TauCeti.IsMatrixUnits` has no star condition, and requires a finite index type and
`∑ i, e i i = 1`; see `TauCeti.IsStarMatrixUnits.isMatrixUnits`. -/
structure IsStarMatrixUnits {κ K : Type*} [Mul K] [Zero K] [Star K] (e : κ → κ → K) :
    Prop where
  /-- Matrix units with matching inner indices multiply to a matrix unit. -/
  mul_same (i j k : κ) : e i j * e j k = e i k
  /-- Matrix units with distinct inner indices multiply to zero. -/
  mul_of_ne (i : κ) {j k : κ} (l : κ) (h : j ≠ k) : e i j * e k l = 0
  /-- The star of a matrix unit swaps its indices. -/
  star_eq (i j : κ) : star (e i j) = e j i

namespace IsStarMatrixUnits

section Mul

variable {κ K : Type*} [Mul K] [Zero K] [Star K] {e : κ → κ → K}

/-- The diagonal matrix units are projections. -/
theorem isStarProjection (he : IsStarMatrixUnits e) (i : κ) : IsStarProjection (e i i) :=
  ⟨he.mul_same i i i, he.star_eq i i⟩

/-- A subfamily of a family of matrix units is a family of matrix units. -/
theorem comp (he : IsStarMatrixUnits e) {n : Type*} (v : n ↪ κ) :
    IsStarMatrixUnits fun i j ↦ e (v i) (v j) where
  mul_same _ _ _ := he.mul_same _ _ _
  mul_of_ne _ _ _ _ h := he.mul_of_ne _ _ (v.injective.ne h)
  star_eq _ _ := he.star_eq _ _

end Mul

/-- A finite star-closed system of matrix units whose diagonal members sum to `1` is a complete
system of matrix units in the sense of `TauCeti.IsMatrixUnits`. -/
theorem isMatrixUnits {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Star R]
    {e : n → n → R} (he : IsStarMatrixUnits e) (h1 : ∑ i, e i i = 1) : IsMatrixUnits e where
  mul_eq i j k l := by
    split_ifs with h
    · rw [h, he.mul_same]
    · exact he.mul_of_ne i l h
  sum_eq_one := h1

section MatrixHom

variable {n R K : Type*} [Fintype n] [DecidableEq n] [NonUnitalSemiring K] [StarRing K]
  {e : n → n → K}

section Semiring

variable [CommSemiring R] [StarRing R] [Module R K] [IsScalarTower R K K] [SMulCommClass R K K]
  [StarModule R K]

variable (R) in
/-- The star homomorphism `M_n(R) → K` given by a finite family of matrix units, sending `M` to
`∑ i j, M i j • e i j`. -/
def matrixHom (he : IsStarMatrixUnits e) : Matrix n n R →⋆ₙₐ[R] K where
  toFun M := ∑ i, ∑ j, M i j • e i j
  map_smul' c M := by simp [Finset.smul_sum, smul_smul]
  map_zero' := by simp
  map_add' M N := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' M N := by
    have h (i j k l : n) : (M i j • e i j) * (N k l • e k l) =
        if j = k then (M i j * N k l) • e i l else 0 := by
      split_ifs with hjk
      · rw [hjk, smul_mul_smul_comm, he.mul_same]
      · rw [smul_mul_smul_comm, he.mul_of_ne _ _ hjk, smul_zero]
    simp only [Finset.sum_mul, Finset.mul_sum, h, Matrix.mul_apply, Finset.sum_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  map_star' M := by
    simp only [star_sum, star_smul, he.star_eq, Matrix.star_apply]
    exact Finset.sum_comm

theorem matrixHom_apply (he : IsStarMatrixUnits e) (M : Matrix n n R) :
    he.matrixHom R M = ∑ i, ∑ j, M i j • e i j :=
  (rfl)

/-- The homomorphism of a family of matrix units sends the matrix with the single entry `c` in
position `(i, j)` to `c • e i j`. -/
@[simp]
theorem matrixHom_single (he : IsStarMatrixUnits e) (i j : n) (c : R) :
    he.matrixHom R (Matrix.single i j c) = c • e i j := by
  simp [matrixHom_apply, Matrix.single_apply, ite_and, ite_smul]

/-- Compressing `∑ k l, M k l • e k l` by matrix units recovers the entry `M i j`. -/
theorem mul_matrixHom_mul (he : IsStarMatrixUnits e) (M : Matrix n n R) (i j : n) :
    e i i * he.matrixHom R M * e j i = M i j • e i i := by
  rw [matrixHom_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i,
    Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
  · rw [mul_smul_comm, smul_mul_assoc, he.mul_same, he.mul_same]
  · intro k _ hk
    rw [mul_smul_comm, smul_mul_assoc, he.mul_same, he.mul_of_ne _ _ hk, smul_zero]
  · simp
  · intro k _ hk
    simp [Finset.mul_sum, mul_smul_comm, he.mul_of_ne _ _ hk.symm]
  · simp

end Semiring

/-- The homomorphism of a family of matrix units is injective if no nonzero scalar annihilates a
diagonal member. Over a field this says that the diagonal members are nonzero. -/
theorem matrixHom_injective [CommRing R] [StarRing R] [Module R K] [IsScalarTower R K K]
    [SMulCommClass R K K] [StarModule R K] (he : IsStarMatrixUnits e)
    (h0 : ∀ i (c : R), c • e i i = 0 → c = 0) : Function.Injective (he.matrixHom R) :=
  (injective_iff_map_eq_zero _).2 fun M hM ↦ Matrix.ext fun i j ↦ h0 i _ <| by
    rw [← he.mul_matrixHom_mul M i j, hM, mul_zero, zero_mul]

end MatrixHom

end IsStarMatrixUnits

end TauCeti
