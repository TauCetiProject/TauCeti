/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Matrix.MatrixUnit.Basic
public import TauCeti.Data.Matrix.Lift

/-!
# Families of matrix units

A family of matrix units in a star algebra `K`, indexed by a possibly infinite type `κ`, is a
family `e : κ → κ → K` with `e i j * e j k = e i k`, `e i j * e k l = 0` for `j ≠ k`, and
`star (e i j) = e j i` (`TauCeti.IsStarMatrixUnits`). Its diagonal members are projections, and
its restriction along an embedding `n ↪ κ` is again a family of matrix units.

`TauCeti.IsMatrixUnits` is the notion for a semiring without a star: there the index type is finite
and the diagonal members sum to `1`. A finite star-closed family whose diagonal members sum to `1`
is also one in that sense (`TauCeti.IsStarMatrixUnits.isMatrixUnits`).

For a finite type `n`, a family of matrix units gives a star homomorphism `M_n(ℂ) → K`
(`TauCeti.IsStarMatrixUnits.matrixHom`), injective when the diagonal members are nonzero. The
standard matrix units of `M_n(ℂ)` are such a family, with dense linear span
(`CStarMatrix.isStarMatrixUnits_matrixUnit`, `CStarMatrix.dense_span_range_matrixUnit`).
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

/-- A finite star-closed system of matrix units whose diagonal members sum to `1` is a complete
system of matrix units in the sense of `TauCeti.IsMatrixUnits`. -/
theorem isMatrixUnits {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] [Star R]
    {e : n → n → R} (he : IsStarMatrixUnits e) (h1 : ∑ i, e i i = 1) : IsMatrixUnits e where
  mul_eq i j k l := by
    split_ifs with h
    · rw [h, he.mul_same]
    · exact he.mul_of_ne i l h
  sum_eq_one := h1

section Star

variable {κ K : Type*} [NonUnitalSemiring K] [StarRing K] {e : κ → κ → K}

/-- The diagonal matrix units are projections. -/
theorem isStarProjection (he : IsStarMatrixUnits e) (i : κ) : IsStarProjection (e i i) :=
  ⟨he.mul_same i i i, he.star_eq i i⟩

/-- A subfamily of a family of matrix units is a family of matrix units. -/
theorem comp (he : IsStarMatrixUnits e) {n : Type*} (v : n ↪ κ) :
    IsStarMatrixUnits fun i j ↦ e (v i) (v j) where
  mul_same _ _ _ := he.mul_same _ _ _
  mul_of_ne _ _ _ _ h := he.mul_of_ne _ _ (v.injective.ne h)
  star_eq _ _ := he.star_eq _ _

variable {n : Type*} [Fintype n] [DecidableEq n] [Module ℂ K] [IsScalarTower ℂ K K]
  [SMulCommClass ℂ K K] [StarModule ℂ K]

/-- The star homomorphism `M_n(ℂ) → K` given by a finite family of matrix units, sending `M` to
`∑ i j, M i j • e i j`. -/
def matrixHom {e : n → n → K} (he : IsStarMatrixUnits e) : CStarMatrix n n ℂ →⋆ₙₐ[ℂ] K where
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
    simp only [Finset.sum_mul, Finset.mul_sum, h, CStarMatrix.mul_apply, Finset.sum_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  map_star' M := by
    simp only [star_sum, star_smul, he.star_eq, CStarMatrix.star_apply]
    exact Finset.sum_comm

theorem matrixHom_apply {e : n → n → K} (he : IsStarMatrixUnits e) (M : CStarMatrix n n ℂ) :
    he.matrixHom M = ∑ i, ∑ j, M i j • e i j :=
  (rfl)

/-- The homomorphism of a family of matrix units sends the standard matrix units to the family. -/
@[simp]
theorem matrixHom_matrixUnit {e : n → n → K} (he : IsStarMatrixUnits e) (i j : n) :
    he.matrixHom (CStarMatrix.matrixUnit i j) = e i j := by
  rw [matrixHom_apply, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · simp
  · intro k _ hk
    simp [hk.symm]
  · simp

/-- The homomorphism of a family of matrix units with nonzero diagonal members is injective. -/
theorem matrixHom_injective {e : n → n → K} (he : IsStarMatrixUnits e) (h0 : ∀ i, e i i ≠ 0) :
    Function.Injective he.matrixHom := by
  refine (injective_iff_map_eq_zero _).2 fun M hM ↦ CStarMatrix.ext fun i j ↦ ?_
  have h : e i i * he.matrixHom M * e j i = M i j • e i i := by
    rw [matrixHom_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [mul_smul_comm, smul_mul_assoc, he.mul_same, he.mul_same]
    · intro k _ hk
      rw [mul_smul_comm, smul_mul_assoc, he.mul_same, he.mul_of_ne _ _ hk, smul_zero]
    · simp
    · intro k _ hk
      simp [Finset.mul_sum, mul_smul_comm, he.mul_of_ne _ _ hk.symm]
    · simp
  rw [hM, mul_zero, zero_mul, eq_comm, smul_eq_zero] at h
  exact h.resolve_right (h0 i)

end Star

end IsStarMatrixUnits

end TauCeti

/-! ### The standard matrix units -/

namespace CStarMatrix

open TauCeti

variable (n : Type*) [DecidableEq n]

/-- The standard matrix units of `M_n(ℂ)` are a family of matrix units. -/
theorem isStarMatrixUnits_matrixUnit [Fintype n] :
    IsStarMatrixUnits (matrixUnit : n → n → CStarMatrix n n ℂ) where
  mul_same := matrixUnit_mul_matrixUnit
  mul_of_ne i _ _ l h := matrixUnit_mul_matrixUnit_of_ne i l h
  star_eq := star_matrixUnit

variable {n}

theorem matrixUnit_self_ne_zero (i : n) : (matrixUnit i i : CStarMatrix n n ℂ) ≠ 0 :=
  fun h ↦ one_ne_zero (α := ℂ) <| by simpa using congr_fun₂ h i i

/-- The standard matrix units span a dense subspace of `M_n(ℂ)`. -/
theorem dense_span_range_matrixUnit [Finite n] : Dense (Submodule.span ℂ
    (Set.range (Function.uncurry (matrixUnit : n → n → CStarMatrix n n ℂ))) :
      Set (CStarMatrix n n ℂ)) := by
  have := Fintype.ofFinite n
  refine dense_iff_closure_eq.2 (Set.eq_univ_of_forall fun M ↦ subset_closure ?_)
  rw [SetLike.mem_coe, eq_sum_smul_ofMatrix_single_one M]
  exact sum_mem fun i _ ↦ sum_mem fun j _ ↦ Submodule.smul_mem _ _ <|
    Submodule.subset_span ⟨(i, j), ofMatrix.symm_apply_eq.1 (ofMatrix_symm_matrixUnit i j)⟩

end CStarMatrix
