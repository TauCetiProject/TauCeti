/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.QuadraticForm
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.LinearAlgebra.QuadraticForm.Standard
public import Mathlib.Basic.Real.Star
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.LinearAlgebra.Matrix.Action
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.Orbit
import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.CoordinateRotation
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Special orthogonal group of the standard sum-of-squares form

This file identifies the special orthogonal group of the standard real sum-of-squares quadratic
form with the matrix special orthogonal group in the same coordinates.

## Main results

* `TauCeti.QuadraticMap.matrixSpecialOrthogonalEquivWeightedSumSquaresOne` identifies matrix
  special-orthogonal transformations with determinant-one isometries of the standard
  sum-of-squares form.
* `TauCeti.QuadraticMap.mem_range_specialOrthogonalToGeneralLinear_weightedSumSquares_one_iff`
  characterizes the resulting subgroup of the general linear group in matrix coordinates.
* `Matrix.exists_mem_specialOrthogonalGroup_mulVec_eq`: in dimension at least two, a special
  orthogonal matrix carries any vector to any other vector of the same length.
* `Matrix.orbit_specialOrthogonalGroup`: in dimension at least two, the orbits of the special
  orthogonal group are the spheres about the origin.
* `TauCeti.Matrix.exists_specialOrthogonalGroup_mul_self_eq_one_and_mulVec_eq_neg`: in dimension
  at least two, every vector is reversed by a special orthogonal involution.
-/

public section

open Matrix QuadraticMap

namespace TauCeti.QuadraticMap

universe u

noncomputable section

/-- Matrix special-orthogonal transformations are multiplicatively equivalent to the
determinant-one isometries of the standard sum-of-squares form. This is the inverse of
`TauCeti.standardSpecialOrthogonalGroupEquiv`, transported along
`weightedSumSquares ℝ 1 = Matrix.toQuadraticForm' 1`. -/
def matrixSpecialOrthogonalEquivWeightedSumSquaresOne
    (ι : Type u) [Fintype ι] [DecidableEq ι] :
    Matrix.specialOrthogonalGroup ι ℝ ≃*
      specialOrthogonalGroup
        (_root_.QuadraticMap.weightedSumSquares ℝ (1 : ι → ℝ)) :=
  (TauCeti.standardSpecialOrthogonalGroupEquiv
      ((isUnit_of_invertible (2 : ℝ)).isSMulRegular ℝ)).symm.trans
    (MulEquiv.subgroupCongr (by
      rw [← Matrix.toQuadraticForm'_diagonal, Matrix.diagonal_one']))

/-- The coordinate equivalence acts by matrix-vector multiplication. -/
@[simp]
theorem matrixSpecialOrthogonalEquivWeightedSumSquaresOne_apply
    (ι : Type u) [Fintype ι] [DecidableEq ι]
    (A : Matrix.specialOrthogonalGroup ι ℝ) (x : ι → ℝ) :
    ((matrixSpecialOrthogonalEquivWeightedSumSquaresOne ι A :
        specialOrthogonalGroup (_root_.QuadraticMap.weightedSumSquares ℝ (1 : ι → ℝ))) :
      (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) x = Matrix.toLin' (A : Matrix ι ι ℝ) x := by
  simp [matrixSpecialOrthogonalEquivWeightedSumSquaresOne]

/-- The inverse coordinate equivalence recovers the matrix of a determinant-one
sum-of-squares isometry. -/
@[simp]
theorem matrixSpecialOrthogonalEquivWeightedSumSquaresOne_symm_coe
    (ι : Type u) [Fintype ι] [DecidableEq ι]
    (g : specialOrthogonalGroup
      (_root_.QuadraticMap.weightedSumSquares ℝ (1 : ι → ℝ))) :
    (((matrixSpecialOrthogonalEquivWeightedSumSquaresOne ι).symm g :
        Matrix.specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) =
      LinearMap.toMatrix' (g : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)).toLinearMap := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_apply' (LinearMap.toMatrix' _), LinearMap.mulVecLin_toMatrix']
  apply LinearMap.ext
  intro x
  rw [← matrixSpecialOrthogonalEquivWeightedSumSquaresOne_apply]
  exact congrArg (fun h : specialOrthogonalGroup
    (_root_.QuadraticMap.weightedSumSquares ℝ (1 : ι → ℝ)) =>
      (h : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ)) x)
    ((matrixSpecialOrthogonalEquivWeightedSumSquaresOne ι).apply_symm_apply g)

/-- The coordinate inclusion of a matrix-induced determinant-one sum-of-squares isometry recovers
the matrix. -/
@[simp]
theorem specialOrthogonalToGeneralLinear_matrixSpecialOrthogonalEquivWeightedSumSquaresOne
    (ι : Type u) [Fintype ι] [DecidableEq ι]
    (A : Matrix.specialOrthogonalGroup ι ℝ) :
    specialOrthogonalToGeneralLinear (_root_.QuadraticMap.weightedSumSquares ℝ (1 : ι → ℝ))
        (matrixSpecialOrthogonalEquivWeightedSumSquaresOne ι A) =
      Unitary.toUnits (⟨A, A.prop.1⟩ : Matrix.orthogonalGroup ι ℝ) := by
  apply Units.ext
  ext i j
  rw [specialOrthogonalToGeneralLinear_apply,
    matrixSpecialOrthogonalEquivWeightedSumSquaresOne_apply]
  simp [Matrix.mulVec]

/-- Membership in the general-linear carrier of the standard real sum-of-squares special
orthogonal group is matrix special-orthogonal membership. -/
theorem mem_range_specialOrthogonalToGeneralLinear_weightedSumSquares_one_iff
    (ι : Type u) [Fintype ι] [DecidableEq ι]
    (U : Matrix.GeneralLinearGroup ι ℝ) :
    U ∈ MonoidHom.range (specialOrthogonalToGeneralLinear
        (_root_.QuadraticMap.weightedSumSquares ℝ (1 : ι → ℝ))) ↔
      (U : Matrix ι ι ℝ) ∈ Matrix.specialOrthogonalGroup ι ℝ := by
  constructor
  · rintro ⟨g, rfl⟩
    obtain ⟨A, rfl⟩ :=
      (matrixSpecialOrthogonalEquivWeightedSumSquaresOne ι).surjective g
    rw [specialOrthogonalToGeneralLinear_matrixSpecialOrthogonalEquivWeightedSumSquaresOne]
    exact A.prop
  · intro hU
    let A : Matrix.specialOrthogonalGroup ι ℝ := ⟨(U : Matrix ι ι ℝ), hU⟩
    refine ⟨matrixSpecialOrthogonalEquivWeightedSumSquaresOne ι A, ?_⟩
    calc
      specialOrthogonalToGeneralLinear
          (_root_.QuadraticMap.weightedSumSquares ℝ (1 : ι → ℝ))
          (matrixSpecialOrthogonalEquivWeightedSumSquaresOne ι A) =
          Unitary.toUnits (⟨A, A.prop.1⟩ : Matrix.orthogonalGroup ι ℝ) :=
        specialOrthogonalToGeneralLinear_matrixSpecialOrthogonalEquivWeightedSumSquaresOne ι A
      _ = U := Units.ext (Unitary.val_toUnits_apply _)

end

end TauCeti.QuadraticMap

/-- **The special orthogonal group acts transitively on spheres**: in dimension at least two, a
special orthogonal matrix carries any real vector `x` to any vector `y` with `x ⬝ᵥ x = y ⬝ᵥ y`. -/
theorem Matrix.exists_mem_specialOrthogonalGroup_mulVec_eq {ι : Type*} [Fintype ι]
    [DecidableEq ι] (hι : 2 ≤ Fintype.card ι) {x y : ι → ℝ} (h : x ⬝ᵥ x = y ⬝ᵥ y) :
    ∃ A ∈ Matrix.specialOrthogonalGroup ι ℝ, A *ᵥ x = y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [dotProduct_zero, dotProduct_self_eq_zero] at h
    exact ⟨1, one_mem _, by simp [h]⟩
  -- Otherwise transport the transitivity of the special orthogonal group of the sum of squares.
  have hQ (v : ι → ℝ) : QuadraticMap.weightedSumSquares ℝ (1 : ι → ℝ) v = v ⬝ᵥ v := by
    simp [QuadraticMap.weightedSumSquares_apply, dotProduct]
  obtain ⟨g, hg⟩ := QuadraticMap.exists_specialOrthogonal_map_eq_of_nondegenerate
    (QuadraticMap.weightedSumSquares ℝ (1 : ι → ℝ))
    (QuadraticMap.nondegenerate_weightedSumSquares_iff.mpr fun _ ↦ isRegular_one)
    (by rwa [Module.finrank_fintype_fun_eq_card]) (x := x) (y := y) (by rw [hQ, hQ, h])
    (by rwa [hQ, Ne, dotProduct_self_eq_zero])
  let A := (TauCeti.QuadraticMap.matrixSpecialOrthogonalEquivWeightedSumSquaresOne ι).symm g
  refine ⟨A, A.property, ?_⟩
  rw [← Matrix.mulVecLin_apply, ← Matrix.toLin'_apply',
    ← TauCeti.QuadraticMap.matrixSpecialOrthogonalEquivWeightedSumSquaresOne_apply,
    MulEquiv.apply_symm_apply, hg]

/-- **The orbits of the special orthogonal group are the spheres about the origin**: in dimension at
least two, the orbit of `x` is the set of the `y` with `y ⬝ᵥ y = x ⬝ᵥ x`. For `x = 0` it is the
origin. -/
theorem Matrix.orbit_specialOrthogonalGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) (x : ι → ℝ) :
    MulAction.orbit (Matrix.specialOrthogonalGroup ι ℝ) x = {y | y ⬝ᵥ y = x ⬝ᵥ x} := by
  ext y
  rw [MulAction.mem_orbit_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, rfl⟩
    rw [Submonoid.smul_def, smul_eq_mulVec]
    exact mem_orthogonalGroup_iff_dotProduct_mulVec.1 g.property.1 x x
  · intro h
    obtain ⟨A, hA, hAx⟩ := exists_mem_specialOrthogonalGroup_mulVec_eq hι h.symm
    exact ⟨⟨A, hA⟩, by rw [Submonoid.smul_def, smul_eq_mulVec, hAx]⟩

/-- **Every vector is reversed by a special orthogonal involution**: in dimension at least two, for
every real vector `x` there is a special orthogonal matrix `g` with `g² = 1` and `g x = -x`. The
proof takes for `g` a conjugate of the coordinate half-turn reversing two coordinate axes
(`TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn`); in dimension three this witness is
the rotation by `π` about an axis orthogonal to `x`, but the statement does not record it. -/
theorem TauCeti.Matrix.exists_specialOrthogonalGroup_mul_self_eq_one_and_mulVec_eq_neg
    {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : 2 ≤ Fintype.card ι) (x : ι → ℝ) :
    ∃ g : Matrix.specialOrthogonalGroup ι ℝ, g * g = 1 ∧ (g : Matrix ι ι ℝ) *ᵥ x = -x := by
  obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
  -- The coordinate half-turn `d` reverses the coordinate axes `i` and `j`.
  let d : Matrix.specialOrthogonalGroup ι ℝ :=
    TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn i j hij
  have hdd : d * d = 1 := TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mul_self i j hij
  -- Some `a ∈ SO(ι)` carries the axis `i`, scaled to the length of `x`, to `x`; then
  -- `a d a⁻¹` is the required half-turn.
  let y : ι → ℝ := Pi.single i √(x ⬝ᵥ x)
  have hy : y ⬝ᵥ y = x ⬝ᵥ x := by
    have hx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k)
    simp [y, Real.mul_self_sqrt hx]
  obtain ⟨A, hA, hAy⟩ := exists_mem_specialOrthogonalGroup_mulVec_eq hι hy
  let a : Matrix.specialOrthogonalGroup ι ℝ := ⟨A, hA⟩
  have hay : (a : Matrix ι ι ℝ) *ᵥ y = x := hAy
  refine ⟨a * d * a⁻¹, ?_, ?_⟩
  · calc a * d * a⁻¹ * (a * d * a⁻¹) = a * (d * d) * a⁻¹ := by group
      _ = 1 := by rw [hdd, mul_one, mul_inv_cancel]
  have hdy : (d : Matrix ι ι ℝ) *ᵥ y = -y := funext fun l ↦ by
    simp only [d, TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec, y]
    grind [Pi.neg_apply]
  have hainv : ((a⁻¹ : Matrix.specialOrthogonalGroup ι ℝ) : Matrix ι ι ℝ) *ᵥ x = y := by
    rw [← hay, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
      one_mulVec]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, hainv, ← mulVec_mulVec, hdy,
    mulVec_neg, hay]
