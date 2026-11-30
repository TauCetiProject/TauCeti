/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.GroupTheory.SpecificGroups.Quaternion.Hamilton

/-!
# The two-dimensional complex representation of `Q₈`

The quaternion group `Q₈ = QuaternionGroup 2` acts on `ℂ²` through its embedding in Hamilton's
quaternions (`TauCeti.quaternionGroupTwoToQuaternion`) followed by the matrices of quaternions
(`Quaternion.toComplexMatrix`): `i = a 1 ↦ !![√-1, 0; 0, -√-1]` and `j = xa 0 ↦ !![0, 1; -1, 0]`.
Its commutant is the scalars, and its character is `2` at `1`, `-2` at `-1 = a 2` and `0`
elsewhere, so it is invariant under every automorphism of `Q₈`.

## Main definitions

* `TauCeti.quaternionGroupTwoMatrix`: the representation as a homomorphism to `2 × 2` matrices.
* `TauCeti.quaternionGroupTwoRep`: the representation on `Fin 2 → ℂ`.

## Main results

* `TauCeti.exists_eq_algebraMap_of_commute_quaternionGroupTwoRep`: its commutant is the scalars.
* `TauCeti.trace_quaternionGroupTwoMatrix`: its character values.
* `TauCeti.character_quaternionGroupTwoRep_mulAut_apply`: its character is invariant under every
  automorphism of `Q₈`.
-/

public section

open Complex Matrix QuaternionGroup
open scoped Quaternion

namespace TauCeti

/-- The two-dimensional complex representation of `Q₈ = QuaternionGroup 2`, as matrices: the
standard homomorphism `quaternionGroupTwoToQuaternion` to Hamilton's quaternions (`a 1 ↦ i`,
`xa 0 ↦ j`) followed by the matrices `Quaternion.toComplexMatrix` of quaternions. -/
noncomputable def quaternionGroupTwoMatrix : QuaternionGroup 2 →* Matrix (Fin 2) (Fin 2) ℂ :=
  (Quaternion.toComplexMatrix : ℍ[ℝ] →* Matrix (Fin 2) (Fin 2) ℂ).comp
    quaternionGroupTwoToQuaternion

/-- `ρ(g)` is the matrix of the quaternion of `g`. -/
theorem quaternionGroupTwoMatrix_apply (g : QuaternionGroup 2) :
    quaternionGroupTwoMatrix g = Quaternion.toComplexMatrix (quaternionGroupTwoToQuaternion g) :=
  (rfl)

/-- `ρ(i) = !![√-1, 0; 0, -√-1]`. -/
theorem quaternionGroupTwoMatrix_a_one : quaternionGroupTwoMatrix (a 1) = !![I, 0; 0, -I] := by
  have h1 : (1 : ZMod (2 * 2)).val = 1 := rfl
  rw [quaternionGroupTwoMatrix_apply, quaternionGroupTwoToQuaternion_a, h1, pow_one,
    Quaternion.toComplexMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]

/-- `ρ(j) = !![0, 1; -1, 0]`. -/
theorem quaternionGroupTwoMatrix_xa_zero : quaternionGroupTwoMatrix (xa 0) = !![0, 1; -1, 0] := by
  rw [quaternionGroupTwoMatrix_apply, quaternionGroupTwoToQuaternion_xa, ZMod.val_zero, pow_zero,
    map_one, mul_one, Quaternion.toComplexMatrix_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The two-dimensional complex representation of `Q₈` on `Fin 2 → ℂ`. -/
noncomputable def quaternionGroupTwoRep : Representation ℂ (QuaternionGroup 2) (Fin 2 → ℂ) :=
  (MonoidHom.ofClass (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin 2))).comp quaternionGroupTwoMatrix

/-- `quaternionGroupTwoRep g` is the linear map of the matrix `quaternionGroupTwoMatrix g`. -/
theorem quaternionGroupTwoRep_apply (g : QuaternionGroup 2) :
    quaternionGroupTwoRep g = Matrix.toLin' (quaternionGroupTwoMatrix g) :=
  (rfl)

/-- The matrix of `quaternionGroupTwoRep g` is `quaternionGroupTwoMatrix g`. -/
theorem toMatrix'_quaternionGroupTwoRep (g : QuaternionGroup 2) :
    LinearMap.toMatrix' (quaternionGroupTwoRep g) = quaternionGroupTwoMatrix g := by
  rw [quaternionGroupTwoRep_apply, LinearMap.toMatrix'_toLin']

/-- A matrix commuting with `ρ(i)` and `ρ(j)` is a scalar. -/
theorem exists_eq_smul_one_of_commute_quaternionGroupTwoMatrix {N : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : Commute N (quaternionGroupTwoMatrix (a 1)))
    (h₂ : Commute N (quaternionGroupTwoMatrix (xa 0))) :
    ∃ c : ℂ, N = c • 1 := by
  rw [quaternionGroupTwoMatrix_a_one] at h₁
  rw [quaternionGroupTwoMatrix_xa_zero] at h₂
  have h01 : -(N 0 1 * I) = I * N 0 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h₁.eq 0) 1
  have h10 : N 1 0 * I = -(I * N 1 0) := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h₁.eq 1) 0
  have s01 : N 0 0 = N 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun h₂.eq 0) 1
  have n01 : N 0 1 = 0 := by
    have h : 2 * I * N 0 1 = 0 := by linear_combination -h01
    simpa [I_ne_zero] using h
  have n10 : N 1 0 = 0 := by
    have h : 2 * I * N 1 0 = 0 := by linear_combination h10
    simpa [I_ne_zero] using h
  refine ⟨N 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [n01, n10, s01]

/-- **The commutant of `quaternionGroupTwoRep` is the scalars.** -/
theorem exists_eq_algebraMap_of_commute_quaternionGroupTwoRep (f : Module.End ℂ (Fin 2 → ℂ))
    (hf : ∀ g, Commute f (quaternionGroupTwoRep g)) :
    ∃ c : ℂ, f = algebraMap ℂ (Module.End ℂ (Fin 2 → ℂ)) c := by
  have hc (g : QuaternionGroup 2) :
      Commute (LinearMap.toMatrix' f) (quaternionGroupTwoMatrix g) := by
    rw [← toMatrix'_quaternionGroupTwoRep]
    exact (hf g).map (LinearMap.toMatrixAlgEquiv' (R := ℂ) (n := Fin 2))
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute_quaternionGroupTwoMatrix (hc (a 1)) (hc (xa 0))
  refine ⟨c, LinearMap.toMatrix'.injective ?_⟩
  rw [hc, LinearMap.toMatrix'_algebraMap, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]

/-- The character of `quaternionGroupTwoRep` is the trace of `quaternionGroupTwoMatrix`. -/
theorem character_quaternionGroupTwoRep_apply (g : QuaternionGroup 2) :
    quaternionGroupTwoRep.character g = (quaternionGroupTwoMatrix g).trace := by
  rw [Representation.character, ← toMatrix'_quaternionGroupTwoRep,
    LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2)), LinearMap.toMatrix_eq_toMatrix']

/-- The trace of `ρ(g)` is `2` at `1`, `-2` at `-1 = a 2` and `0` elsewhere. -/
theorem trace_quaternionGroupTwoMatrix (g : QuaternionGroup 2) :
    (quaternionGroupTwoMatrix g).trace = if g = 1 then 2 else if g = a 2 then -2 else 0 := by
  rw [quaternionGroupTwoMatrix_apply, Quaternion.trace_toComplexMatrix]
  rcases g with i | i
  · have h1 : (1 : ZMod (2 * 2)).val = 1 := rfl
    have h2 : (2 : ZMod (2 * 2)).val = 2 := rfl
    have h3 : (3 : ZMod (2 * 2)).val = 3 := rfl
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    · rw [ite_eq_left (by decide)]
      norm_num [Quaternion.coe_ofComplex, Quaternion.coeComplex]
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      norm_num [Quaternion.coe_ofComplex, Quaternion.coeComplex, h1]
    · rw [ite_eq_right (by decide), ite_eq_left rfl]
      norm_num [Quaternion.coe_ofComplex, Quaternion.coeComplex, h2]
    · rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      norm_num [Quaternion.coe_ofComplex, Quaternion.coeComplex, h3, pow_three]
  · have h1 : xa i ≠ 1 := by revert i; decide
    have h2 : xa i ≠ a 2 := by revert i; decide
    rw [ite_eq_right h1, ite_eq_right h2]
    simp [Quaternion.coe_ofComplex, Quaternion.coeComplex]

/-- **The character of `quaternionGroupTwoRep` is invariant under every automorphism of `Q₈`.** -/
theorem character_quaternionGroupTwoRep_mulAut_apply (τ : MulAut (QuaternionGroup 2))
    (g : QuaternionGroup 2) :
    quaternionGroupTwoRep.character (τ g) = quaternionGroupTwoRep.character g := by
  -- An automorphism fixes `-1 = a 2`, the only element of order `2`.
  have key : ∀ x : QuaternionGroup 2, x * x = 1 → x = 1 ∨ x = a 2 := by decide
  have hτ : τ (a 2) = a 2 := by
    have h2 : τ (a 2) * τ (a 2) = 1 := by
      rw [← map_mul, show (a 2 * a 2 : QuaternionGroup 2) = 1 by decide, map_one]
    refine (key _ h2).resolve_left fun h ↦ ?_
    rw [map_eq_one_iff _ τ.injective] at h
    exact absurd h (by decide)
  have h' : τ g = a 2 ↔ g = a 2 := ⟨fun h ↦ τ.injective (h.trans hτ.symm), fun h ↦ h ▸ hτ⟩
  simp only [character_quaternionGroupTwoRep_apply, trace_quaternionGroupTwoMatrix,
    map_eq_one_iff _ τ.injective, h']

end TauCeti
