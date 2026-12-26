/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Action.TwistedConj
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection

/-!
# Twisted conjugacy for the quaternionic real form of GL₂

For the central cocharacter sending a scalar to the corresponding scalar matrix,
the real Weil group relation at the lift of complex conjugation reads
`A * A.map star = -1`. We give a normal form for this equation and identify the
stabilizer of its standard representative with the Hamilton quaternion units.
Here `map star` conjugates entries without transposing.

See Kottwitz, *B(G) for all local and global fields*, §10.2.
-/

public section

open scoped Matrix Quaternion

namespace Matrix

/-- Every conjugate-linear operator on complex two-space squaring to minus the identity
has the standard quaternionic matrix in a suitable basis. -/
theorem exists_mul_map_star_eq_mul_of_mul_map_star_eq_neg_one
    {A : Matrix (Fin 2) (Fin 2) ℂ} (h : A * A.map star = -1) :
    ∃ P : (Matrix (Fin 2) (Fin 2) ℂ)ˣ, A * P.val.map star = P.val * !![0, 1; -1, 0] := by
  have h₀ := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B 0 0) h
  have h₁ := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B 1 0) h
  have hn : A 1 0 ≠ 0 := by
    intro hz
    have he : Complex.normSq (A 0 0) = -1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hz, Complex.mul_conj] using congrArg Complex.re h₀
    exact (Complex.normSq_nonneg (A 0 0)).not_gt (by rw [he]; norm_num)
  -- Use the first coordinate vector and the negative of its image.
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, -A 0 0; 0, -A 1 0]
  have hu : IsUnit P := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    simp [P, det_fin_two, hn]
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec]
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P, Matrix.mul_apply, Fin.sum_univ_two, ← neg_add, h₀, h₁]

end Matrix

namespace Quaternion

/-- An invertible matrix in the quaternionic real form lifts to a quaternion unit. -/
theorem mem_range_units_map_toComplexMatrix_iff {M : (Matrix (Fin 2) (Fin 2) ℂ)ˣ} :
    M ∈ (Units.map toComplexMatrix.toMonoidHom).range ↔ M.val ∈ Set.range toComplexMatrix := by
  have hcoe (q : ℍ[ℝ]ˣ) : (Units.map toComplexMatrix.toMonoidHom q).val = toComplexMatrix q.val :=
    Units.coe_map _ _
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.val, (hcoe q).symm⟩
  · rintro ⟨q, hq⟩
    have hn : q ≠ 0 := by
      rintro rfl
      exact M.ne_zero (hq.symm.trans (map_zero _))
    exact ⟨Units.mk0 q hn, Units.ext ((hcoe _).trans hq)⟩

open TauCeti Matrix

/-- The Hamilton quaternion units are the twisted stabilizer of the Weyl element
for the action of complex conjugation on GL₂. -/
theorem range_units_map_toComplexMatrix_eq_stabilizer :
    (Units.map toComplexMatrix.toMonoidHom).range =
      @MulAction.stabilizer _ _ _ (GeneralLinearGroup.map (starRingEnd ℂ)).twistedConjAction
        (transvectionWeylElement (A := ℂ) (zero_ne_one : (0 : Fin 2) ≠ 1)) := by
  ext M
  rw [mem_range_units_map_toComplexMatrix_iff, mem_range_toComplexMatrix_iff_mul_map_star,
    MonoidHom.mem_stabilizer_twistedConjAction_iff, mul_inv_eq_iff_eq_mul, Units.ext_iff,
    Units.val_mul, Units.val_mul, coe_transvectionWeylElement_fin_two]
  -- The general linear group map applies the ring homomorphism entrywise.
  exact eq_comm

end Quaternion
