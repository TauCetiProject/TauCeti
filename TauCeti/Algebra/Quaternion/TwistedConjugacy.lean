/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.ComplexMatrix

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

/-- The twisted stabilizer of the standard quaternionic matrix in GL₂ is precisely
the image of the Hamilton quaternion units. -/
theorem mem_range_units_toComplexMatrix_iff {M : (Matrix (Fin 2) (Fin 2) ℂ)ˣ} :
    M ∈ (Units.map toComplexMatrix.toMonoidHom).range ↔
      !![0, 1; -1, 0] * M.val.map star = M.val * !![0, 1; -1, 0] := by
  constructor
  · rintro ⟨q, rfl⟩
    change !![0, 1; -1, 0] * (toComplexMatrix q.val).map star =
      toComplexMatrix q.val * !![0, 1; -1, 0]
    obtain ⟨h₁, h₂⟩ := mem_range_toComplexMatrix_iff.mp ⟨q.val, rfl⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h₁, h₂]
  · intro h
    have h₀ := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B 1 0) h
    have h₁ := congrArg (fun B : Matrix (Fin 2) (Fin 2) ℂ => B 1 1) h
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
    obtain ⟨q, hq⟩ :=
      (mem_range_toComplexMatrix_iff (M := M.val)).mpr ⟨h₀.symm, h₁.symm⟩
    have hn : q ≠ 0 := by
      rintro rfl
      exact M.ne_zero (hq.symm.trans (map_zero _))
    exact ⟨Units.mk0 q hn, Units.ext hq⟩

end Quaternion
