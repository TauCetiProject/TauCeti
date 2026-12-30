/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Row reduction by a nonzero minor

Over an integral domain, a maximal linearly independent set of rows of a matrix with finitely many
columns is finite and has a nonzero maximal minor, and every other row has a nonzero multiple in its
span. So the homogeneous system given by the matrix has the same solutions as the subsystem of the
chosen rows, and one of its square submatrices of full size has nonzero determinant.

## Main results

* `Matrix.exists_det_submatrix_ne_zero_and_forall_mulVec_eq_zero`: the reduction of the homogeneous
  system `A *ᵥ y = 0` to rows carrying a nonzero maximal minor.
* `Matrix.exists_det_submatrix_ne_zero_and_forall_mulVec_eq`: its form for solvable inhomogeneous
  systems.
-/

public section

namespace Matrix

variable {R m n : Type*} [CommRing R] [IsDomain R] [DecidableEq m] [Fintype n]

/-- **Row reduction.** Over an integral domain, some rows `s` of a matrix `A` have a nonzero maximal
minor and already determine the kernel of `A`. -/
theorem exists_det_submatrix_ne_zero_and_forall_mulVec_eq_zero (A : Matrix m n R) :
    ∃ (s : Finset m) (e : s ↪ n), (A.submatrix ((↑) : s → m) e).det ≠ 0 ∧
      ∀ y, A.submatrix ((↑) : s → m) id *ᵥ y = 0 → A *ᵥ y = 0 := by
  obtain ⟨s, hs, hmax⟩ := exists_maximal_linearIndepOn R A.row
  -- The chosen rows are linearly independent in `n → R`, so there are finitely many of them.
  have : Finite s := hs.linearIndependent.finite
  obtain ⟨s, rfl⟩ := s.toFinite.exists_finset_coe
  have hli : LinearIndependent R (A.submatrix ((↑) : s → m) id).row := hs
  obtain ⟨e, he⟩ := hli.exists_det_submatrix_ne_zero
  refine ⟨s, e, he, fun y hy ↦ funext fun i ↦ ?_⟩
  have hrow (i : m) (hi : i ∈ s) : A i ⬝ᵥ y = 0 := congrFun hy ⟨i, hi⟩
  by_cases hi : i ∈ s
  · exact hrow i hi
  obtain ⟨a, ha, hspan⟩ := hmax i hi
  have hle : Submodule.span R (A.row '' s) ≤ LinearMap.ker (dotProductBilin R R |>.flip y) :=
    Submodule.span_le.mpr <| Set.forall_mem_image.mpr fun i hi ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply, dotProductBilin_apply_apply,
        row_apply']
      exact hrow i hi
  have h : (a • A i) ⬝ᵥ y = 0 := by
    simpa only [LinearMap.mem_ker, LinearMap.flip_apply, dotProductBilin_apply_apply,
      row_apply'] using hle hspan
  rw [smul_dotProduct] at h
  exact (smul_eq_zero.mp h).resolve_left ha

/-- Over an integral domain, a solvable system `A *ᵥ y = b` has the same solutions as the subsystem
of some of its rows `s`, chosen so that they have a nonzero maximal minor. -/
theorem exists_det_submatrix_ne_zero_and_forall_mulVec_eq {A : Matrix m n R} {b : m → R}
    (h : ∃ y, A *ᵥ y = b) :
    ∃ (s : Finset m) (e : s ↪ n), (A.submatrix ((↑) : s → m) e).det ≠ 0 ∧
      ∀ y, A.submatrix ((↑) : s → m) id *ᵥ y = (fun i : s ↦ b i) ↔ A *ᵥ y = b := by
  obtain ⟨s, e, he, hs⟩ := A.exists_det_submatrix_ne_zero_and_forall_mulVec_eq_zero
  obtain ⟨x, rfl⟩ := h
  refine ⟨s, e, he, fun y ↦ ⟨fun hy ↦ ?_, fun hy ↦ funext fun i ↦ congrFun hy i⟩⟩
  rw [← sub_eq_zero, ← mulVec_sub]
  refine hs _ ?_
  rw [mulVec_sub, hy]
  exact sub_self _

end Matrix
