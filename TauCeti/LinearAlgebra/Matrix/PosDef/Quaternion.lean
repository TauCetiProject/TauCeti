/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Positive definite quaternionic matrices

Defines `Matrix.QuatPosDef` for Hermitian quaternionic matrices with `(star v ⬝ᵥ (M *ᵥ v)).re > 0`
on nonzero vectors, with sum expansion (`Matrix.quatPosDef_iff_sum`), cone operations
(`Matrix.QuatPosDef.one`, `Matrix.QuatPosDef.add`, `Matrix.QuatPosDef.smul`), congruence
(`Matrix.QuatPosDef.conjTranspose_mul_mul_same`), and invertibility (`Matrix.QuatPosDef.isUnit`).
-/

public section

open scoped Matrix Quaternion

namespace Matrix

section

variable {n : Type*} [Fintype n]

/-- A quaternionic matrix `M : Matrix n n ℍ[ℝ]` is **positive definite** if it is Hermitian and
`(star v ⬝ᵥ (M *ᵥ v)).re > 0` for every nonzero vector `v : n → ℍ[ℝ]`. -/
def QuatPosDef (M : Matrix n n ℍ[ℝ]) : Prop :=
  M.IsHermitian ∧ ∀ v : n → ℍ[ℝ], v ≠ 0 → 0 < (star v ⬝ᵥ (M *ᵥ v)).re

/-- Characterization of `Matrix.QuatPosDef` via Hermitian symmetry and quadratic-form positivity. -/
theorem quatPosDef_iff (M : Matrix n n ℍ[ℝ]) :
    M.QuatPosDef ↔ M.IsHermitian ∧ ∀ v : n → ℍ[ℝ], v ≠ 0 → 0 < (star v ⬝ᵥ (M *ᵥ v)).re := Iff.rfl

/-- A positive definite quaternionic matrix is Hermitian. -/
theorem QuatPosDef.isHermitian {M : Matrix n n ℍ[ℝ]} (hM : M.QuatPosDef) : M.IsHermitian := hM.1

/-- The quadratic form `(star v ⬝ᵥ (M *ᵥ v)).re` of a positive definite quaternionic matrix is
strictly positive on nonzero vectors. -/
@[simp] theorem QuatPosDef.pos {M : Matrix n n ℍ[ℝ]} (hM : M.QuatPosDef) {v : n → ℍ[ℝ]}
    (hv : v ≠ 0) : 0 < (star v ⬝ᵥ (M *ᵥ v)).re := hM.2 v hv

/-- The identity matrix over `ℍ[ℝ]` is positive definite. -/
protected theorem QuatPosDef.one [DecidableEq n] : (1 : Matrix n n ℍ[ℝ]).QuatPosDef := by
  refine ⟨isHermitian_one, fun v hv ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : n, v i ≠ 0 := by
    by_contra h; push Not at h; exact hv (funext h)
  have hnn i : 0 ≤ (star (v i) * v i).re := by
    rw [Quaternion.star_mul_self, Quaternion.re_coe]
    exact Quaternion.normSq_nonneg
  have hpos : 0 < (star (v i₀) * v i₀).re := by
    rw [Quaternion.star_mul_self, Quaternion.re_coe]
    exact lt_of_not_ge fun h ↦ hi₀ (Quaternion.normSq_le_zero.mp h)
  have hsum : (star v ⬝ᵥ ((1 : Matrix n n ℍ[ℝ]) *ᵥ v)).re =
      ∑ i : n, (star (v i) * v i).re := by
    simpa only [dotProduct, Matrix.one_mulVec, Pi.star_apply, QuaternionAlgebra.reₗ_apply] using
      map_sum (QuaternionAlgebra.reₗ (-1 : ℝ) 0 (-1)) (fun i ↦ star (v i) * v i) Finset.univ
  rw [hsum]
  exact Finset.sum_pos' (fun i _ ↦ hnn i) ⟨i₀, Finset.mem_univ i₀, hpos⟩

/-- The sum of two positive definite quaternionic matrices is positive definite. -/
theorem QuatPosDef.add {M N : Matrix n n ℍ[ℝ]} (hM : M.QuatPosDef) (hN : N.QuatPosDef) :
    (M + N).QuatPosDef :=
  ⟨hM.1.add hN.1, fun v hv ↦ by
    simpa [Matrix.add_mulVec, dotProduct_add] using add_pos (hM.2 v hv) (hN.2 v hv)⟩

/-- A strictly positive real scalar multiple of a positive definite quaternionic matrix is
positive definite. -/
theorem QuatPosDef.smul {c : ℝ} (hc : 0 < c) {M : Matrix n n ℍ[ℝ]} (hM : M.QuatPosDef) :
    (c • M).QuatPosDef :=
  ⟨ext fun i j ↦ by simp [hM.1.apply i j], fun v hv ↦ by
    simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using mul_pos hc (hM.2 v hv)⟩

/-- Congruence `Bᴴ * M * B` by a matrix `B` with injective `mulVec` preserves
`Matrix.QuatPosDef`. -/
theorem QuatPosDef.conjTranspose_mul_mul_same {m : Type*} [Fintype m]
    {M : Matrix n n ℍ[ℝ]} {B : Matrix n m ℍ[ℝ]} (hM : M.QuatPosDef)
    (hB : Function.Injective B.mulVec) : (Bᴴ * M * B).QuatPosDef := by
  refine ⟨isHermitian_conjTranspose_mul_mul B hM.1, fun v hv ↦ ?_⟩
  have hBv : B *ᵥ v ≠ 0 := fun h ↦ hv ((hB.eq_iff' (mulVec_zero B)).mp h)
  simpa only [star_mulVec, dotProduct_mulVec, vecMul_vecMul] using hM.2 (B *ᵥ v) hBv

/-- Left multiplication by a positive definite quaternionic matrix is injective on vectors. -/
theorem QuatPosDef.mulVec_injective {M : Matrix n n ℍ[ℝ]} (hM : M.QuatPosDef) :
    Function.Injective M.mulVec := fun x y hxy ↦ by_contra fun hne ↦
  (hM.pos (sub_ne_zero.mpr hne)).ne' (by simp [mulVec_sub, hxy])

/-- A positive definite quaternionic matrix is invertible. -/
theorem QuatPosDef.isUnit [DecidableEq n] {M : Matrix n n ℍ[ℝ]} (hM : M.QuatPosDef) :
    IsUnit M := by
  refine Algebra.lmul_isUnit_iff.mp <| (LinearMap.isUnit_iff_ker_eq_bot _).mpr <|
    LinearMap.ker_eq_bot.mpr <| (injective_iff_map_eq_zero (Algebra.lmul ℝ _ M)).mpr
      fun X hX ↦ ext fun i j ↦ ?_
  have hcol : M *ᵥ (fun k ↦ X k j) = 0 := funext fun r ↦ by
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (congrFun hX r) j
  exact congrFun (hM.mulVec_injective (hcol.trans (mulVec_zero M).symm)) i

/-- Sum expansion of `Matrix.QuatPosDef` in terms of `∑ j, ∑ k, star (v j) * M j k * v k`. -/
theorem quatPosDef_iff_sum (M : Matrix n n ℍ[ℝ]) :
    M.QuatPosDef ↔ M.IsHermitian ∧ ∀ v : n → ℍ[ℝ], v ≠ 0 →
      0 < (∑ j : n, ∑ k : n, star (v j) * M j k * v k).re := by
  simp only [QuatPosDef, dotProduct, mulVec, Finset.mul_sum, mul_assoc, Pi.star_apply]

/-- A quaternionic matrix on an empty index type is vacuously positive definite. -/
theorem QuatPosDef.of_isEmpty [IsEmpty n] (M : Matrix n n ℍ[ℝ]) : M.QuatPosDef :=
  ⟨ext fun i _ ↦ isEmptyElim i, fun _ hv ↦ absurd (funext fun i ↦ isEmptyElim i) hv⟩

end

end Matrix
