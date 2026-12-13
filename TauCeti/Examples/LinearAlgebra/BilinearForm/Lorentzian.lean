/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Minkowski
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Subspace
import TauCeti.LinearAlgebra.BilinearForm.NullHyperplane

/-!
# Examples of Lorentzian forms

* On `ℝ^{1+1} = ℝ × ℝ¹`, the Minkowski form takes the values `-1`, `0`, `1` and `-3` on `(1, 0)`,
  `(1, 1)`, `(0, 1)` and `(2, 1)`.
* On `ℝ`, the form `-x y` is Lorentzian and has no nonzero isotropic vector, so a Lorentzian form
  need not have null vectors in dimension one.
* `diag(-1, -1, 1)` on `ℝ³` is nondegenerate and has a vector of negative square, but it is not
  Lorentzian: its Gram determinant is positive.
* `diag(-1, -1, -1)` on `ℝ³` has negative Gram determinant but is not Lorentzian: it is negative
  definite, so the determinant criterion needs its condition on two-dimensional subspaces.
* On `ℝ^{1+2} = ℝ × ℝ²`, the hyperplane `{t = 0} = ker dt` is spacelike, since `dt^♯ = (-1, 0)` is
  timelike; `{x = 0} = ker dx` contains a timelike vector, since `dx^♯ = (0, e₀)` has square `1`;
  and `{t = x} = ker (dt - dx)` is null, since `(dt - dx)^♯ = (-1, -e₀)` is null. Its null vectors
  are the nonzero multiples of `(1, e₀)`.
-/

public section

open LinearMap LinearMap.BilinForm Module

namespace TauCeti.LorentzianExamples

/-- The spatial unit vector of `ℝ^{1+1}`. -/
noncomputable abbrev x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- The Minkowski form of `ℝ^{1+1}` is Lorentzian. -/
theorem isLorentzian_minkowskiForm_two :
    (minkowskiForm (EuclideanSpace ℝ (Fin 1))).IsLorentzian :=
  isLorentzian_minkowskiForm

/-- `(1, 0)` has Minkowski square `-1`. -/
theorem minkowskiForm_time :
    minkowskiForm _ ((1, 0) : ℝ × EuclideanSpace ℝ (Fin 1)) (1, 0) = -1 := by
  simp

/-- `(1, 1)` has Minkowski square `0`. -/
theorem minkowskiForm_null : minkowskiForm _ ((1, x₁) : ℝ × _) (1, x₁) = 0 := by
  rw [minkowskiForm_apply_self]
  simp

/-- `(0, 1)` has Minkowski square `1`. -/
theorem minkowskiForm_space : minkowskiForm _ ((0, x₁) : ℝ × _) (0, x₁) = 1 := by
  rw [minkowskiForm_apply_self]
  simp

/-- `(2, 1)` has Minkowski square `-4 + 1 = -3`. -/
theorem minkowskiForm_two_one : minkowskiForm _ ((2, x₁) : ℝ × _) (2, x₁) = -3 := by
  rw [minkowskiForm_apply_self]
  norm_num

/-- The form `-x y` on `ℝ`. -/
noncomputable abbrev b₀ : LinearMap.BilinForm ℝ ℝ := -LinearMap.mul ℝ ℝ

/-- On `ℝ`, the form `-x y` is Lorentzian. -/
theorem isLorentzian_b₀ : b₀.IsLorentzian := by
  refine isLorentzian_iff_exists_apply_self_neg.mpr ⟨⟨fun x y ↦ by simp [mul_comm]⟩, 1, by simp,
    fun w hw hw0 ↦ absurd (by simpa using hw) hw0⟩

/-- On `ℝ`, the Lorentzian form `-x y` has no nonzero isotropic vector. -/
theorem eq_zero_of_b₀_apply_self_eq_zero {x : ℝ} (hx : b₀ x x = 0) : x = 0 := by
  simpa using hx

/-- The form `diag(-1, -1, 1)` on `ℝ³`. -/
noncomputable abbrev b₂₁ : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal ![-1, -1, 1])

/-- The form `diag(-1, -1, -1)` on `ℝ³`. -/
noncomputable abbrev b₃ : LinearMap.BilinForm ℝ (Fin 3 → ℝ) :=
  Matrix.toBilin' (Matrix.diagonal ![-1, -1, -1])

/-- `diag(-1, -1, 1)` is nondegenerate. -/
theorem nondegenerate_b₂₁ : b₂₁.Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun ℝ (Fin 3)), toMatrix_basisFun,
    LinearMap.BilinForm.toMatrix'_toBilin', Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

/-- `diag(-1, -1, 1)` has a vector of negative square. -/
theorem b₂₁_single_zero : b₂₁ (Pi.single 0 1) (Pi.single 0 1) = -1 := by
  simp

/-- `diag(-1, -1, 1)` is not Lorentzian: it has index two. -/
theorem not_isLorentzian_b₂₁ : ¬ b₂₁.IsLorentzian := by
  rw [isLorentzian_iff_det_toMatrix_neg (Pi.basisFun ℝ (Fin 3))
    ((Matrix.isSymm_toBilin'_iff_isSymm).mpr (Matrix.isSymm_diagonal _)), toMatrix_basisFun,
    LinearMap.BilinForm.toMatrix'_toBilin', Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

/-- `diag(-1, -1, -1)` has negative Gram determinant. -/
theorem det_b₃_neg : (b₃.toMatrix (Pi.basisFun ℝ (Fin 3))).det < 0 := by
  rw [toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin', Matrix.det_diagonal]
  simp [Fin.prod_univ_succ]

/-- `diag(-1, -1, -1)` is not Lorentzian: it is negative definite on the whole space. -/
theorem not_isLorentzian_b₃ : ¬ b₃.IsLorentzian := fun hb ↦ by
  obtain ⟨w, -, hw0, hw⟩ := hb.exists_mem_ne_zero_and_apply_self_nonneg (W := ⊤) (by simp)
  have hpos : 0 < ∑ i, w i * w i := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
    exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (w j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  have hw' : b₃ w w = -∑ i, w i * w i := by
    simp only [Matrix.toBilin'_apply', dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three,
      Matrix.cons_val]
    ring
  linarith

/-! ### Hyperplanes of `ℝ^{1+2}` -/

/-- The first spatial unit vector of `ℝ^{1+2}`. -/
noncomputable abbrev e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

/-- The Minkowski form of `ℝ^{1+2}` is Lorentzian. -/
theorem isLorentzian_minkowskiForm_three :
    (minkowskiForm (EuclideanSpace ℝ (Fin 2))).IsLorentzian :=
  isLorentzian_minkowskiForm

/-- The covector `dt` on `ℝ^{1+2}`. -/
noncomputable abbrev dt : Module.Dual ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) := LinearMap.fst ℝ ℝ _

/-- The covector `dx` on `ℝ^{1+2}`, the first spatial coordinate. -/
noncomputable abbrev dx : Module.Dual ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  (innerₛₗ ℝ e₀).comp (LinearMap.snd ℝ ℝ _)

/-- `dt^♯ = (-1, 0)`. -/
theorem toDual_symm_dt :
    ((minkowskiForm _).toDual isLorentzian_minkowskiForm_three.nondegenerate).symm dt = (-1, 0) :=
  (LinearEquiv.symm_apply_eq _).mpr (LinearMap.ext fun v ↦ by simp [toDual_def])

/-- `dx^♯ = (0, e₀)`. -/
theorem toDual_symm_dx :
    ((minkowskiForm _).toDual isLorentzian_minkowskiForm_three.nondegenerate).symm dx = (0, e₀) :=
  (LinearEquiv.symm_apply_eq _).mpr (LinearMap.ext fun v ↦ by simp [toDual_def])

/-- `(dt - dx)^♯ = (-1, -e₀)`. -/
theorem toDual_symm_dt_sub_dx :
    ((minkowskiForm _).toDual isLorentzian_minkowskiForm_three.nondegenerate).symm (dt - dx) =
      (-1, -e₀) :=
  (LinearEquiv.symm_apply_eq _).mpr (LinearMap.ext fun v ↦ by simp [toDual_def, sub_eq_add_neg])

/-- The hyperplane `{t = 0}` of `ℝ^{1+2}` is spacelike. -/
theorem forall_isSpacelike_ker_dt :
    ∀ w ∈ LinearMap.ker dt, (minkowskiForm (EuclideanSpace ℝ (Fin 2))).IsSpacelike w := by
  rw [isLorentzian_minkowskiForm_three.forall_isSpacelike_ker_iff, toDual_symm_dt,
    isTimelike_iff]
  simp

/-- The hyperplane `{x = 0}` of `ℝ^{1+2}` contains a timelike vector. -/
theorem exists_isTimelike_ker_dx :
    ∃ w ∈ LinearMap.ker dx, (minkowskiForm (EuclideanSpace ℝ (Fin 2))).IsTimelike w := by
  rw [isLorentzian_minkowskiForm_three.exists_isTimelike_ker_iff
    (fun h ↦ by simpa using LinearMap.congr_fun h (0, e₀)), toDual_symm_dx]
  simp

/-- The hyperplane `{t = x}` of `ℝ^{1+2}` is null: the Minkowski form restricted to it is
degenerate. -/
theorem not_restrict_ker_dt_sub_dx_nondegenerate :
    ¬((minkowskiForm (EuclideanSpace ℝ (Fin 2))).restrict (LinearMap.ker (dt - dx))).Nondegenerate
    := by
  rw [restrict_ker_nondegenerate_iff isLorentzian_minkowskiForm_three.nondegenerate
    isSymm_minkowskiForm.isRefl (fun h ↦ by simpa using LinearMap.congr_fun h (1, 0)),
    toDual_symm_dt_sub_dx]
  simp

/-- The null vectors of the null hyperplane `{t = x}` of `ℝ^{1+2}` are the nonzero multiples of
`(1, e₀)`. -/
theorem isNull_iff_mem_span_singleton_of_mem_ker_dt_sub_dx {w : ℝ × EuclideanSpace ℝ (Fin 2)}
    (hw : w ∈ LinearMap.ker (dt - dx)) :
    (minkowskiForm _).IsNull w ↔ w ∈ ℝ ∙ (1, e₀) ∧ w ≠ 0 :=
  isLorentzian_minkowskiForm_three.isNull_iff_mem_span_singleton
    not_restrict_ker_dt_sub_dx_nondegenerate (by simp)
    (isNull_iff.mpr ⟨by simp, by simp⟩) hw

end TauCeti.LorentzianExamples
