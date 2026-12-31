/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Analysis.PDE.Ellipticity.SymmetricPart
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Positivity.Finset
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Data.Matrix.DotProduct

/-!
# The matrix bilinear form on Euclidean space

This file attaches to each real square matrix `A : Matrix n n ℝ` the continuous bilinear form
`TauCeti.PDE.matrixBilinearForm A : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ` given by
`(η, ξ) ↦ ηᵀ A ξ`, and collects its algebraic, topological, operator-norm, orthonormal-basis, and
pointwise quadratic-form / coercivity inequalities.

The uniform ellipticity predicate `TauCeti.PDE.UniformlyEllipticOn` built on top of this API lives
in `TauCeti.Analysis.PDE.Ellipticity.Basic`.

## Main declarations

* `TauCeti.PDE.matrixBilinearForm`: the bounded bilinear form `η, ξ ↦ ηᵀ A ξ` attached to
  a coefficient matrix.
* `TauCeti.PDE.norm_matrixBilinearForm_transpose`: transposing the coefficient matrix does not
  change the operator norm of the attached bilinear form.
* `TauCeti.PDE.matrixBilinearForm_submatrix_apply`: relabelling the rows and columns of the
  coefficient matrix relabels the coordinates of both arguments.
* `TauCeti.PDE.matrixBilinearFormLinear`: the coefficient matrix-to-bilinear-form map as a
  continuous linear map.
* `TauCeti.PDE.aestronglyMeasurable_norm_matrixBilinearForm_sub`: the deviation
  `x ↦ ‖a(x) - A‖` of an a.e. strongly measurable coefficient field from a constant matrix is a.e.
  strongly measurable.
* `TauCeti.PDE.continuousOn_of_continuousOn_matrixBilinearForm` and
  `TauCeti.PDE.continuous_of_continuous_matrixBilinearForm`: a coefficient field whose
  bilinear forms vary continuously is continuous.
* `TauCeti.PDE.matrixBilinearForm_opNorm_le_of_upper_bound`: a pointwise bilinear upper
  bound controls the operator norm of the attached matrix bilinear form.
* `TauCeti.PDE.norm_matrixBilinearForm_le_sum_abs`: the operator norm of the attached bilinear
  form is at most the sum of the absolute values of the entries.
* `TauCeti.PDE.norm_matrixBilinearForm_eq_norm_toEuclideanCLM`: the operator norm of the attached
  bilinear form is the operator norm of the matrix on Euclidean space;
  `TauCeti.PDE.norm_matrixBilinearForm_sub_eq_norm_toEuclideanCLM_sub` is its form for differences.
* `TauCeti.PDE.norm_toEuclideanCLM_apply_le`: the operator norm of the attached bilinear form
  bounds the action of the matrix on Euclidean space.
* `TauCeti.PDE.abs_sum_mul_apply_single_mul_apply_single_le`: a bilinear upper bound controls
  the pairing of the matrix with the coordinates of two continuous linear functionals.
* `TauCeti.PDE.sum_inner_mul_matrixBilinearForm`: expansion of the first argument in the
  standard orthonormal basis.
* `TauCeti.PDE.matrixBilinearForm_eq_sum_inner_transpose`: expansion of the second argument,
  `ηᵀ A ξ = ∑ⱼ ⟪η, cⱼ⟫ ξⱼ` with `cⱼ` the columns of `A`.
* `TauCeti.PDE.le_of_mul_norm_sq_le_toQuadraticForm'_le`: for a nonempty index type, two-sided
  bounds `λ ‖ξ‖² ≤ ξᵀ A ξ ≤ Λ ‖ξ‖²` force `λ ≤ Λ`.
* `TauCeti.PDE.mul_sq_mul_norm_sq_le_matrixBilinearForm_add`: the pointwise absorption
  estimate used in Caccioppoli inequalities.
* `TauCeti.PDE.norm_matrixBilinearForm_smul`: the operator norm is absolutely homogeneous in
  the coefficient matrix; `TauCeti.PDE.norm_matrixBilinearForm_inv_smul_le_of_le_mul` divides a
  matrix bounded by `ratio · λ` by `λ`, and `TauCeti.PDE.norm_matrixBilinearForm_inv_smul_le`
  divides a coefficient field bounded by `Λ ≤ ratio · λ` by `λ`.
* `TauCeti.PDE.opNorm_matrixBilinearForm_smul_one_le`: the bilinear form of `c • 1` has
  operator norm at most any bound for `|c|`.
-/

public section

namespace TauCeti

namespace PDE

open Matrix

/-! ### The matrix bilinear form -/

section BilinearForm

variable {n : Type*} [Fintype n]

/-- The continuous bilinear form attached to a real matrix on Euclidean space.

For a coefficient matrix `A`, this is the pointwise weak-form integrand
`(η, ξ) ↦ ηᵀ A ξ`. It is bundled as a continuous bilinear map so it can feed directly into
Mathlib's bounded-bilinear-form and Lax--Milgram APIs once the corresponding Sobolev spaces
are available. -/
noncomputable def matrixBilinearForm (A : Matrix n n ℝ) :
    EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap
    ((Matrix.toBilin'Aux A).comp (EuclideanSpace.equiv n ℝ).toLinearEquiv.toLinearMap
      (EuclideanSpace.equiv n ℝ).toLinearEquiv.toLinearMap)

/-- The matrix bilinear form is the dot-product expression `ηᵀ A ξ`. -/
@[simp]
lemma matrixBilinearForm_apply (A : Matrix n n ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm A η ξ = η ⬝ᵥ (A *ᵥ ξ) := by
  rw [matrixBilinearForm, LinearMap.toContinuousBilinearMap_apply, LinearMap.BilinForm.comp_apply]
  simp [Matrix.toBilin'Aux, Matrix.toLinearMap₂'Aux, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_left_comm, mul_comm]

/-- On the line, the bilinear form of a `1 × 1` matrix is the product of the two coordinates with
its single entry. -/
lemma matrixBilinearForm_fin_one_apply (A : Matrix (Fin 1) (Fin 1) ℝ)
    (η ξ : EuclideanSpace ℝ (Fin 1)) : matrixBilinearForm A η ξ = η 0 * A 0 0 * ξ 0 := by
  simp [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, mul_assoc]

/-- Matrix bilinear forms are linear in scalar multiplication of the coefficient matrix. -/
lemma matrixBilinearForm_smul_apply (c : ℝ) (A : Matrix n n ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm (c • A) η ξ = c * matrixBilinearForm A η ξ := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply, smul_mulVec, dotProduct_smul]
  simp [smul_eq_mul]

/-- Matrix bilinear forms are additive in the coefficient matrix. -/
lemma matrixBilinearForm_add_apply (A B : Matrix n n ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm (A + B) η ξ = matrixBilinearForm A η ξ + matrixBilinearForm B η ξ := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply, matrixBilinearForm_apply,
    add_mulVec, dotProduct_add]

/-- Transposing the coefficient matrix swaps the arguments of the bundled matrix bilinear
form. -/
lemma matrixBilinearForm_transpose_apply (A : Matrix n n ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm Aᵀ η ξ = matrixBilinearForm A ξ η := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply, Matrix.dotProduct_transpose_mulVec]

/-- Transposing the coefficient matrix does not change the operator norm of the bundled matrix
bilinear form: the form of `Aᵀ` is the flip of that of `A`. -/
@[simp]
lemma norm_matrixBilinearForm_transpose (A : Matrix n n ℝ) :
    ‖matrixBilinearForm Aᵀ‖ = ‖matrixBilinearForm A‖ := by
  rw [← ContinuousLinearMap.opNorm_flip (matrixBilinearForm A)]
  congr 1
  ext η ξ
  exact matrixBilinearForm_transpose_apply A η ξ

/-- Relabelling the rows and columns of the coefficient matrix by `σ : m ≃ n` relabels the
coordinates of both arguments of the bundled matrix bilinear form. -/
lemma matrixBilinearForm_submatrix_apply {m : Type*} [Fintype m] (σ : m ≃ n) (A : Matrix n n ℝ)
    (η ξ : EuclideanSpace ℝ m) :
    matrixBilinearForm (A.submatrix σ σ) η ξ =
      matrixBilinearForm A (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ η)
        (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ ξ) := by
  rw [matrixBilinearForm_apply, matrixBilinearForm_apply, LinearIsometryEquiv.ofLp_piLpCongrLeft,
    LinearIsometryEquiv.ofLp_piLpCongrLeft, ← comp_equiv_symm_dotProduct_reindex_mulVec σ σ]
  simp

/-- The bundled bilinear form of the symmetric part is the average of the original bilinear
form and its transpose. -/
lemma matrixBilinearForm_coefficientSymmetricPart_apply (A : Matrix n n ℝ)
    (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm (coefficientSymmetricPart A) η ξ =
      (matrixBilinearForm A η ξ + matrixBilinearForm A ξ η) / 2 := by
  rw [coefficientSymmetricPart_def, matrixBilinearForm_smul_apply, matrixBilinearForm_add_apply,
    matrixBilinearForm_transpose_apply]
  ring

/-- The principal coefficient matrix-to-bilinear-form map as a continuous linear map. -/
noncomputable def matrixBilinearFormLinear :
    Matrix n n ℝ →L[ℝ] EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A =>
        matrixBilinearForm A
      map_add' := by
        intro A B
        ext η ξ
        exact matrixBilinearForm_add_apply A B η ξ
      map_smul' := by
        intro r A
        ext η ξ
        exact matrixBilinearForm_smul_apply r A η ξ }

/-- Applying `matrixBilinearFormLinear` recovers `matrixBilinearForm`. -/
@[simp]
lemma matrixBilinearFormLinear_apply (A : Matrix n n ℝ) :
    matrixBilinearFormLinear (n := n) A = matrixBilinearForm A :=
  by
    ext η ξ
    simp [matrixBilinearFormLinear]

/-- Matrix bilinear forms are subtractive in the coefficient matrix. -/
@[simp]
lemma matrixBilinearForm_sub (A B : Matrix n n ℝ) :
    matrixBilinearForm (A - B) = matrixBilinearForm A - matrixBilinearForm B := by
  simp only [← matrixBilinearFormLinear_apply, map_sub]

/-- Matrix bilinear forms are additive in the coefficient matrix. -/
@[simp]
lemma matrixBilinearForm_add (A B : Matrix n n ℝ) :
    matrixBilinearForm (A + B) = matrixBilinearForm A + matrixBilinearForm B := by
  simp only [← matrixBilinearFormLinear_apply, map_add]

/-- Matrix bilinear forms are homogeneous in the coefficient matrix. -/
@[simp]
lemma matrixBilinearForm_smul (c : ℝ) (A : Matrix n n ℝ) :
    matrixBilinearForm (c • A) = c • matrixBilinearForm A := by
  simp only [← matrixBilinearFormLinear_apply, map_smul]

/-- The operator norm of the matrix bilinear form is absolutely homogeneous in the coefficient
matrix. -/
lemma norm_matrixBilinearForm_smul (c : ℝ) (A : Matrix n n ℝ) :
    ‖matrixBilinearForm (c • A)‖ = |c| * ‖matrixBilinearForm A‖ := by
  rw [matrixBilinearForm_smul, ← Real.norm_eq_abs]
  -- Instance search does not find `NormSMulClass` on the space of bilinear forms, so it is passed
  -- explicitly.
  exact @norm_smul _ _ _ _ _ NormedSpace.toNormSMulClass c (matrixBilinearForm A)

/-- **Normalizing a bound on a coefficient matrix.** If the bilinear form of `A` has operator norm
at most `ratio · λ`, with `λ > 0`, then that of `λ⁻¹ A` has operator norm at most `ratio`. -/
lemma norm_matrixBilinearForm_inv_smul_le_of_le_mul {A : Matrix n n ℝ} {lam ratio : ℝ}
    (hlam : 0 < lam) (hA : ‖matrixBilinearForm A‖ ≤ ratio * lam) :
    ‖matrixBilinearForm (lam⁻¹ • A)‖ ≤ ratio := by
  rwa [norm_matrixBilinearForm_smul, abs_of_pos (inv_pos.2 hlam), inv_mul_le_iff₀ hlam, mul_comm]

/-- Dividing a coefficient field bounded by `Λ ≤ ratio · λ` by `λ > 0` gives one bounded by
`ratio`. -/
lemma norm_matrixBilinearForm_inv_smul_le {X : Type*} {lam Lam ratio : ℝ} {a : X → Matrix n n ℝ}
    (hlam : 0 < lam) (hratio : Lam ≤ ratio * lam) (hbd : ∀ x, ‖matrixBilinearForm (a x)‖ ≤ Lam)
    (x : X) : ‖matrixBilinearForm ((lam⁻¹ • a) x)‖ ≤ ratio :=
  norm_matrixBilinearForm_inv_smul_le_of_le_mul hlam ((hbd x).trans hratio)

/-- The zero coefficient matrix has the zero bilinear form. -/
@[simp]
lemma matrixBilinearForm_zero : matrixBilinearForm (0 : Matrix n n ℝ) = 0 := by
  simp only [← matrixBilinearFormLinear_apply, map_zero]

/-- The principal coefficient-to-bilinear-form map is continuous. -/
lemma continuous_matrixBilinearForm :
    Continuous (fun A : Matrix n n ℝ => matrixBilinearForm A) :=
  (matrixBilinearFormLinear (n := n)).continuous.congr fun A =>
    matrixBilinearFormLinear_apply A

/-- The deviation `x ↦ ‖a(x) - A‖` of an a.e. strongly measurable coefficient field from a constant
matrix, in the operator norm of the attached bilinear forms, is a.e. strongly measurable. -/
theorem aestronglyMeasurable_norm_matrixBilinearForm_sub {X : Type*} [MeasurableSpace X]
    {μ : MeasureTheory.Measure X} {a : X → Matrix n n ℝ}
    (ha : MeasureTheory.AEStronglyMeasurable a μ) (A : Matrix n n ℝ) :
    MeasureTheory.AEStronglyMeasurable
      (fun x => ‖matrixBilinearForm (a x) - matrixBilinearForm A‖) μ := by
  have h : Continuous fun M : Matrix n n ℝ => matrixBilinearForm (M - A) :=
    continuous_matrixBilinearForm.comp (continuous_sub_right A)
  simpa only [matrixBilinearForm_sub] using
    (Continuous.norm (E := EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ)
      h).comp_aestronglyMeasurable ha

section Continuity

variable {X : Type*} [TopologicalSpace X]

/-- A coefficient field is continuous on a set as soon as its matrix bilinear forms vary
continuously there: the entry `aⁱʲ(x)` is the value of `matrixBilinearForm (a x)` on the `i`-th
and `j`-th standard basis vectors. -/
lemma continuousOn_of_continuousOn_matrixBilinearForm {s : Set X} {a : X → Matrix n n ℝ}
    (ha : ContinuousOn (fun x => matrixBilinearForm (a x)) s) : ContinuousOn a s := by
  classical
  have hM : Continuous fun B : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n →L[ℝ] ℝ =>
      Matrix.of fun i j => B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
    continuous_matrix fun i j =>
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single i (1 : ℝ)))).continuous
  refine (hM.comp_continuousOn ha).congr fun x _ => ?_
  ext i j
  simp

/-- A coefficient field is continuous as soon as its matrix bilinear forms vary continuously. -/
lemma continuous_of_continuous_matrixBilinearForm {a : X → Matrix n n ℝ}
    (ha : Continuous fun x => matrixBilinearForm (a x)) : Continuous a :=
  continuousOn_univ.1 (continuousOn_of_continuousOn_matrixBilinearForm ha.continuousOn)

end Continuity

/-- A pointwise bilinear upper bound gives the corresponding norm estimate for the bundled
continuous bilinear form. -/
lemma norm_matrixBilinearForm_le_of_upper_bound (A : Matrix n n ℝ) {Lam : ℝ}
    (hA : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (η ξ : EuclideanSpace ℝ n) :
    ‖matrixBilinearForm A η ξ‖ ≤ Lam * ‖η‖ * ‖ξ‖ := by
  simpa [Real.norm_eq_abs] using hA η ξ

/-- A pointwise bilinear upper bound controls the operator norm of the bundled matrix
bilinear form.

This is the matrix-coefficient specialization of Mathlib's
`ContinuousLinearMap.opNorm_le_bound₂`. -/
lemma matrixBilinearForm_opNorm_le_of_upper_bound (A : Matrix n n ℝ) {Lam : ℝ}
    (hLam_nonneg : 0 ≤ Lam) (hA : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖) :
    ‖matrixBilinearForm A‖ ≤ Lam := by
  refine (matrixBilinearForm A).opNorm_le_bound₂ hLam_nonneg ?_
  intro η ξ
  exact norm_matrixBilinearForm_le_of_upper_bound A hA η ξ

/-- Young's inequality for a matrix bilinear form: for `C > 0`,
`ηᵀ A ξ ≤ C ‖η‖² / 2 + ‖A‖² ‖ξ‖² / (2 C)`, where `‖A‖` is the operator norm of the attached
bilinear form. -/
lemma matrixBilinearForm_apply_le_young (A : Matrix n n ℝ) {C : ℝ} (hC : 0 < C)
    (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm A η ξ ≤
      C / 2 * ‖η‖ ^ 2 + ‖matrixBilinearForm A‖ ^ 2 * ‖ξ‖ ^ 2 / (2 * C) := by
  have h := (le_abs_self _).trans ((matrixBilinearForm A).le_opNorm₂ η ξ)
  have key : 2 * C * matrixBilinearForm A η ξ ≤
      C ^ 2 * ‖η‖ ^ 2 + ‖matrixBilinearForm A‖ ^ 2 * ‖ξ‖ ^ 2 := by
    nlinarith [sq_nonneg (C * ‖η‖ - ‖matrixBilinearForm A‖ * ‖ξ‖)]
  rw [show C / 2 * ‖η‖ ^ 2 + ‖matrixBilinearForm A‖ ^ 2 * ‖ξ‖ ^ 2 / (2 * C) =
      (C ^ 2 * ‖η‖ ^ 2 + ‖matrixBilinearForm A‖ ^ 2 * ‖ξ‖ ^ 2) / (2 * C) by
    field_simp, le_div_iff₀ (by positivity)]
  linarith

/-- The operator norm of a matrix bilinear form is at most the sum of the absolute values of the
entries of the matrix. -/
lemma norm_matrixBilinearForm_le_sum_abs (A : Matrix n n ℝ) :
    ‖matrixBilinearForm A‖ ≤ ∑ i, ∑ j, |A i j| := by
  refine matrixBilinearForm_opNorm_le_of_upper_bound A (by positivity) fun η ξ => ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  -- `|ηᵢ Aᵢⱼ ξⱼ| ≤ |Aᵢⱼ| ‖η‖ ‖ξ‖`, since each coordinate is bounded by the Euclidean norm.
  have hη : |η i| ≤ ‖η‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le η i
  have hξ : |ξ j| ≤ ‖ξ‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ j
  rw [abs_mul, abs_mul, mul_left_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hη hξ (abs_nonneg _) (norm_nonneg _))
    (abs_nonneg _)

/-- The action of a matrix on Euclidean space is bounded by the operator norm of its bilinear
form: `‖A ξ‖² = (A ξ)ᵀ A ξ ≤ ‖A‖ ‖A ξ‖ ‖ξ‖`. -/
lemma norm_toEuclideanCLM_apply_le [DecidableEq n] (A : Matrix n n ℝ) (ξ : EuclideanSpace ℝ n) :
    ‖toEuclideanCLM (n := n) (𝕜 := ℝ) A ξ‖ ≤ ‖matrixBilinearForm A‖ * ‖ξ‖ := by
  set y := toEuclideanCLM (n := n) (𝕜 := ℝ) A ξ
  have hy : ‖y‖ ^ 2 ≤ ‖matrixBilinearForm A‖ * ‖y‖ * ‖ξ‖ := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanCLM, ← matrixBilinearForm_apply]
    exact (le_abs_self _).trans ((matrixBilinearForm A).le_opNorm₂ y ξ)
  rcases (norm_nonneg y).eq_or_lt with h0 | hpos
  · rw [← h0]
    positivity
  · nlinarith

/-- The operator norm of the bilinear form of a matrix is the operator norm of the matrix acting on
Euclidean space. -/
lemma norm_matrixBilinearForm_eq_norm_toEuclideanCLM [DecidableEq n] (A : Matrix n n ℝ) :
    ‖matrixBilinearForm A‖ = ‖toEuclideanCLM (n := n) (𝕜 := ℝ) A‖ := by
  refine le_antisymm ((matrixBilinearForm A).opNorm_le_bound₂
    (ContinuousLinearMap.opNorm_nonneg _) fun η ξ => ?_)
    ((toEuclideanCLM (n := n) (𝕜 := ℝ) A).opNorm_le_bound
      (ContinuousLinearMap.opNorm_nonneg _) (norm_toEuclideanCLM_apply_le A))
  rw [matrixBilinearForm_apply, ← inner_toEuclideanCLM, Real.norm_eq_abs, mul_assoc,
    mul_left_comm]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((toEuclideanCLM (n := n) (𝕜 := ℝ) A).le_opNorm ξ) (norm_nonneg _))

/-- The bilinear forms of two matrices are as far apart as their operators on Euclidean space. -/
lemma norm_matrixBilinearForm_sub_eq_norm_toEuclideanCLM_sub [DecidableEq n]
    (A B : Matrix n n ℝ) :
    ‖matrixBilinearForm A - matrixBilinearForm B‖ =
      ‖toEuclideanCLM (n := n) (𝕜 := ℝ) A - toEuclideanCLM (n := n) (𝕜 := ℝ) B‖ := by
  rw [← matrixBilinearForm_sub, ← map_sub, norm_matrixBilinearForm_eq_norm_toEuclideanCLM]

/-- A pointwise bilinear upper bound gives a radius-restricted estimate for the bundled
matrix bilinear form. -/
lemma matrixBilinearForm_apply_norm_le_of_upper_bound {A : Matrix n n ℝ} {Lam R S : ℝ}
    (hLam_nonneg : 0 ≤ Lam) (hA : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    {η ξ : EuclideanSpace ℝ n} (hη : ‖η‖ ≤ R) (hξ : ‖ξ‖ ≤ S) :
    ‖matrixBilinearForm A η ξ‖ ≤ Lam * R * S :=
  (matrixBilinearForm A).le_of_opNorm₂_le_of_le
    (matrixBilinearForm_opNorm_le_of_upper_bound A hLam_nonneg hA) hη hξ

/-- Adding two pointwise bilinear upper bounds adds the constants. -/
lemma abs_dotProduct_add_mulVec_le {A B : Matrix n n ℝ} {Lam Mu : ℝ}
    (hA : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hB : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (B *ᵥ ξ)| ≤ Mu * ‖η‖ * ‖ξ‖) (η ξ : EuclideanSpace ℝ n) :
    |η ⬝ᵥ ((A + B) *ᵥ ξ)| ≤ (Lam + Mu) * ‖η‖ * ‖ξ‖ := by
  rw [add_mulVec, dotProduct_add]
  calc
    |η ⬝ᵥ (A *ᵥ ξ) + η ⬝ᵥ (B *ᵥ ξ)|
        ≤ |η ⬝ᵥ (A *ᵥ ξ)| + |η ⬝ᵥ (B *ᵥ ξ)| := abs_add_le _ _
    _ ≤ Lam * ‖η‖ * ‖ξ‖ + Mu * ‖η‖ * ‖ξ‖ := add_le_add (hA η ξ) (hB η ξ)
    _ = (Lam + Mu) * ‖η‖ * ‖ξ‖ := by ring

/-- Subtracting two pointwise bilinear upper bounds adds the constants. -/
lemma abs_dotProduct_sub_mulVec_le {A B : Matrix n n ℝ} {Lam Mu : ℝ}
    (hA : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (hB : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (B *ᵥ ξ)| ≤ Mu * ‖η‖ * ‖ξ‖) (η ξ : EuclideanSpace ℝ n) :
    |η ⬝ᵥ ((A - B) *ᵥ ξ)| ≤ (Lam + Mu) * ‖η‖ * ‖ξ‖ := by
  rw [Matrix.sub_mulVec, dotProduct_sub]
  linarith [abs_sub (η ⬝ᵥ (A *ᵥ ξ)) (η ⬝ᵥ (B *ᵥ ξ)), hA η ξ, hB η ξ]

/-- The symmetric part of a pointwise bounded coefficient matrix satisfies the same bilinear
upper bound. -/
lemma abs_dotProduct_coefficientSymmetricPart_mulVec_le {A : Matrix n n ℝ} {Lam : ℝ}
    (hA : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (η ξ : EuclideanSpace ℝ n) :
    |η ⬝ᵥ (coefficientSymmetricPart A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ := by
  classical
  rw [← matrixBilinearForm_apply, matrixBilinearForm_coefficientSymmetricPart_apply]
  have hηξ : ‖matrixBilinearForm A η ξ‖ ≤ Lam * ‖η‖ * ‖ξ‖ :=
    norm_matrixBilinearForm_le_of_upper_bound A hA η ξ
  have hξη : ‖matrixBilinearForm A ξ η‖ ≤ Lam * ‖η‖ * ‖ξ‖ := by
    rw [mul_right_comm]
    exact norm_matrixBilinearForm_le_of_upper_bound A hA ξ η
  have hsum :
      ‖matrixBilinearForm A η ξ + matrixBilinearForm A ξ η‖
        ≤ 2 * (Lam * ‖η‖ * ‖ξ‖) := by
    calc
      ‖matrixBilinearForm A η ξ + matrixBilinearForm A ξ η‖
          ≤ ‖matrixBilinearForm A η ξ‖ + ‖matrixBilinearForm A ξ η‖ := norm_add_le _ _
      _ ≤ Lam * ‖η‖ * ‖ξ‖ + Lam * ‖η‖ * ‖ξ‖ := add_le_add hηξ hξη
      _ = 2 * (Lam * ‖η‖ * ‖ξ‖) := by ring
  rw [abs_div]
  rw [abs_of_pos (a := (2 : ℝ)) two_pos]
  exact (div_le_iff₀' two_pos).2 (by
    simpa [Real.norm_eq_abs] using hsum)

/-- The antisymmetric part `A - Aₛ = (A - Aᵀ) / 2` of a pointwise bounded coefficient matrix
satisfies the same bilinear upper bound. -/
lemma abs_dotProduct_sub_coefficientSymmetricPart_mulVec_le {A : Matrix n n ℝ} {Lam : ℝ}
    (hA : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (η ξ : EuclideanSpace ℝ n) :
    |η ⬝ᵥ ((A - coefficientSymmetricPart A) *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ := by
  have heq : η ⬝ᵥ ((A - coefficientSymmetricPart A) *ᵥ ξ) =
      (η ⬝ᵥ (A *ᵥ ξ) - ξ ⬝ᵥ (A *ᵥ η)) / 2 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, ← matrixBilinearForm_apply (coefficientSymmetricPart A),
      matrixBilinearForm_coefficientSymmetricPart_apply, matrixBilinearForm_apply,
      matrixBilinearForm_apply]
    ring
  rw [heq, abs_div, abs_two]
  linarith [abs_sub (η ⬝ᵥ (A *ᵥ ξ)) (ξ ⬝ᵥ (A *ᵥ η)), hA η ξ, hA ξ η, mul_right_comm Lam ‖ξ‖ ‖η‖]

/-- A matrix bilinear form in coordinates: `ηᵀ A ξ = ∑ᵢⱼ ηᵢ ξⱼ Aᵢⱼ`. -/
lemma matrixBilinearForm_apply_eq_sum (A : Matrix n n ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm A η ξ = ∑ i, ∑ j, η i * ξ j * A i j := by
  classical
  rw [matrixBilinearForm_apply, ← toLinearMap₂'_apply', toLinearMap₂'_apply]; simp [mul_assoc]

/-- If the bilinear form of `A` is bounded, `|ηᵀ A ξ| ≤ Λ ‖η‖ ‖ξ‖`, then so is its pairing with
the coordinates of two linear functionals: `|∑ᵢⱼ Aᵢⱼ L₁(eᵢ) L₂(eⱼ)| ≤ Λ ‖L₁‖ ‖L₂‖`. This bounds
the first-order cross term `∑ᵢⱼ Aᵢⱼ ∂ᵢη ∂ⱼu` of the principal part of a product. -/
lemma abs_sum_mul_apply_single_mul_apply_single_le [DecidableEq n] {A : Matrix n n ℝ} {Lam : ℝ}
    (hA : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (A *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖)
    (L₁ L₂ : EuclideanSpace ℝ n →L[ℝ] ℝ) :
    |∑ i, ∑ j, A i j * (L₁ (EuclideanSpace.single i 1) * L₂ (EuclideanSpace.single j 1))| ≤
      Lam * ‖L₁‖ * ‖L₂‖ := by
  set X := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)).symm L₁
  set Y := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ n)).symm L₂
  have hX (i : n) : L₁ (EuclideanSpace.single i 1) = X i :=
    (EuclideanSpace.toDual_symm_apply L₁ i).symm
  have hY (i : n) : L₂ (EuclideanSpace.single i 1) = Y i :=
    (EuclideanSpace.toDual_symm_apply L₂ i).symm
  have h := hA X Y
  rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map] at h
  convert h using 2
  rw [← matrixBilinearForm_apply, matrixBilinearForm_apply_eq_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hX, hY]; ring

section OrthonormalBasis

open scoped InnerProductSpace

/-- A matrix bilinear form evaluated at the `i`-th standard basis vector in its first argument
is the contraction of the `i`-th row with the second argument. -/
theorem matrixBilinearForm_basisFun_left {A : Matrix n n ℝ} (i : n)
    (ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm A (EuclideanSpace.basisFun n ℝ i) ξ =
      ∑ j, A i j * ⟪ξ, EuclideanSpace.basisFun n ℝ j⟫_ℝ := by
  classical
  simp only [EuclideanSpace.inner_basisFun_real]
  simp [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, EuclideanSpace.basisFun_apply,
    PiLp.single_apply]

/-- Expanding the first argument of a matrix bilinear form in an orthonormal basis. -/
theorem sum_inner_mul_matrixBilinearForm {A : Matrix n n ℝ} (ξ η : EuclideanSpace ℝ n) :
    ∑ i, ⟪ξ, EuclideanSpace.basisFun n ℝ i⟫_ℝ *
        matrixBilinearForm A (EuclideanSpace.basisFun n ℝ i) η = matrixBilinearForm A ξ η := by
  conv_rhs => rw [← (EuclideanSpace.basisFun n ℝ).sum_repr' ξ]
  simp [map_sum, map_smul]

/-- Expanding the second argument of a matrix bilinear form in the standard basis:
`ηᵀ A ξ = ∑ⱼ ⟪η, cⱼ⟫ ξⱼ`, where `cⱼ = Aᵀ j` is the `j`-th column of `A`. -/
theorem matrixBilinearForm_eq_sum_inner_transpose (A : Matrix n n ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm A η ξ =
      ∑ j, ⟪η, WithLp.toLp 2 (Aᵀ j)⟫_ℝ * ⟪ξ, EuclideanSpace.basisFun n ℝ j⟫_ℝ := by
  classical
  simp only [EuclideanSpace.inner_basisFun_real]
  simp only [matrixBilinearForm_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end OrthonormalBasis

end BilinearForm

/-! ### Matrix quadratic forms and pointwise coercivity -/

section QuadraticForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The identity matrix has quadratic form `‖ξ‖²`. -/
@[simp]
lemma toQuadraticForm'_one (ξ : EuclideanSpace ℝ n) :
    (1 : Matrix n n ℝ).toQuadraticForm' ξ = ‖ξ‖ ^ 2 := by
  rw [Matrix.toQuadraticForm'_apply, one_mulVec]
  simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq ξ).symm

/-- Two-sided bounds `λ ‖ξ‖² ≤ ξᵀ A ξ ≤ Λ ‖ξ‖²` on the quadratic form of a square matrix over a
nonempty index type force `λ ≤ Λ`. -/
theorem le_of_mul_norm_sq_le_toQuadraticForm'_le [Nonempty n] {A : Matrix n n ℝ} {lam Lam : ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hA' : ∀ ξ : EuclideanSpace ℝ n, A.toQuadraticForm' ξ ≤ Lam * ‖ξ‖ ^ 2) : lam ≤ Lam := by
  simpa using (hA (EuclideanSpace.single (Classical.arbitrary n) 1)).trans (hA' _)

/-- The matrix bilinear form associated to the identity matrix is the Euclidean dot product. -/
lemma matrixBilinearForm_one_apply (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm (1 : Matrix n n ℝ) η ξ = η ⬝ᵥ ξ := by
  rw [matrixBilinearForm_apply, one_mulVec]

/-- The scalar identity matrix has quadratic form `c ‖ξ‖²`. -/
lemma toQuadraticForm'_smul_one (c : ℝ) (ξ : EuclideanSpace ℝ n) :
    (c • (1 : Matrix n n ℝ)).toQuadraticForm' ξ = c * ‖ξ‖ ^ 2 := by
  rw [toQuadraticForm'_smul, _root_.smul_apply, smul_eq_mul, toQuadraticForm'_one]

/-- The matrix bilinear form associated to `c • 1` is `c` times the Euclidean dot product. -/
lemma matrixBilinearForm_smul_one_apply (c : ℝ) (η ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm (c • (1 : Matrix n n ℝ)) η ξ = c * (η ⬝ᵥ ξ) := by
  rw [matrixBilinearForm_smul_apply, matrixBilinearForm_one_apply]

/-- The quadratic part of the matrix bilinear form is the matrix quadratic form. -/
lemma matrixBilinearForm_self (A : Matrix n n ℝ) (ξ : EuclideanSpace ℝ n) :
    matrixBilinearForm A ξ ξ = A.toQuadraticForm' ξ := by
  rw [matrixBilinearForm_apply, Matrix.toQuadraticForm'_apply]

/-- The difference of two matrix bilinear forms with the same first argument `g` splits as
`gᵀ M (g + h) - gᵀ N h = gᵀ M g + gᵀ (M - N) h`. With `M` and `N` a coefficient frozen at two
functions, this is the identity behind comparison and monotonicity estimates for quasilinear
operators. -/
lemma matrixBilinearForm_add_sub_matrixBilinearForm (M N : Matrix n n ℝ)
    (g h : EuclideanSpace ℝ n) :
    matrixBilinearForm M g (g + h) - matrixBilinearForm N g h =
      M.toQuadraticForm' g + g ⬝ᵥ ((M - N) *ᵥ h) := by
  rw [map_add, matrixBilinearForm_self]
  simp only [matrixBilinearForm_apply, Matrix.sub_mulVec, dotProduct_sub]
  ring

/-- Every matrix quadratic form is bounded above by the operator norm of the matrix bilinear form
times `‖ξ‖²`. -/
lemma toQuadraticForm'_le_norm_matrixBilinearForm_mul_sq (A : Matrix n n ℝ)
    (ξ : EuclideanSpace ℝ n) : A.toQuadraticForm' ξ ≤ ‖matrixBilinearForm A‖ * ‖ξ‖ ^ 2 := by
  rw [← matrixBilinearForm_self, sq, ← mul_assoc]
  exact (Real.le_norm_self _).trans ((matrixBilinearForm A).le_opNorm₂ ξ ξ)

/-- The symmetric part has the same quadratic form as the original coefficient matrix. -/
@[simp]
lemma toQuadraticForm'_coefficientSymmetricPart (A : Matrix n n ℝ) (ξ : EuclideanSpace ℝ n) :
    (coefficientSymmetricPart A).toQuadraticForm' ξ = A.toQuadraticForm' ξ := by
  rw [toQuadraticForm'_apply, toQuadraticForm'_apply, dotProduct_coefficientSymmetricPart_mulVec]

/-- A pointwise absorption estimate for matrix bilinear forms. If the quadratic form is
bounded below at `g` by `λ ‖g‖²`, with `λ > 0`, and the bilinear form at `(q, g)` is bounded in
absolute value by `Λ ‖q‖ ‖g‖`, then the cross term in `A(z²g + 2zwq, g)` is absorbed by half of the
elliptic term and a multiple of `w²‖q‖²`. -/
theorem mul_sq_mul_norm_sq_le_matrixBilinearForm_add {A : Matrix n n ℝ} {lam Lam : ℝ}
    (hlam : 0 < lam) (z w : ℝ) (g q : EuclideanSpace ℝ n)
    (hlower : lam * ‖g‖ ^ 2 ≤ A.toQuadraticForm' g)
    (hupper : |q ⬝ᵥ (A *ᵥ g)| ≤ Lam * ‖q‖ * ‖g‖) :
    lam * (z ^ 2 * ‖g‖ ^ 2) ≤
      matrixBilinearForm A (z • (z • g + w • q) + (z * w) • q) g
        + lam / 2 * (z ^ 2 * ‖g‖ ^ 2) + 2 * Lam ^ 2 / lam * (‖q‖ ^ 2 * w ^ 2) := by
  have hexp : matrixBilinearForm A (z • (z • g + w • q) + (z * w) • q) g =
      z ^ 2 * A.toQuadraticForm' g + 2 * (z * w) * (q ⬝ᵥ (A *ᵥ g)) := by
    rw [← matrixBilinearForm_self, ← matrixBilinearForm_apply]
    simp only [map_add, map_smul, _root_.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  -- Weighted Young inequality `2 X Y ≤ (λ/2) X² + (2/λ) Y²` for `X = |z| ‖g‖` and
  -- `Y = Λ |w| ‖q‖`: Mathlib's `two_mul_le_add_mul_sq` at weight `ε = λ/2`.
  have hyoung : 2 * (|z| * ‖g‖) * (Lam * |w| * ‖q‖) ≤
      lam / 2 * (|z| * ‖g‖) ^ 2 + 2 / lam * (Lam * |w| * ‖q‖) ^ 2 := by
    have h := two_mul_le_add_mul_sq (a := |z| * ‖g‖) (b := Lam * |w| * ‖q‖)
      (ε := lam / 2) (by linarith)
    rwa [inv_div] at h
  have hzw : |2 * (z * w) * (q ⬝ᵥ (A *ᵥ g))| ≤ 2 * (|z| * ‖g‖) * (Lam * |w| * ‖q‖) := by
    rw [abs_mul, abs_mul, abs_mul, abs_two]
    calc 2 * (|z| * |w|) * |q ⬝ᵥ (A *ᵥ g)| ≤ 2 * (|z| * |w|) * (Lam * ‖q‖ * ‖g‖) := by
          gcongr
      _ = 2 * (|z| * ‖g‖) * (Lam * |w| * ‖q‖) := by ring
  have hsqz : |z| ^ 2 = z ^ 2 := sq_abs z
  have hsqw : |w| ^ 2 = w ^ 2 := sq_abs w
  have hyoung' : 2 * (|z| * ‖g‖) * (Lam * |w| * ‖q‖) ≤
      lam / 2 * (z ^ 2 * ‖g‖ ^ 2) + 2 * Lam ^ 2 / lam * (‖q‖ ^ 2 * w ^ 2) := by
    refine hyoung.trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, hsqz, hsqw]
    ring
  rw [hexp]
  nlinarith [neg_abs_le (2 * (z * w) * (q ⬝ᵥ (A *ᵥ g))), sq_nonneg z,
    mul_le_mul_of_nonneg_left hlower (sq_nonneg z)]

/-- A scalar multiple of the identity has operator integrand bounded by any upper bound for
the absolute value of the scalar. -/
lemma abs_dotProduct_smul_one_mulVec_le_of_abs_le {c Lam : ℝ} (hc : |c| ≤ Lam)
    (η ξ : EuclideanSpace ℝ n) :
    |η ⬝ᵥ ((c • (1 : Matrix n n ℝ)) *ᵥ ξ)| ≤ Lam * ‖η‖ * ‖ξ‖ := by
  rw [smul_mulVec, one_mulVec, dotProduct_smul]
  simp only [smul_eq_mul, abs_mul]
  calc
    |c| * |η ⬝ᵥ ξ| ≤ |c| * (‖η‖ * ‖ξ‖) := by
      gcongr
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
        abs_real_inner_le_norm η ξ
    _ ≤ Lam * ‖η‖ * ‖ξ‖ := by
      have hnorm : 0 ≤ ‖η‖ * ‖ξ‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hc hnorm

/-- A scalar multiple of the identity has operator integrand bounded by any upper bound for
the absolute value of the scalar. -/
lemma norm_matrixBilinearForm_smul_one_le_of_abs_le {c Lam : ℝ} (hc : |c| ≤ Lam)
    (η ξ : EuclideanSpace ℝ n) :
    ‖matrixBilinearForm (c • (1 : Matrix n n ℝ)) η ξ‖ ≤ Lam * ‖η‖ * ‖ξ‖ :=
  norm_matrixBilinearForm_le_of_upper_bound (c • (1 : Matrix n n ℝ))
    (abs_dotProduct_smul_one_mulVec_le_of_abs_le hc) η ξ

/-- The bilinear form of a scalar multiple of the identity has operator norm at most any upper
bound for the absolute value of the scalar. -/
lemma opNorm_matrixBilinearForm_smul_one_le {c Lam : ℝ} (hc : |c| ≤ Lam) :
    ‖matrixBilinearForm (c • (1 : Matrix n n ℝ))‖ ≤ Lam :=
  matrixBilinearForm_opNorm_le_of_upper_bound _ ((abs_nonneg c).trans hc)
    (abs_dotProduct_smul_one_mulVec_le_of_abs_le hc)

/-- Adding a nonnegative quadratic form preserves a lower quadratic bound. -/
lemma lower_bound_toQuadraticForm'_add {A B : Matrix n n ℝ} {lam : ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hB : ∀ ξ : EuclideanSpace ℝ n, 0 ≤ B.toQuadraticForm' ξ) (ξ : EuclideanSpace ℝ n) :
    lam * ‖ξ‖ ^ 2 ≤ (A + B).toQuadraticForm' ξ := by
  rw [toQuadraticForm'_add, _root_.add_apply]
  exact (hA ξ).trans (le_add_of_nonneg_right (hB ξ))

/-- Adding a coefficient with a one-sided quadratic lower bound lowers a quadratic lower
bound by the size of that perturbation. -/
lemma lower_bound_toQuadraticForm'_add_of_lower_bound {A B : Matrix n n ℝ} {lam Mu : ℝ}
    (hA : ∀ ξ : EuclideanSpace ℝ n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ)
    (hB : ∀ ξ : EuclideanSpace ℝ n, -(Mu * ‖ξ‖ ^ 2) ≤ B.toQuadraticForm' ξ)
    (ξ : EuclideanSpace ℝ n) : (lam - Mu) * ‖ξ‖ ^ 2 ≤ (A + B).toQuadraticForm' ξ := by
  rw [toQuadraticForm'_add, _root_.add_apply]
  have hA_lower := hA ξ
  have hB_lower := hB ξ
  nlinarith

/-- A bilinear upper bound for a coefficient matrix bounds its quadratic form in absolute
value by the same constant. -/
lemma abs_toQuadraticForm'_le_of_abs_dotProduct_mulVec_le {B : Matrix n n ℝ} {Mu : ℝ}
    (hB : ∀ η ξ : EuclideanSpace ℝ n, |η ⬝ᵥ (B *ᵥ ξ)| ≤ Mu * ‖η‖ * ‖ξ‖) (ξ : EuclideanSpace ℝ n) :
    |B.toQuadraticForm' ξ| ≤ Mu * ‖ξ‖ ^ 2 := by
  rw [Matrix.toQuadraticForm'_apply]
  have h := hB ξ ξ
  simpa [sq, mul_assoc] using h

/-- A pointwise quadratic lower bound makes the associated matrix bilinear form coercive in
Mathlib's Lax--Milgram sense. -/
lemma isCoercive_matrixBilinearForm_of_lower_bound (A : Matrix n n ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hA : ∀ ξ : EuclideanSpace ℝ n, lam * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ) :
    IsCoercive (matrixBilinearForm A) := by
  refine ⟨lam, hlam, fun ξ => ?_⟩
  rw [matrixBilinearForm_self]
  simpa [sq, pow_two, mul_assoc] using hA ξ

/-- The identity matrix bilinear form is coercive with constant `1`. -/
lemma isCoercive_matrixBilinearForm_one :
    IsCoercive (matrixBilinearForm (1 : Matrix n n ℝ)) := by
  refine isCoercive_matrixBilinearForm_of_lower_bound (1 : Matrix n n ℝ) zero_lt_one ?_
  intro ξ
  simp

/-- A positive scalar multiple of the identity matrix gives a coercive bilinear form. -/
lemma isCoercive_matrixBilinearForm_smul_one {c : ℝ} (hc : 0 < c) :
    IsCoercive (matrixBilinearForm (c • (1 : Matrix n n ℝ))) := by
  refine isCoercive_matrixBilinearForm_of_lower_bound (c • (1 : Matrix n n ℝ)) hc ?_
  intro ξ
  simp

end QuadraticForm

end PDE

end TauCeti

namespace Continuous

variable {n X : Type*} [Fintype n] [TopologicalSpace X]

/-- A continuous principal coefficient field gives a continuous field of principal bilinear
forms. -/
lemma matrixBilinearForm {a : X → Matrix n n ℝ} (ha : Continuous a) :
    Continuous (fun x => TauCeti.PDE.matrixBilinearForm (a x)) :=
  TauCeti.PDE.continuous_matrixBilinearForm.comp ha

end Continuous

namespace ContinuousOn

variable {n : Type*} [Fintype n]
variable {X : Type*} [TopologicalSpace X]

/-- A continuous principal coefficient field on a set gives a continuous field of principal
bilinear forms on that set. -/
lemma matrixBilinearForm {s : Set X} {a : X → Matrix n n ℝ} (ha : ContinuousOn a s) :
    ContinuousOn (fun x => TauCeti.PDE.matrixBilinearForm (a x)) s :=
  TauCeti.PDE.continuous_matrixBilinearForm.comp_continuousOn ha

end ContinuousOn

namespace ContinuousWithinAt

variable {n X : Type*} [Fintype n] [TopologicalSpace X]

/-- A principal coefficient field continuous within a set at a point gives a field of principal
bilinear forms continuous within that set at that point. -/
lemma matrixBilinearForm {s : Set X} {x : X} {a : X → Matrix n n ℝ}
    (ha : ContinuousWithinAt a s x) :
    ContinuousWithinAt (fun y => TauCeti.PDE.matrixBilinearForm (a y)) s x :=
  TauCeti.PDE.continuous_matrixBilinearForm.continuousAt.comp_continuousWithinAt ha

end ContinuousWithinAt
