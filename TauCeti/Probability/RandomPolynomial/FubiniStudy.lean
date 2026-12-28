/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import TauCeti.Probability.RandomPolynomial.ZeroGram
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.PosDef.Smul
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# The Fubini–Study pull-back for systems of random linear combinations

Let `S` be the covariance matrix of a random coefficient vector `a`, let `q(x, y) = x ⬝ᵥ S *ᵥ y`,
and let `φ i` be real functions on `ℝᵐ`. The value of `∑ i, a i * φ i` at `t` and its partial
derivatives have the covariances `q(v, v)`, `q(v, wⱼ)` and `q(wⱼ, wₖ)`, where `v = (φ i t)ᵢ` and
`wⱼ = (∂ⱼ φ i (t))ᵢ`. The matrix

`Gⱼₖ = (q(v, v) q(wⱼ, wₖ) - q(v, wⱼ) q(v, wₖ)) / q(v, v)²`

is the pull-back of the Fubini–Study metric of the form `q` along the map `t ↦ [v(t)]` to
projective space. For `m` independent centred Gaussian coefficient vectors with covariance `S`, the
Edelman–Kostlan intensity of the common zeros of the `m` random functions is
`π^(-(m+1)/2) Γ((m+1)/2) (det G)^(1/2)`.

Two facts make `G` useful. First, `q(v, v) G` is the covariance matrix of the gradient after linear
regression on the value; so the value and the gradient are jointly nondegenerate exactly when
`q(v, v) > 0` and `G` is positive definite. Second, `G` is a projective quantity: if the `φ i` are
differentiable at `t`, it does not change when they are all multiplied by one function that is
differentiable at `t` and does not vanish there.

## Main definitions

* `Matrix.fubiniStudyPullback`: the matrix `G`.
* `Matrix.gradientResidualMatrix`: the vectors `wⱼ - (q(v, wⱼ) / q(v, v)) v`.
* `Matrix.commonZeroIntensity`: the Edelman–Kostlan intensity of common zeros.

## Main results

* `Matrix.IsHermitian.transpose_mul_mul_gradientResidualMatrix`: the residual vectors have Gram
  matrix `q(v, v) G` for the form `q`.
* `Matrix.PosSemidef.fubiniStudyPullback`: `G` is positive semidefinite if `S` is.
* `Matrix.IsSymm.posDef_transpose_mul_mul_gradientValueMatrix_iff`: the covariance matrix of
  gradient and value is positive definite if and only if `q(v, v) > 0` and `G` is positive definite.
* `Matrix.IsHermitian.fubiniStudyPullback_mul`: `G` is unchanged when the functions,
  differentiable at `t`, are multiplied by one function differentiable and nonzero at `t`.
* `Matrix.measurable_fubiniStudyPullback`: `G` is a measurable function of `t` if the `φ i` are.
* `Matrix.commonZeroIntensity_congr`, `Matrix.IsHermitian.commonZeroIntensity_mul` and
  `Matrix.measurable_commonZeroIntensity`: the intensity is local, invariant under the same
  rescaling, and measurable.
* `Matrix.fubiniStudyPullback_comp_apply_default` and
  `Matrix.PosSemidef.commonZeroIntensity_comp_apply_default`: in one variable `G` is the Gram
  expression `Matrix.zeroGram` divided by `q(v, v)²`, and the intensity is `Matrix.zeroIntensity`.

## References

* A. Edelman and E. Kostlan, *How many zeros of a random polynomial are real?*, Bull. Amer. Math.
  Soc. (N.S.) 32 (1995), 1–37, §4.4 and Theorem 7.1.
-/

public section

noncomputable section

open Matrix Real

variable {ι κ : Type*} [DecidableEq κ]

namespace TauCeti

/-- The coefficient vectors of the gradient and the value at `t` of the linear combinations of the
functions `φ i`: column `inl j` is `(∂ⱼ φ i (t))ᵢ` and column `inr ()` is `(φ i t)ᵢ`. -/
def gradientValueMatrix (φ : ι → EuclideanSpace ℝ κ → ℝ) (t : EuclideanSpace ℝ κ) :
    Matrix ι (κ ⊕ Unit) ℝ :=
  Matrix.of fun i ↦ Sum.elim (fun j ↦ fderiv ℝ (φ i) t (EuclideanSpace.single j 1)) fun _ ↦ φ i t

@[simp]
theorem gradientValueMatrix_inl (φ : ι → EuclideanSpace ℝ κ → ℝ) (t : EuclideanSpace ℝ κ) (i : ι)
    (j : κ) : gradientValueMatrix φ t i (.inl j) =
      fderiv ℝ (φ i) t (EuclideanSpace.single j 1) := (rfl)

@[simp]
theorem gradientValueMatrix_inr (φ : ι → EuclideanSpace ℝ κ → ℝ) (t : EuclideanSpace ℝ κ) (i : ι)
    (u : Unit) : gradientValueMatrix φ t i (.inr u) = φ i t := (rfl)

/-- The gradient columns of the matrix of gradient and value. -/
theorem col_gradientValueMatrix_inl (φ : ι → EuclideanSpace ℝ κ → ℝ) (t : EuclideanSpace ℝ κ)
    (j : κ) : (gradientValueMatrix φ t).col (.inl j) =
      fun i ↦ fderiv ℝ (φ i) t (EuclideanSpace.single j 1) := by
  ext i
  rw [Matrix.col_apply, gradientValueMatrix_inl]

/-- The value column of the matrix of gradient and value. -/
theorem col_gradientValueMatrix_inr (φ : ι → EuclideanSpace ℝ κ → ℝ) (t : EuclideanSpace ℝ κ)
    (u : Unit) : (gradientValueMatrix φ t).col (.inr u) = (φ · t) := by
  ext i
  rw [Matrix.col_apply, gradientValueMatrix_inr]

end TauCeti

open TauCeti

namespace Matrix

variable [Fintype ι]

/-- The pull-back of the Fubini–Study metric of the form `q(x, y) = x ⬝ᵥ S *ᵥ y` along
`t ↦ v(t) = (φ i t)ᵢ`: entry `(j, k)` is
`(q(v, v) q(∂ⱼv, ∂ₖv) - q(v, ∂ⱼv) q(v, ∂ₖv)) / q(v, v)²`. Where `q(v, v) = 0` it is `0`. -/
def fubiniStudyPullback (S : Matrix ι ι ℝ) (φ : ι → EuclideanSpace ℝ κ → ℝ)
    (t : EuclideanSpace ℝ κ) : Matrix κ κ ℝ :=
  let v : ι → ℝ := fun i ↦ φ i t
  let w : κ → ι → ℝ := fun j i ↦ fderiv ℝ (φ i) t (EuclideanSpace.single j 1)
  Matrix.of fun j k ↦
    ((v ⬝ᵥ S *ᵥ v) * (w j ⬝ᵥ S *ᵥ w k) - (v ⬝ᵥ S *ᵥ w j) * (v ⬝ᵥ S *ᵥ w k)) / (v ⬝ᵥ S *ᵥ v) ^ 2

/-- The entries of the pulled-back Fubini–Study metric. -/
theorem fubiniStudyPullback_apply (S : Matrix ι ι ℝ) (φ : ι → EuclideanSpace ℝ κ → ℝ)
    (t : EuclideanSpace ℝ κ) (j k : κ) :
    S.fubiniStudyPullback φ t j k =
      (((φ · t) ⬝ᵥ S *ᵥ (φ · t)) *
          ((fun i ↦ fderiv ℝ (φ i) t (EuclideanSpace.single j 1)) ⬝ᵥ
            S *ᵥ (fun i ↦ fderiv ℝ (φ i) t (EuclideanSpace.single k 1))) -
        ((φ · t) ⬝ᵥ S *ᵥ (fun i ↦ fderiv ℝ (φ i) t (EuclideanSpace.single j 1))) *
          ((φ · t) ⬝ᵥ S *ᵥ (fun i ↦ fderiv ℝ (φ i) t (EuclideanSpace.single k 1)))) /
        ((φ · t) ⬝ᵥ S *ᵥ (φ · t)) ^ 2 := (rfl)

/-- The pulled-back Fubini–Study metric is `0` where `q(v, v) = 0`. -/
theorem fubiniStudyPullback_eq_zero {S : Matrix ι ι ℝ} {φ : ι → EuclideanSpace ℝ κ → ℝ}
    {t : EuclideanSpace ℝ κ} (h : (φ · t) ⬝ᵥ S *ᵥ (φ · t) = 0) :
    S.fubiniStudyPullback φ t = 0 := by
  ext j k
  simp [fubiniStudyPullback_apply, h]

/-- The coefficient vectors of the gradient after linear regression on the value: column `j` is
`∂ⱼv - (q(v, ∂ⱼv) / q(v, v)) v`, for `v = (φ i t)ᵢ` and `q(x, y) = x ⬝ᵥ S *ᵥ y`. -/
def gradientResidualMatrix (S : Matrix ι ι ℝ) (φ : ι → EuclideanSpace ℝ κ → ℝ)
    (t : EuclideanSpace ℝ κ) : Matrix ι κ ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (φ i) t (EuclideanSpace.single j 1) -
    ((φ · t) ⬝ᵥ S *ᵥ (fun i ↦ fderiv ℝ (φ i) t (EuclideanSpace.single j 1))) /
      ((φ · t) ⬝ᵥ S *ᵥ (φ · t)) * φ i t

/-- The entries of the residual vectors of the gradient. -/
theorem gradientResidualMatrix_apply (S : Matrix ι ι ℝ) (φ : ι → EuclideanSpace ℝ κ → ℝ)
    (t : EuclideanSpace ℝ κ) (i : ι) (j : κ) :
    S.gradientResidualMatrix φ t i j = fderiv ℝ (φ i) t (EuclideanSpace.single j 1) -
      ((φ · t) ⬝ᵥ S *ᵥ (fun i ↦ fderiv ℝ (φ i) t (EuclideanSpace.single j 1))) /
        ((φ · t) ⬝ᵥ S *ᵥ (φ · t)) * φ i t := (rfl)

variable {S : Matrix ι ι ℝ} {φ ψ : ι → EuclideanSpace ℝ κ → ℝ} {t : EuclideanSpace ℝ κ}

/-- The columns of the residual matrix, as combinations of the gradient and value vectors. -/
private theorem col_gradientResidualMatrix (S : Matrix ι ι ℝ) (φ : ι → EuclideanSpace ℝ κ → ℝ)
    (t : EuclideanSpace ℝ κ) (j : κ) :
    (S.gradientResidualMatrix φ t).col j =
      (fun i ↦ fderiv ℝ (φ i) t (EuclideanSpace.single j 1)) -
        (((φ · t) ⬝ᵥ S *ᵥ (fun i ↦ fderiv ℝ (φ i) t (EuclideanSpace.single j 1))) /
          ((φ · t) ⬝ᵥ S *ᵥ (φ · t))) • (φ · t) := by
  ext i
  simp [gradientResidualMatrix_apply]

/-- If `q(v, v) ≠ 0`, the residual vectors of the gradient are `q`-orthogonal to the value
vector `v`. -/
theorem dotProduct_mulVec_col_gradientResidualMatrix_eq_zero
    (hq : (φ · t) ⬝ᵥ S *ᵥ (φ · t) ≠ 0) (j : κ) :
    (φ · t) ⬝ᵥ S *ᵥ (S.gradientResidualMatrix φ t).col j = 0 := by
  rw [col_gradientResidualMatrix, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, div_mul_cancel₀ _ hq, sub_self]

/-- **The covariance of the gradient residuals.** If `q(v, v) ≠ 0`, the residual vectors of the
gradient have Gram matrix `q(v, v) G` for the form `q`, where `G` is the pulled-back Fubini–Study
metric. So `q(v, v) G` is the covariance matrix of the gradient after regression on the value. -/
theorem IsHermitian.transpose_mul_mul_gradientResidualMatrix (hS : S.IsHermitian)
    (hq : (φ · t) ⬝ᵥ S *ᵥ (φ · t) ≠ 0) :
    (S.gradientResidualMatrix φ t)ᵀ * S * S.gradientResidualMatrix φ t =
      ((φ · t) ⬝ᵥ S *ᵥ (φ · t)) • S.fubiniStudyPullback φ t := by
  ext j k
  have hsymm : S.IsSymm := hS.isSymm
  rw [← conjTranspose_eq_transpose_of_trivial, conjTranspose_mul_mul_apply, star_trivial,
    col_gradientResidualMatrix, col_gradientResidualMatrix,
    hsymm.sub_smul_dotProduct_mulVec_sub_smul hq, Matrix.smul_apply, fubiniStudyPullback_apply,
    smul_eq_mul]
  field_simp

/-- The pulled-back Fubini–Study metric is positive semidefinite if the form `q` is. -/
theorem PosSemidef.fubiniStudyPullback [Finite κ] (hS : S.PosSemidef)
    (φ : ι → EuclideanSpace ℝ κ → ℝ) (t : EuclideanSpace ℝ κ) :
    (S.fubiniStudyPullback φ t).PosSemidef := by
  have := Fintype.ofFinite κ
  have h0 : 0 ≤ (φ · t) ⬝ᵥ S *ᵥ (φ · t) := by simpa using hS.dotProduct_mulVec_nonneg (φ · t)
  rcases h0.eq_or_lt with hq | hq
  · rw [fubiniStudyPullback_eq_zero hq.symm]
    exact .zero
  · rw [← posSemidef_smul_iff_of_pos hq, ← hS.isHermitian.transpose_mul_mul_gradientResidualMatrix
      hq.ne', ← conjTranspose_eq_transpose_of_trivial]
    exact hS.conjTranspose_mul_mul_same _

/-- **Nondegeneracy of value and gradient.** The covariance matrix of the gradient and the value at
`t` of a random linear combination of the `φ i` is positive definite if and only if the variance
`q(v, v)` of the value is positive and the pulled-back Fubini–Study metric is positive definite. -/
@[simp]
theorem IsSymm.posDef_transpose_mul_mul_gradientValueMatrix_iff (hsymm : S.IsSymm) :
    ((gradientValueMatrix φ t)ᵀ * S * gradientValueMatrix φ t).PosDef ↔
      0 < (φ · t) ⬝ᵥ S *ᵥ (φ · t) ∧ (S.fubiniStudyPullback φ t).PosDef := by
  set w : κ → ι → ℝ := fun j i ↦ fderiv ℝ (φ i) t (EuclideanSpace.single j 1) with hw
  set q := (φ · t) ⬝ᵥ S *ᵥ (φ · t) with hqdef
  let A : Matrix κ κ ℝ := of fun j k ↦ w j ⬝ᵥ S *ᵥ w k
  let B : Matrix κ Unit ℝ := of fun j _ ↦ (φ · t) ⬝ᵥ S *ᵥ w j
  let D : Matrix Unit Unit ℝ := diagonal fun _ ↦ q
  have hblock : (gradientValueMatrix φ t)ᵀ * S * gradientValueMatrix φ t =
      Matrix.fromBlocks A B Bᴴ D := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    ext (j | j) (k | k) <;>
      simp only [conjTranspose_mul_mul_apply, star_trivial, fromBlocks_apply₁₁,
        fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, conjTranspose_apply, A, B, D,
        of_apply, diagonal_apply_eq, col_gradientValueMatrix_inl, col_gradientValueMatrix_inr, hw,
        hqdef]
    exact hsymm.dotProduct_mulVec_comm
  have hD : D.PosDef ↔ 0 < q := by simp [D]
  rw [hblock]
  by_cases hq : 0 < q
  · have : Invertible D := (hD.2 hq).isUnit.invertible
    have hschur : A - B * D⁻¹ * Bᴴ = q • S.fubiniStudyPullback φ t := by
      ext j k
      have hBD : (B * D⁻¹ * Bᴴ) j k =
          ((φ · t) ⬝ᵥ S *ᵥ w j) * q⁻¹ * ((φ · t) ⬝ᵥ S *ᵥ w k) := by
        simp [Matrix.mul_apply, B, D]
      have hA : A j k = w j ⬝ᵥ S *ᵥ w k := rfl
      rw [Matrix.sub_apply, hBD, hA, Matrix.smul_apply, smul_eq_mul, fubiniStudyPullback_apply,
        ← hqdef]
      simp only [hw]
      field_simp
    rw [posDef_fromBlocks₂₂_iff A B (hD.2 hq), hschur, posDef_smul_iff_of_pos hq,
      and_iff_right hq]
  · exact iff_of_false (fun h ↦ hq (hD.1 (h.submatrix Sum.inr_injective))) fun h ↦ hq h.1

/-! ### Locality and invariance under rescaling -/

/-- The pulled-back Fubini–Study metric at `t` depends only on the functions near `t`. -/
theorem fubiniStudyPullback_congr (S : Matrix ι ι ℝ) (h : ∀ i, φ i =ᶠ[nhds t] ψ i) :
    S.fubiniStudyPullback φ t = S.fubiniStudyPullback ψ t := by
  ext j k
  simp only [fubiniStudyPullback_apply, (h _).fderiv_eq, (h _).eq_of_nhds]

/-- **Projective invariance.** Let the functions `φ i` and `g` be differentiable at `t`, with
`g t ≠ 0`. Then multiplying all the `φ i` by `g` does not change the pulled-back Fubini–Study metric
at `t`. -/
theorem IsHermitian.fubiniStudyPullback_mul [Finite κ] (hS : S.IsHermitian)
    {g : EuclideanSpace ℝ κ → ℝ}
    (hg : DifferentiableAt ℝ g t) (hφ : ∀ i, DifferentiableAt ℝ (φ i) t) (hgt : g t ≠ 0) :
    S.fubiniStudyPullback (fun i x ↦ g x * φ i x) t = S.fubiniStudyPullback φ t := by
  have := Fintype.ofFinite κ
  have hsymm : S.IsSymm := hS.isSymm
  ext j k
  have hv : (fun i ↦ g t * φ i t) = g t • (φ · t) := by ext; simp
  have hw (j : κ) : (fun i ↦ fderiv ℝ (fun x ↦ g x * φ i x) t (EuclideanSpace.single j 1)) =
      g t • (fun i ↦ fderiv ℝ (φ i) t (EuclideanSpace.single j 1)) +
        fderiv ℝ g t (EuclideanSpace.single j 1) • (φ · t) := by
    ext i
    rw [fderiv_fun_mul hg (hφ i)]
    simp [mul_comm]
  simp only [fubiniStudyPullback_apply, hv, hw, mulVec_add, mulVec_smul, dotProduct_add,
    dotProduct_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hsw := hsymm.dotProduct_mulVec_comm
    (x := fun i ↦ fderiv ℝ (φ i) t (EuclideanSpace.single j 1)) (y := (φ · t))
  rw [hsw]
  rcases eq_or_ne ((φ · t) ⬝ᵥ S *ᵥ (φ · t)) 0 with hq | hq
  · simp [hq]
  · field_simp
    ring

/-! ### Measurability -/

/-- The pulled-back Fubini–Study metric of measurable functions is a measurable function of the
point. -/
theorem measurable_fubiniStudyPullback [Finite κ] (S : Matrix ι ι ℝ)
    (hφ : ∀ i, Measurable (φ i)) : Measurable (S.fubiniStudyPullback φ) := by
  have := Fintype.ofFinite κ
  refine Matrix.measurable_iff.2 fun j k ↦ ?_
  simp only [fubiniStudyPullback_apply, dotProduct, mulVec]
  fun_prop

/-! ### The intensity of common zeros -/

/-- The Edelman–Kostlan intensity `π^(-(m+1)/2) Γ((m+1)/2) (det G)^(1/2)` of the common zeros in
`ℝᵐ` of `m` independent random linear combinations of the `φ i`, whose coefficient vectors are
centred Gaussian with covariance `S`. Here `G` is `Matrix.fubiniStudyPullback`. -/
def commonZeroIntensity [Fintype κ] (S : Matrix ι ι ℝ) (φ : ι → EuclideanSpace ℝ κ → ℝ)
    (t : EuclideanSpace ℝ κ) : ℝ :=
  π ^ (-((Fintype.card κ : ℝ) + 1) / 2) * Gamma (((Fintype.card κ : ℝ) + 1) / 2) *
    √(S.fubiniStudyPullback φ t).det

/-- The intensity of common zeros in terms of the pulled-back Fubini–Study metric. -/
theorem commonZeroIntensity_def [Fintype κ] (S : Matrix ι ι ℝ) (φ : ι → EuclideanSpace ℝ κ → ℝ)
    (t : EuclideanSpace ℝ κ) :
    S.commonZeroIntensity φ t =
      π ^ (-((Fintype.card κ : ℝ) + 1) / 2) * Gamma (((Fintype.card κ : ℝ) + 1) / 2) *
        √(S.fubiniStudyPullback φ t).det := (rfl)

/-- The intensity of common zeros is nonnegative. -/
theorem commonZeroIntensity_nonneg [Fintype κ] (S : Matrix ι ι ℝ)
    (φ : ι → EuclideanSpace ℝ κ → ℝ) (t : EuclideanSpace ℝ κ) : 0 ≤ S.commonZeroIntensity φ t := by
  have : 0 < Gamma (((Fintype.card κ : ℝ) + 1) / 2) := Gamma_pos_of_pos (by positivity)
  rw [commonZeroIntensity_def]
  positivity

/-- The intensity of common zeros at `t` depends only on the functions near `t`. -/
theorem commonZeroIntensity_congr [Fintype κ] (S : Matrix ι ι ℝ) (h : ∀ i, φ i =ᶠ[nhds t] ψ i) :
    S.commonZeroIntensity φ t = S.commonZeroIntensity ψ t := by
  rw [commonZeroIntensity_def, commonZeroIntensity_def, fubiniStudyPullback_congr S h]

/-- Let the functions `φ i` and `g` be differentiable at `t`, with `g t ≠ 0`. Then multiplying all
the `φ i` by `g` does not change the intensity of common zeros at `t`. -/
theorem IsHermitian.commonZeroIntensity_mul [Fintype κ] (hS : S.IsHermitian)
    {g : EuclideanSpace ℝ κ → ℝ}
    (hg : DifferentiableAt ℝ g t) (hφ : ∀ i, DifferentiableAt ℝ (φ i) t) (hgt : g t ≠ 0) :
    S.commonZeroIntensity (fun i x ↦ g x * φ i x) t = S.commonZeroIntensity φ t := by
  rw [commonZeroIntensity_def, commonZeroIntensity_def, hS.fubiniStudyPullback_mul hg hφ hgt]

/-- The intensity of common zeros of measurable functions is a measurable function of the point. -/
theorem measurable_commonZeroIntensity [Fintype κ] (S : Matrix ι ι ℝ)
    (hφ : ∀ i, Measurable (φ i)) : Measurable (S.commonZeroIntensity φ) :=
  (measurable_fubiniStudyPullback S hφ).matrix_det.sqrt.const_mul _

/-! ### One variable -/

section Unique

variable [Unique κ]

/-- In one variable, the pulled-back Fubini–Study metric is the Gram expression of
`Matrix.zeroGram` divided by `q(v, v)²`. -/
theorem fubiniStudyPullback_comp_apply_default (S : Matrix ι ι ℝ)
    (φ : ι → ℝ → ℝ) (t : EuclideanSpace ℝ κ) (j k : κ) :
    S.fubiniStudyPullback (fun i x ↦ φ i (x default)) t j k =
      S.zeroGram φ (t default) /
        ((φ · (t default)) ⬝ᵥ S *ᵥ (φ · (t default))) ^ 2 := by
  let e : EuclideanSpace ℝ κ ≃L[ℝ] ℝ :=
    (EuclideanSpace.equiv κ ℝ).trans (ContinuousLinearEquiv.funUnique κ ℝ ℝ)
  have hd (i : ι) (j : κ) : fderiv ℝ (fun x : EuclideanSpace ℝ κ ↦ φ i (x default)) t
      (EuclideanSpace.single j 1) = deriv (φ i) (t default) := by
    have h := e.comp_right_fderiv (f := φ i) (x := t)
    have he : φ i ∘ e = fun x : EuclideanSpace ℝ κ ↦ φ i (x default) := by
      ext x
      simp [e]
    rw [he] at h
    rw [h, Subsingleton.elim j default]
    simp [e]
  simp only [fubiniStudyPullback_apply, hd, zeroGram_def, sq]

/-- In one variable, the intensity of common zeros is the Edelman–Kostlan zero intensity
`Matrix.zeroIntensity`. -/
theorem PosSemidef.commonZeroIntensity_comp_apply_default (hS : S.PosSemidef)
    (φ : ι → ℝ → ℝ) (t : EuclideanSpace ℝ κ) :
    S.commonZeroIntensity (fun i x ↦ φ i (x default)) t = S.zeroIntensity φ (t default) := by
  have hq : 0 ≤ (φ · (t default)) ⬝ᵥ S *ᵥ (φ · (t default)) := by
    simpa using hS.dotProduct_mulVec_nonneg (φ · (t default))
  rw [commonZeroIntensity_def, det_unique, fubiniStudyPullback_comp_apply_default,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hq, zeroIntensity_def, Fintype.card_unique]
  norm_num [Real.rpow_neg_one]
  rw [div_mul_eq_div_div_swap, div_eq_inv_mul _ π]

end Unique

end Matrix
