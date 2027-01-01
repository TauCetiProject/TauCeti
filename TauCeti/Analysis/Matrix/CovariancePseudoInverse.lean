/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.MoorePenrose
public import TauCeti.Analysis.InnerProductSpace.Symmetric.Range
public import TauCeti.Analysis.SpecificLimits.RegularizedInverse
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import TauCeti.Topology.Instances.Matrix
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# The pseudoinverse of a covariance matrix

`Matrix.covariancePseudoInverse` inverts the nonzero eigenvalues of a real positive-semidefinite
matrix and vanishes on its kernel. Invalid covariance matrices give zero. This is the inverse
needed to condition a Gaussian vector on an observed block with singular covariance.

The construction uses Mathlib's finite-spectrum continuous functional calculus. Its Euclidean
operator is the existing `LinearMap.moorePenroseInverse`, so uniqueness follows from the four
Penrose equations rather than a choice of eigenbasis, and on positive-semidefinite matrices it is
the matrix Moore–Penrose inverse `Matrix.moorePenroseInverse`
(`Matrix.covariancePseudoInverse_eq_moorePenroseInverse`). Through the identity
`A⁺ = (Aᴴ A)⁺ Aᴴ`, its measurability gives that of the Moore–Penrose inverse of real rectangular
matrices, `Matrix.measurable_moorePenroseInverse`, and of the orthogonal projector `A A⁺` onto the
column space, `Matrix.measurable_rangeProj`.

## References

* R. Penrose, *A generalized inverse for matrices*, Proc. Cambridge Philos. Soc. **51** (1955),
  406–413.
* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., Wiley (2003).
-/

public section

noncomputable section

open Filter Topology
open scoped MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Invert the nonzero eigenvalues of a positive-semidefinite covariance matrix, sending zero
eigenvalues to zero. For a matrix that is not positive semidefinite, return zero. -/
def covariancePseudoInverse (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  open Classical in
  if C.PosSemidef then cfc (fun x : ℝ ↦ x⁻¹) C else 0

/-- The positive-semidefinite branch of the covariance pseudoinverse. -/
theorem covariancePseudoInverse_of_posSemidef {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    C.covariancePseudoInverse = cfc (fun x : ℝ ↦ x⁻¹) C := by
  simp [covariancePseudoInverse, hC]

/-- An invalid covariance has zero pseudoinverse. -/
@[simp]
theorem covariancePseudoInverse_of_not_posSemidef {C : Matrix ι ι ℝ}
    (hC : ¬ C.PosSemidef) : C.covariancePseudoInverse = 0 := by
  simp [covariancePseudoInverse, hC]

/-- The pseudoinverse of zero is zero, also in dimension zero. -/
@[simp]
theorem covariancePseudoInverse_zero : (0 : Matrix ι ι ℝ).covariancePseudoInverse = 0 := by
  simp [covariancePseudoInverse, PosSemidef.zero]

/-- Every covariance pseudoinverse is positive semidefinite, including the invalid branch. -/
theorem posSemidef_covariancePseudoInverse (C : Matrix ι ι ℝ) :
    C.covariancePseudoInverse.PosSemidef := by
  by_cases hC : C.PosSemidef
  · rw [covariancePseudoInverse_of_posSemidef hC, ← nonneg_iff_posSemidef]
    exact cfc_nonneg fun x hx ↦ inv_nonneg.mpr (spectrum_nonneg_of_nonneg hC.nonneg hx)
  · simp [hC, PosSemidef.zero]

/-- A covariance matrix commutes with its pseudoinverse. -/
theorem commute_covariancePseudoInverse (C : Matrix ι ι ℝ) :
    Commute C C.covariancePseudoInverse := by
  by_cases hC : C.PosSemidef
  · rw [covariancePseudoInverse_of_posSemidef hC]
    simpa only [cfc_id' ℝ C hC.isHermitian.isSelfAdjoint] using
      cfc_commute_cfc (fun x : ℝ ↦ x) (fun x ↦ x⁻¹) C
  · simp [hC]

/-- The first Penrose equation for a positive-semidefinite matrix. -/
theorem mul_covariancePseudoInverse_mul {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    C * C.covariancePseudoInverse * C = C := by
  rw [covariancePseudoInverse_of_posSemidef hC]
  rw [hC.isHermitian.mul_cfc, hC.isHermitian.cfc_mul]
  calc
    _ = cfc (fun x : ℝ ↦ x) C := cfc_congr fun x _ ↦ mul_inv_mul_cancel x
    _ = C := cfc_id' ℝ C hC.isHermitian.isSelfAdjoint

/-- The second Penrose equation holds for every matrix, including invalid covariances. -/
theorem covariancePseudoInverse_mul_self_mul (C : Matrix ι ι ℝ) :
    C.covariancePseudoInverse * C * C.covariancePseudoInverse = C.covariancePseudoInverse := by
  by_cases hC : C.PosSemidef
  · rw [covariancePseudoInverse_of_posSemidef hC]
    rw [hC.isHermitian.cfc_mul,
      ← cfc_mul _ _ _ (C.finite_real_spectrum.continuousOn _)
        (C.finite_real_spectrum.continuousOn _)]
    exact cfc_congr fun x _ ↦ by simpa only [inv_inv] using mul_inv_mul_cancel x⁻¹
  · simp [hC]

/-- The product of a covariance and its pseudoinverse is symmetric. -/
theorem isHermitian_mul_covariancePseudoInverse (C : Matrix ι ι ℝ) :
    (C * C.covariancePseudoInverse).IsHermitian := by
  by_cases hC : C.PosSemidef
  · rw [covariancePseudoInverse_of_posSemidef hC]
    rw [hC.isHermitian.mul_cfc]
    exact IsSelfAdjoint.isHermitian (IsSelfAdjoint.cfc)
  · simp [hC]

/-- The product of a covariance pseudoinverse and its covariance is symmetric. -/
theorem isHermitian_covariancePseudoInverse_mul (C : Matrix ι ι ℝ) :
    (C.covariancePseudoInverse * C).IsHermitian := by
  rw [← (commute_covariancePseudoInverse C).eq]
  exact isHermitian_mul_covariancePseudoInverse C

/-- The functional-calculus construction satisfies all four Moore–Penrose equations. -/
theorem isMoorePenroseInverse_covariancePseudoInverse {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) :
    C.toEuclideanLin.IsMoorePenroseInverse C.covariancePseudoInverse.toEuclideanLin :=
  isMoorePenroseInverse_toEuclideanLin_of_penrose (mul_covariancePseudoInverse_mul hC)
    (covariancePseudoInverse_mul_self_mul C) (isHermitian_mul_covariancePseudoInverse C)
    (isHermitian_covariancePseudoInverse_mul C)

/-- The four matrix Penrose equations characterize the covariance pseudoinverse. -/
theorem eq_covariancePseudoInverse_of_penrose {C D : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (h₁ : C * D * C = C) (h₂ : D * C * D = D)
    (h₃ : (C * D).IsHermitian) (h₄ : (D * C).IsHermitian) :
    D = C.covariancePseudoInverse :=
  toEuclideanLin.injective ((isMoorePenroseInverse_toEuclideanLin_of_penrose h₁ h₂ h₃ h₄).unique
    (isMoorePenroseInverse_covariancePseudoInverse hC))

/-- The pseudoinverse of a nonnegative diagonal covariance inverts each diagonal entry,
with the usual zero inverse on zero-variance coordinates. -/
@[simp]
theorem covariancePseudoInverse_diagonal {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (diagonal d).covariancePseudoInverse = diagonal (fun i ↦ (d i)⁻¹) := by
  refine (eq_covariancePseudoInverse_of_penrose (PosSemidef.diagonal hd) ?_ ?_ ?_ ?_).symm
  · simp only [diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_inv_mul_cancel (d i)
  · simp only [diagonal_mul_diagonal]
    congr 1
    funext i
    simpa only [inv_inv] using mul_inv_mul_cancel (d i)⁻¹
  · simp only [diagonal_mul_diagonal]
    exact isHermitian_diagonal _
  · simp only [diagonal_mul_diagonal]
    exact isHermitian_diagonal _

/-- The covariance pseudoinverse of a nonnegative multiple scales by the reciprocal. -/
theorem covariancePseudoInverse_smul (C : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (c • C).covariancePseudoInverse = c⁻¹ • C.covariancePseudoInverse := by
  rcases hc.eq_or_lt with rfl | hc
  · simp [covariancePseudoInverse_zero]
  by_cases hC : C.PosSemidef
  · have hc' : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
    have hc'' : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
    refine (eq_covariancePseudoInverse_of_penrose (hC.smul hc.le) ?_ ?_ ?_ ?_).symm
    · have h := congrArg (c • ·) (mul_covariancePseudoInverse_mul hC)
      simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc', hc''] using h
    · have h := congrArg (c⁻¹ • ·) (covariancePseudoInverse_mul_self_mul C)
      simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc', hc''] using h
    · simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc', hc''] using
        (isHermitian_mul_covariancePseudoInverse C)
    · simpa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hc', hc''] using
        (isHermitian_covariancePseudoInverse_mul C)
  · have hcC : ¬ (c • C).PosSemidef := fun h => hC (by
      simpa [smul_smul, hc.ne'] using h.smul (inv_pos.mpr hc).le)
    rw [covariancePseudoInverse_of_not_posSemidef hC, covariancePseudoInverse_of_not_posSemidef hcC,
      smul_zero]

/-- The covariance pseudoinverse of a rank-one covariance `c cᵀ` is `c cᵀ / (c ⬝ c)²`. This
includes `c = 0`, where both sides vanish. -/
@[simp]
theorem covariancePseudoInverse_vecMulVec_self (c : ι → ℝ) :
    (vecMulVec c c).covariancePseudoInverse = ((c ⬝ᵥ c) ^ 2)⁻¹ • vecMulVec c c := by
  by_cases h0 : c ⬝ᵥ c = 0
  · obtain rfl : c = 0 := dotProduct_self_eq_zero.mp h0
    simp
  have hsq : vecMulVec c c * vecMulVec c c = (c ⬝ᵥ c) • vecMulVec c c := by
    rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have hherm : (vecMulVec c c).IsHermitian := (posSemidef_vecMulVec_self c).isHermitian
  refine (eq_covariancePseudoInverse_of_penrose
    (posSemidef_vecMulVec_self c) ?_ ?_ ?_ ?_).symm <;>
    simp only [Matrix.mul_smul, Matrix.smul_mul, hsq, smul_smul]
  · rw [show ((c ⬝ᵥ c) ^ 2)⁻¹ * c ⬝ᵥ c * c ⬝ᵥ c = 1 by field_simp, one_smul]
  · congr 1
    field_simp
  · exact hherm.smul (IsSelfAdjoint.all _)
  · exact hherm.smul (IsSelfAdjoint.all _)

/-- The covariance construction agrees with the existing Moore–Penrose inverse of the
Euclidean operator. -/
theorem toEuclideanLin_covariancePseudoInverse {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    C.covariancePseudoInverse.toEuclideanLin = C.toEuclideanLin.moorePenroseInverse :=
  (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp
    (isMoorePenroseInverse_covariancePseudoInverse hC)

/-- The covariance pseudoinverse is the inverse of the covariance operator on its range,
extended by zero on the orthogonal complement. -/
theorem toEuclideanLin_covariancePseudoInverse_eq_rangeEquiv_symm_comp
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    C.covariancePseudoInverse.toEuclideanLin =
      C.toEuclideanLin.range.subtype ∘ₗ
        (isPositive_toEuclideanLin_iff.mpr hC).isSymmetric.rangeEquiv.symm.toLinearMap ∘ₗ
          C.toEuclideanLin.range.orthogonalProjectionOnto.toLinearMap := by
  rw [toEuclideanLin_covariancePseudoInverse hC]
  exact LinearMap.IsSymmetric.moorePenroseInverse_eq_rangeEquiv_symm_comp
    (isPositive_toEuclideanLin_iff.mpr hC).isSymmetric

/-- At positive-definite covariance, the pseudoinverse is the ordinary inverse. -/
theorem covariancePseudoInverse_of_posDef {C : Matrix ι ι ℝ} (hC : C.PosDef) :
    C.covariancePseudoInverse = C⁻¹ := by
  rw [covariancePseudoInverse_of_posSemidef hC.posSemidef, nonsing_inv_eq_ringInverse]
  exact cfc_ringInverse_id C hC.isUnit hC.isHermitian.isSelfAdjoint

/-- On one coordinate, the pseudoinverse of a valid covariance agrees with the totalized
ordinary inverse, including zero variance. -/
theorem covariancePseudoInverse_eq_inv_of_unique [Unique ι] {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) : C.covariancePseudoInverse = C⁻¹ := by
  by_cases h0 : C default default = 0
  · have hzero : C = 0 := by
      ext i j
      simpa only [Unique.eq_default i, Unique.eq_default j, Matrix.zero_apply] using h0
    simp [hzero]
  · exact covariancePseudoInverse_of_posDef (hC.posDef_iff_det_ne_zero.mpr
      (by simpa only [det_unique] using h0))

/-- Inverting the covariance pseudoinverse recovers every valid covariance. -/
@[simp]
theorem covariancePseudoInverse_covariancePseudoInverse {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) : C.covariancePseudoInverse.covariancePseudoInverse = C := by
  apply toEuclideanLin.injective
  exact (isMoorePenroseInverse_covariancePseudoInverse
    (posSemidef_covariancePseudoInverse C)).unique
      (isMoorePenroseInverse_covariancePseudoInverse hC).symm

/-- Multiplication by a covariance and its pseudoinverse is the orthogonal projection onto
its Euclidean range. `Submodule.starProjection` is the ambient inclusion composed with
`Submodule.orthogonalProjectionOnto`. -/
theorem toEuclideanLin_mul_covariancePseudoInverse {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) :
    (C * C.covariancePseudoInverse).toEuclideanLin = C.toEuclideanLin.range.starProjection := by
  let f := C.toEuclideanLin
  let g := C.covariancePseudoInverse.toEuclideanLin
  have h := isMoorePenroseInverse_covariancePseudoInverse hC
  have hp : (f ∘ₗ g).IsSymmetricProjection := by
    refine ⟨?_, h.isSymmetric_comp⟩
    exact LinearMap.ext fun x ↦ h.apply_apply_apply (g x)
  have hr : LinearMap.range (f ∘ₗ g) = f.range := by
    apply le_antisymm (LinearMap.range_comp_le_range _ _)
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, h.apply_apply_apply x⟩
  rw [toLpLin_mul_same]
  exact hp.ext (Submodule.isSymmetricProjection_starProjection f.range) (by simpa using hr)

/-- Multiplication by a covariance pseudoinverse and its covariance is the orthogonal
projection onto the covariance's Euclidean range. -/
theorem toEuclideanLin_covariancePseudoInverse_mul {C : Matrix ι ι ℝ}
    (hC : C.PosSemidef) :
    (C.covariancePseudoInverse * C).toEuclideanLin = C.toEuclideanLin.range.starProjection := by
  rw [← (commute_covariancePseudoInverse C).eq]
  exact toEuclideanLin_mul_covariancePseudoInverse hC

/-- A covariance matrix and its square root have the same orthogonal range projector,
including the zero projectors returned for invalid covariances. -/
@[simp]
theorem sqrt_mul_covariancePseudoInverse_sqrt (C : Matrix ι ι ℝ) :
    CFC.sqrt C * (CFC.sqrt C).covariancePseudoInverse = C * C.covariancePseudoInverse := by
  by_cases hC : C.PosSemidef
  · apply toEuclideanLin.injective
    rw [toEuclideanLin_mul_covariancePseudoInverse
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)),
      toEuclideanLin_mul_covariancePseudoInverse hC]
    simp only [hC.range_toEuclideanLin_sqrt]
  · have hn : ¬ 0 ≤ C := fun h ↦ hC (nonneg_iff_posSemidef.mp h)
    simp [hC, CFC.sqrt_of_not_nonneg hn]

/-- A covariance square root's pseudoinverse times that square root equals the covariance's
pseudoinverse times the covariance, including the zero products for invalid covariances. -/
@[simp]
theorem covariancePseudoInverse_sqrt_mul_sqrt (C : Matrix ι ι ℝ) :
    (CFC.sqrt C).covariancePseudoInverse * CFC.sqrt C = C.covariancePseudoInverse * C := by
  rw [← (commute_covariancePseudoInverse (CFC.sqrt C)).eq,
    sqrt_mul_covariancePseudoInverse_sqrt, (commute_covariancePseudoInverse C).eq]

/-- Sandwiching the covariance pseudoinverse between two copies of the covariance square root
gives the covariance's pseudoinverse times the covariance. The identity holds for every `C`; when
`C.PosSemidef`, both sides are the orthogonal projection onto the range of `C`, and otherwise
both sides are zero. -/
@[simp]
theorem sqrt_mul_covariancePseudoInverse_mul_sqrt (C : Matrix ι ι ℝ) :
    CFC.sqrt C * C.covariancePseudoInverse * CFC.sqrt C = C.covariancePseudoInverse * C := by
  by_cases hC : C.PosSemidef
  · have hcomm : Commute (CFC.sqrt C) C.covariancePseudoInverse := by
      rw [CFC.sqrt_eq_cfc]
      exact Commute.cfc_nnreal (commute_covariancePseudoInverse C) NNReal.sqrt
    rw [hcomm.eq, mul_assoc, CFC.sqrt_mul_sqrt_self C hC.nonneg]
  · have hn : ¬ 0 ≤ C := fun h ↦ hC (nonneg_iff_posSemidef.mp h)
    simp [hC, CFC.sqrt_of_not_nonneg hn]

/-- The covariance pseudoinverse is the limit of `(C² + ε I)⁻¹ C` as positive `ε` tends to zero.
The limit includes zero covariance and empty coordinate types. -/
theorem tendsto_inv_sq_add_smul_mul {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    Tendsto (fun ε : ℝ ↦ (C ^ 2 + ε • 1)⁻¹ * C)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 C.covariancePseudoInverse) := by
  rw [covariancePseudoInverse_of_posSemidef hC]
  refine (TauCeti.tendsto_matrix_cfc_fun Real.tendsto_div_sq_add_nhdsGT_zero C).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (inv_sq_add_smul_mul_eq_cfc hC.isHermitian hε).symm

/-- The totalized covariance pseudoinverse is Borel measurable in all matrix entries. -/
@[fun_prop]
theorem measurable_covariancePseudoInverse :
    Measurable (covariancePseudoInverse : Matrix ι ι ℝ → Matrix ι ι ℝ) := by
  classical
  exact Measurable.ite isClosed_setOfPred_posSemidef.measurableSet
    (TauCeti.measurable_matrix_cfc_of_tendsto
      (F := fun k x ↦ x / (x ^ 2 + 1 / (k + 1)))
      (fun _ ↦ continuous_id.div ((continuous_id.pow 2).add continuous_const)
        (fun _ ↦ by positivity))
      (fun x ↦ (Real.tendsto_div_sq_add_nhdsGT_zero x).comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
          Eventually.of_forall fun _ ↦ Nat.one_div_pos_of_nat⟩)))
    measurable_const

/-- On positive semidefinite matrices the covariance pseudoinverse is the Moore–Penrose inverse
`Matrix.moorePenroseInverse`. -/
theorem covariancePseudoInverse_eq_moorePenroseInverse {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    C.covariancePseudoInverse = C.moorePenroseInverse :=
  toEuclideanLin.injective <| by
    rw [toEuclideanLin_covariancePseudoInverse hC, toEuclideanLin_moorePenroseInverse]

/-- The Moore–Penrose inverse of real rectangular matrices is Borel measurable: it is
`(Aᴴ A)⁺ Aᴴ`, where `(Aᴴ A)⁺` is the covariance pseudoinverse of the positive semidefinite matrix
`Aᴴ A`. -/
@[fun_prop]
theorem measurable_moorePenroseInverse {m : Type*} [Fintype m] [DecidableEq m] :
    Measurable (moorePenroseInverse : Matrix m ι ℝ → Matrix ι m ℝ) := by
  have h : (moorePenroseInverse : Matrix m ι ℝ → Matrix ι m ℝ) =
      fun A ↦ (Aᴴ * A).covariancePseudoInverse * Aᴴ := by
    funext A
    rw [covariancePseudoInverse_eq_moorePenroseInverse (posSemidef_conjTranspose_mul_self A),
      moorePenroseInverse_conjTranspose_mul_self_mul_conjTranspose]
  have hT : Measurable fun A : Matrix m ι ℝ ↦ Aᴴ := continuous_id.matrix_conjTranspose.measurable
  rw [h]
  exact TauCeti.measurable_matrix_mul.comp ((measurable_covariancePseudoInverse.comp
    (TauCeti.measurable_matrix_mul.comp (hT.prodMk measurable_id))).prodMk hT)

/-- The orthogonal projector `Matrix.rangeProj A` onto the column space of a real matrix `A` is a
Borel measurable function of `A`. -/
@[fun_prop]
theorem measurable_rangeProj {m : Type*} [Fintype m] [DecidableEq m] :
    Measurable (rangeProj : Matrix m ι ℝ → Matrix m m ℝ) := by
  simp_rw [funext fun A : Matrix m ι ℝ ↦ (mul_moorePenroseInverse_eq_rangeProj A).symm]
  exact TauCeti.measurable_matrix_mul.comp (measurable_id.prodMk measurable_moorePenroseInverse)

end Matrix
