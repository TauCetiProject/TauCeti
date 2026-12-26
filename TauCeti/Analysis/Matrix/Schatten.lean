/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.Analysis.CStarAlgebra.Matrix.Schatten
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
import TauCeti.Analysis.CStarAlgebra.Matrix.EuclideanCLM
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.Operator.OrthogonalSum
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.FiniteDimensional
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Pinching
import TauCeti.Data.Fintype.Sort

/-!
# Matrices with the Schatten `p`-norm

For a finite index type `n`, `1 ≤ p ≤ ∞` and `𝕜 = ℝ` or `ℂ`, `TauCeti.SchattenMatrix 𝕜 n p` is
the space of `n × n` matrices over `𝕜` with the Schatten `p`-norm
`‖x‖_p = (∑ᵢ σᵢ(x)ᵖ)^(1/p)`, the `ℓᵖ` norm of the singular values (the operator norm when
`p = ∞`). Over `ℂ` this is the noncommutative `Lᵖ` space of the matrix algebra with its
unnormalized trace. The norm is `TauCeti.UnitarilyInvariantSeminorm.schatten` applied to
`Matrix.toEuclideanLin x`, and the matrices are identified with `SchattenMatrix 𝕜 n p` by the
linear equivalence `TauCeti.SchattenMatrix.ofMatrix`, so that the same matrix can be measured in
several Schatten norms at once, as the complex interpolation of the Schatten classes requires.

Besides the unitary invariance `‖U x V‖_p = ‖x‖_p`, this file computes the norm of a diagonal
matrix, `‖diag(a)‖_p = ‖a‖_{ℓᵖ}`, and proves the pinching inequality
`‖(xᵢᵢ)ᵢ‖_{ℓᵖ} ≤ ‖x‖_p`: the diagonal part of `x` is its pinching `∑ᵢ Pᵢ x Pᵢ` by the coordinate
projections `Pᵢ`, which does not increase the Schatten gauge
(`TauCeti.schattenGauge_sum_smul_comp_comp_le`). With the singular value
decomposition `x = U diag(σ) V`, these say that `a ↦ U diag(a) V` embeds `ℓᵖ` isometrically into
`SchattenMatrix 𝕜 n p`, with the contraction `y ↦ ((U⋆ y V⋆)ᵢᵢ)ᵢ` as a left inverse, for every
`p` simultaneously.

## Main declarations

* `TauCeti.SchattenMatrix`: the `n × n` matrices over `𝕜` with the Schatten `p`-norm, a
  finite-dimensional Banach space over `𝕜`.
* `TauCeti.SchattenMatrix.norm_ofMatrix`: `‖x‖_p` is the Schatten seminorm of
  `Matrix.toEuclideanLin x`, and `TauCeti.SchattenMatrix.norm_ofMatrix_of_ne_top` writes it as
  `(∑ᵢ σᵢ(x)ᵖ)^(1/p)` for finite `p`.
* `TauCeti.SchattenMatrix.schattenGauge_toEuclideanCLM`: `‖x‖_p` is the operator-ideal gauge
  `TauCeti.schattenGauge` of the operator `x` on `EuclideanSpace 𝕜 n`.
* `TauCeti.SchattenMatrix.norm_ofMatrix_unitary_mul`,
  `TauCeti.SchattenMatrix.norm_ofMatrix_mul_unitary`: unitary invariance.
* `TauCeti.SchattenMatrix.norm_ofMatrix_diagonal`: `‖diag(a)‖_p = ‖a‖_{ℓᵖ}`.
* `TauCeti.SchattenMatrix.norm_toLp_diag_le`: the pinching inequality `‖(xᵢᵢ)ᵢ‖_{ℓᵖ} ≤ ‖x‖_p`.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer, 1997, Section IV.2
  (unitarily invariant norms) and Problem II.5.5 (pinching).
* B. Simon, *Trace Ideals and Their Applications*, second edition, Mathematical Surveys and
  Monographs 120, American Mathematical Society, 2005, Chapter 2.
-/

public section

noncomputable section

open Matrix
open scoped ENNReal

namespace TauCeti

/-- The `n × n` matrices over `𝕜` (`ℝ` or `ℂ`), to be normed by the Schatten `p`-norm
`‖x‖_p = (∑ᵢ σᵢ(x)ᵖ)^(1/p)` (the operator norm when `p = ∞`). Matrices enter through the linear
equivalence `TauCeti.SchattenMatrix.ofMatrix`. -/
def SchattenMatrix (𝕜 n : Type*) (_p : ℝ≥0∞) : Type _ := Matrix n n 𝕜

variable (𝕜 n : Type*) [RCLike 𝕜] (p : ℝ≥0∞)

namespace SchattenMatrix

instance : AddCommGroup (SchattenMatrix 𝕜 n p) := inferInstanceAs (AddCommGroup (Matrix n n 𝕜))

instance : Module 𝕜 (SchattenMatrix 𝕜 n p) := inferInstanceAs (Module 𝕜 (Matrix n n 𝕜))

/-- The identification of the `n × n` matrices over `𝕜` with `SchattenMatrix 𝕜 n p`. -/
def ofMatrix : Matrix n n 𝕜 ≃ₗ[𝕜] SchattenMatrix 𝕜 n p := LinearEquiv.refl 𝕜 (Matrix n n 𝕜)

variable {𝕜 n p}

instance [Finite n] : FiniteDimensional 𝕜 (SchattenMatrix 𝕜 n p) :=
  inferInstanceAs (FiniteDimensional 𝕜 (Matrix n n 𝕜))

variable [Fintype n] [DecidableEq n] [Fact (1 ≤ p)]

instance : NormedAddCommGroup (SchattenMatrix 𝕜 n p) := AddGroupNorm.toNormedAddCommGroup
  { toFun x := UnitarilyInvariantSeminorm.schatten 𝕜 (EuclideanSpace 𝕜 n) (EuclideanSpace 𝕜 n) p
      (toEuclideanLin ((ofMatrix 𝕜 n p).symm x))
    map_zero' := by simp
    add_le' x y := by
      rw [map_add, map_add]
      exact map_add_le_add _ _ _
    neg' x := by rw [map_neg, map_neg, map_neg_eq_map]
    eq_zero_of_map_eq_zero' x h := by
      simpa using (UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff p).mp h }

/-- **The Schatten `p`-norm** of `x` is the Schatten seminorm of the operator `x` on
`EuclideanSpace 𝕜 n`. -/
theorem norm_ofMatrix (x : Matrix n n 𝕜) :
    ‖ofMatrix 𝕜 n p x‖ = UnitarilyInvariantSeminorm.schatten 𝕜 (EuclideanSpace 𝕜 n)
      (EuclideanSpace 𝕜 n) p (toEuclideanLin x) :=
  (rfl)

instance : NormedSpace 𝕜 (SchattenMatrix 𝕜 n p) where
  norm_smul_le c x := by
    obtain ⟨x, rfl⟩ := (ofMatrix 𝕜 n p).surjective x
    rw [← map_smul, norm_ofMatrix, norm_ofMatrix, map_smul, map_smul_eq_mul]

instance : CompleteSpace (SchattenMatrix 𝕜 n p) := FiniteDimensional.completeSpace 𝕜 _

/-- For finite `p`, `‖x‖_p = (∑ᵢ σᵢ(x)ᵖ)^(1/p)`, where `σᵢ(x)` are the singular values of `x`. -/
theorem norm_ofMatrix_of_ne_top (hp : p ≠ ∞) (x : Matrix n n 𝕜) :
    ‖ofMatrix 𝕜 n p x‖ =
      ((toEuclideanLin x).singularValues.sum fun _ s ↦ s ^ p.toReal) ^ (1 / p.toReal) := by
  rw [norm_ofMatrix, UnitarilyInvariantSeminorm.schatten_apply_of_ne_top p hp]

/-- `‖x‖_∞` is the operator norm of `x` on `EuclideanSpace 𝕜 n`. -/
theorem norm_ofMatrix_top (x : Matrix n n 𝕜) :
    ‖ofMatrix 𝕜 n ∞ x‖ = ‖LinearMap.toContinuousLinearMap (toEuclideanLin x)‖ := by
  rw [norm_ofMatrix, UnitarilyInvariantSeminorm.schatten_top,
    UnitarilyInvariantSeminorm.opNorm_apply]

/-- For finite `p`, the Schatten norm is the Schatten gauge `TauCeti.matrixLpGauge` of the
corresponding C⋆-matrix. -/
theorem norm_ofMatrix_eq_matrixLpGauge (q : NNReal) [Fact (1 ≤ (q : ℝ≥0∞))]
    (x : CStarMatrix n n ℂ) :
    ‖ofMatrix ℂ n q (CStarMatrix.ofMatrix.symm x)‖ = matrixLpGauge q x := by
  rw [matrixLpGauge_eq_schatten, CStarMatrix.coe_toEuclideanCLM_eq_toEuclideanLin, norm_ofMatrix]

open scoped ComplexOrder in
/-- The Schatten `∞`-norm is the C⋆-norm of the corresponding C⋆-matrix. -/
theorem norm_ofMatrix_top_eq_norm (x : CStarMatrix n n ℂ) :
    ‖ofMatrix ℂ n ∞ (CStarMatrix.ofMatrix.symm x)‖ = ‖x‖ := by
  rw [norm_ofMatrix_top, ← CStarMatrix.norm_toEuclideanCLM]
  congr 1
  exact ContinuousLinearMap.coe_injective
    (by rw [LinearMap.coe_toContinuousLinearMap, CStarMatrix.coe_toEuclideanCLM_eq_toEuclideanLin])

/-- The operator-ideal Schatten gauge of the operator `x` on `EuclideanSpace 𝕜 n` is the Schatten
norm of `x`, for every exponent `1 ≤ p ≤ ∞`. -/
theorem schattenGauge_toEuclideanCLM (x : Matrix n n 𝕜) :
    schattenGauge p (toEuclideanCLM (𝕜 := 𝕜) x) = ENNReal.ofReal ‖ofMatrix 𝕜 n p x‖ := by
  rw [schattenGauge_eq_ofReal_schatten, coe_toEuclideanCLM_eq_toEuclideanLin, norm_ofMatrix]

/-! ### Unitary invariance -/

/-- The Schatten norm of a matrix depends only on its singular values. -/
theorem norm_ofMatrix_eq_of_singularValues_eq {x y : Matrix n n 𝕜}
    (h : (toEuclideanLin x).singularValues = (toEuclideanLin y).singularValues) :
    ‖ofMatrix 𝕜 n p x‖ = ‖ofMatrix 𝕜 n p y‖ := by
  rw [norm_ofMatrix, norm_ofMatrix, UnitarilyInvariantSeminorm.schatten_apply,
    UnitarilyInvariantSeminorm.schatten_apply, h]

/-- **Unitary invariance of the Schatten norm**, on the left: `‖U x‖_p = ‖x‖_p`. -/
@[simp]
theorem norm_ofMatrix_unitary_mul (U : unitaryGroup n 𝕜) (x : Matrix n n 𝕜) :
    ‖ofMatrix 𝕜 n p ((U : Matrix n n 𝕜) * x)‖ = ‖ofMatrix 𝕜 n p x‖ :=
  norm_ofMatrix_eq_of_singularValues_eq (singularValues_toEuclideanLin_unitary_mul x U)

/-- **Unitary invariance of the Schatten norm**, on the right: `‖x V‖_p = ‖x‖_p`. -/
@[simp]
theorem norm_ofMatrix_mul_unitary (x : Matrix n n 𝕜) (V : unitaryGroup n 𝕜) :
    ‖ofMatrix 𝕜 n p (x * (V : Matrix n n 𝕜))‖ = ‖ofMatrix 𝕜 n p x‖ :=
  norm_ofMatrix_eq_of_singularValues_eq (singularValues_toEuclideanLin_mul_unitary x V)

/-! ### Diagonal matrices and the pinching inequality -/

/-- **The Schatten norm of a diagonal matrix** is the `ℓᵖ` norm of its diagonal:
`‖diag(a)‖_p = ‖a‖_{ℓᵖ}`. -/
@[simp]
theorem norm_ofMatrix_diagonal (a : n → 𝕜) :
    ‖ofMatrix 𝕜 n p (diagonal a)‖ = ‖WithLp.toLp p a‖ := by
  -- List the indices by decreasing absolute value of the entries; the singular values of the
  -- diagonal matrix are then the absolute values of the entries in this order.
  have hm : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  obtain ⟨σ, hσa⟩ := Fintype.exists_equiv_fin_antitone_comp_symm fun i ↦ ‖a i‖
  let π : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) ≃ n := (finCongr hm).trans σ.symm
  have hanti : Antitone fun k ↦ ‖a (π k)‖ := fun k l hkl ↦ hσa (by simpa using hkl)
  have hσ (k : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n))) :
      (toEuclideanLin (diagonal a)).singularValues k = ‖a (π k)‖ := by
    rw [toEuclideanLin_eq_toLin_orthonormal, singularValues_toLin_diagonal _ a π hanti k]
  rw [norm_ofMatrix, UnitarilyInvariantSeminorm.schatten_apply]
  simp_rw [hσ]
  rw [PiLp.norm_norm (WithLp.toLp p fun k ↦ a (π k)),
    ← (LinearIsometryEquiv.piLpCongrLeft p 𝕜 𝕜 π).norm_map]
  congr 1
  ext i
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- **The pinching inequality.** The diagonal of a matrix has `ℓᵖ` norm at most the Schatten
`p`-norm of the matrix: `‖(xᵢᵢ)ᵢ‖_{ℓᵖ} ≤ ‖x‖_p`. -/
theorem norm_toLp_diag_le (x : Matrix n n 𝕜) :
    ‖WithLp.toLp p (fun i ↦ x i i)‖ ≤ ‖ofMatrix 𝕜 n p x‖ := by
  -- The diagonal part of `x` is its pinching `∑ᵢ Pᵢ x Pᵢ` by the coordinate projections `Pᵢ`.
  let e := EuclideanSpace.basisFun n 𝕜
  let P (i : n) := InnerProductSpace.rankOne 𝕜 (e i) (e i)
  have hP (i : n) (_ : i ∈ Finset.univ) : IsStarProjection (P i) :=
    InnerProductSpace.isStarProjection_rankOne_self (e.orthonormal.1 i)
  have hPo := e.orthonormal.pairwise_isStarOrtho_rankOne.set_pairwise (Finset.univ : Finset n)
  have h := schattenGauge_sum_smul_comp_comp_le p hP hPo hP hPo (c := 1) (M := 1)
    (fun _ _ ↦ by simp) (toEuclideanCLM (𝕜 := 𝕜) x)
  have hdiag : ∑ i, (1 : n → 𝕜) i • P i ∘L toEuclideanCLM (𝕜 := 𝕜) x ∘L P i =
      toEuclideanCLM (𝕜 := 𝕜) (diagonal fun i ↦ x i i) := by
    ext y j
    simp [P, e, EuclideanSpace.inner_single_left, Pi.single_apply, mulVec_diagonal, mul_comm]
  rw [hdiag] at h
  simpa [schattenGauge_toEuclideanCLM, eNorm_le_iff_norm_le] using h

end SchattenMatrix

end TauCeti
