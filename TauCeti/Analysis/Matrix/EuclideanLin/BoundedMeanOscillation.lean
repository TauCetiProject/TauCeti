/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.MeasureTheory.Function.BoundedMeanOscillation
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.EuclideanLin.Measurable
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Adjoint

/-!
# Mean oscillation of the conjugate transpose and of multiples of a matrix field

For a field `a` of square matrices, the operator of the conjugate transpose `(a x)ᴴ` on Euclidean
space is the adjoint of the operator of `a x` (`Matrix.adjoint_toEuclideanCLM`), and taking adjoints
is a conjugate-linear, hence real linear, isometry. So the VMO modulus and the BMO seminorm of the
field of operators of `aᴴ` equal those of `a` (`ContinuousLinearMap.vmoModulus_adjoint`,
`ContinuousLinearMap.bmoSeminorm_adjoint`), and the field of operators of `aᴴ` has bounded or
vanishing mean oscillation exactly when that of `a` does (`ContinuousLinearMap.memBMO_adjoint_iff`,
`ContinuousLinearMap.memVMO_adjoint_iff`). For real
matrices `aᴴ = aᵀ`: this is how the transposed coefficients of an adjoint divergence-form equation
inherit small and vanishing mean oscillation.

The field of operators of a multiple `c • a` is `c` times that of `a`
(`Matrix.toEuclideanCLM_smul_apply`), so it stays locally integrable
(`Matrix.locallyIntegrable_toEuclideanCLM_smul`) and its VMO modulus is scaled by `‖c‖`. This is
how a small-oscillation hypothesis `η_a(r) ≤ λ δ` on elliptic coefficients with ellipticity
constant `λ` becomes `η_{a/λ}(r) ≤ δ` for the normalized coefficients `a / λ`
(`Matrix.vmoModulus_toEuclideanCLM_inv_smul_le`), and likewise for the BMO seminorm
(`Matrix.bmoSeminorm_toEuclideanCLM_inv_smul_le`).

## Main declarations

* `Matrix.vmoModulus_toEuclideanCLM_conjTranspose`: the equality for the VMO modulus.
* `Matrix.bmoSeminorm_toEuclideanCLM_conjTranspose`: the equality for the BMO seminorm.
* `Matrix.memBMO_toEuclideanCLM_conjTranspose_iff`,
  `Matrix.memVMO_toEuclideanCLM_conjTranspose_iff`: bounded and vanishing mean oscillation of the
  field of operators of `aᴴ` are those of `a`.
* `Matrix.vmoModulus_toEuclideanCLM_transpose`, `Matrix.bmoSeminorm_toEuclideanCLM_transpose`,
  `Matrix.memBMO_toEuclideanCLM_transpose_iff`, `Matrix.memVMO_toEuclideanCLM_transpose_iff`: the
  same statements for the transpose, over a field with trivial star such as `ℝ`, where `aᴴ`
  simplifies to `aᵀ`.
* `Matrix.aestronglyMeasurable_of_memBMO_toEuclideanCLM`: a matrix field whose field of operators
  has bounded mean oscillation is a.e. strongly measurable.
* `Matrix.toEuclideanCLM_smul_apply`, `Matrix.locallyIntegrable_toEuclideanCLM_smul`,
  `Matrix.vmoModulus_toEuclideanCLM_inv_smul_le`, `Matrix.bmoSeminorm_toEuclideanCLM_inv_smul_le`:
  the field of operators of a multiple of a matrix field, its local integrability, and the
  normalization of a VMO or BMO bound by a constant `λ > 0`.
-/

public section

namespace Matrix

open MeasureTheory TauCeti

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
  {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {a : X → Matrix ι ι 𝕜}

/-- Taking conjugate transposes does not change the VMO modulus of the field of operators of a
matrix field: the operator of `Aᴴ` is the adjoint of the operator of `A`, and taking adjoints is a
real linear isometry. -/
@[simp]
theorem vmoModulus_toEuclideanCLM_conjTranspose (r : ℝ) :
    vmoModulus (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)ᴴ) μ r =
      vmoModulus (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)) μ r := by
  simp only [← adjoint_toEuclideanCLM, ContinuousLinearMap.vmoModulus_adjoint]

/-- Taking conjugate transposes does not change the BMO seminorm of the field of operators of a
matrix field: the operator of `Aᴴ` is the adjoint of the operator of `A`, and taking adjoints is a
real linear isometry. -/
@[simp]
theorem bmoSeminorm_toEuclideanCLM_conjTranspose :
    bmoSeminorm (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)ᴴ) μ =
      bmoSeminorm (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)) μ := by
  simp only [← adjoint_toEuclideanCLM, ContinuousLinearMap.bmoSeminorm_adjoint]

/-- Over a field with trivial star, such as `ℝ`, taking transposes does not change the VMO modulus
of the field of operators of a matrix field. -/
@[simp]
theorem vmoModulus_toEuclideanCLM_transpose [TrivialStar 𝕜] (r : ℝ) :
    vmoModulus (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)ᵀ) μ r =
      vmoModulus (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)) μ r := by
  simp only [← conjTranspose_eq_transpose_of_trivial, vmoModulus_toEuclideanCLM_conjTranspose]

/-- Over a field with trivial star, such as `ℝ`, taking transposes does not change the BMO
seminorm of the field of operators of a matrix field. -/
@[simp]
theorem bmoSeminorm_toEuclideanCLM_transpose [TrivialStar 𝕜] :
    bmoSeminorm (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)ᵀ) μ =
      bmoSeminorm (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)) μ := by
  simp only [← conjTranspose_eq_transpose_of_trivial, bmoSeminorm_toEuclideanCLM_conjTranspose]

/-- Taking conjugate transposes does not change whether the field of operators of a matrix field has
bounded mean oscillation: the operator of `Aᴴ` is the adjoint of the operator of `A`
(`ContinuousLinearMap.memBMO_adjoint_iff`). -/
@[simp]
theorem memBMO_toEuclideanCLM_conjTranspose_iff :
    MemBMO (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)ᴴ) μ ↔
      MemBMO (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)) μ := by
  simp only [← adjoint_toEuclideanCLM, ContinuousLinearMap.memBMO_adjoint_iff]

/-- Over a field with trivial star, such as `ℝ`, taking transposes does not change whether the
field of operators of a matrix field has bounded mean oscillation. -/
@[simp]
theorem memBMO_toEuclideanCLM_transpose_iff [TrivialStar 𝕜] :
    MemBMO (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)ᵀ) μ ↔
      MemBMO (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)) μ := by
  simp only [← conjTranspose_eq_transpose_of_trivial, memBMO_toEuclideanCLM_conjTranspose_iff]

/-- Taking conjugate transposes does not change whether the field of operators of a matrix field has
vanishing mean oscillation: the operator of `Aᴴ` is the adjoint of the operator of `A`
(`ContinuousLinearMap.memVMO_adjoint_iff`). -/
@[simp]
theorem memVMO_toEuclideanCLM_conjTranspose_iff :
    MemVMO (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)ᴴ) μ ↔
      MemVMO (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)) μ := by
  simp only [← adjoint_toEuclideanCLM, ContinuousLinearMap.memVMO_adjoint_iff]

/-- Over a field with trivial star, such as `ℝ`, taking transposes does not change whether the
field of operators of a matrix field has vanishing mean oscillation. -/
@[simp]
theorem memVMO_toEuclideanCLM_transpose_iff [TrivialStar 𝕜] :
    MemVMO (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)ᵀ) μ ↔
      MemVMO (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)) μ := by
  simp only [← conjTranspose_eq_transpose_of_trivial, memVMO_toEuclideanCLM_conjTranspose_iff]

/-- A matrix field whose field of operators on Euclidean space has bounded mean oscillation, for
instance vanishing mean oscillation (`TauCeti.MemVMO.memBMO`), is a.e. strongly measurable. -/
theorem aestronglyMeasurable_of_memBMO_toEuclideanCLM [SecondCountableTopology X]
    (ha : MemBMO (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)) μ) : AEStronglyMeasurable a μ :=
  aestronglyMeasurable_toEuclideanCLM_iff.1 ha.locallyIntegrable.aestronglyMeasurable

omit [PseudoMetricSpace X] [MeasurableSpace X] in
/-- The field of operators of a multiple `c • a` of a matrix field is `c` times the field of
operators of `a`. -/
theorem toEuclideanCLM_smul_apply (c : 𝕜) :
    (fun x => toEuclideanCLM (𝕜 := 𝕜) ((c • a) x)) =
      c • fun x => toEuclideanCLM (𝕜 := 𝕜) (a x) := by
  funext x
  simp only [Pi.smul_apply, map_smul]

/-- A multiple of a matrix field whose field of operators is locally integrable again has a
locally integrable field of operators. -/
theorem locallyIntegrable_toEuclideanCLM_smul
    (hloc : LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := 𝕜) (a x)) μ) (c : 𝕜) :
    LocallyIntegrable (fun x => toEuclideanCLM (𝕜 := 𝕜) ((c • a) x)) μ := by
  rw [toEuclideanCLM_smul_apply]
  exact hloc.smul c

/-- If the VMO modulus of the field of operators of a real matrix field is at most `λ δ` at a
radius, then that of the field divided by `λ > 0` is at most `δ` there. -/
theorem vmoModulus_toEuclideanCLM_inv_smul_le {a : X → Matrix ι ι ℝ} {lam δ r : ℝ}
    (hlam : 0 < lam)
    (h : vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ r ≤ ENNReal.ofReal (lam * δ)) :
    vmoModulus (fun x => toEuclideanCLM (𝕜 := ℝ) ((lam⁻¹ • a) x)) μ r ≤ ENNReal.ofReal δ := by
  rw [toEuclideanCLM_smul_apply]
  exact vmoModulus_inv_smul_le hlam (h.trans_eq (ENNReal.ofReal_mul hlam.le))

/-- If the BMO seminorm of the field of operators of a real matrix field is at most `λ δ`, then
that of the field divided by `λ > 0` is at most `δ`. -/
theorem bmoSeminorm_toEuclideanCLM_inv_smul_le {a : X → Matrix ι ι ℝ} {lam δ : ℝ}
    (hlam : 0 < lam)
    (h : bmoSeminorm (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ ≤ ENNReal.ofReal (lam * δ)) :
    bmoSeminorm (fun x => toEuclideanCLM (𝕜 := ℝ) ((lam⁻¹ • a) x)) μ ≤ ENNReal.ofReal δ := by
  have hlam' : 0 ≤ lam⁻¹ := inv_nonneg.2 hlam.le
  rw [toEuclideanCLM_smul_apply, bmoSeminorm_const_smul, Real.eNorm_of_nonneg hlam']
  calc ENNReal.ofReal lam⁻¹ * bmoSeminorm (fun x => toEuclideanCLM (𝕜 := ℝ) (a x)) μ
      ≤ ENNReal.ofReal lam⁻¹ * ENNReal.ofReal (lam * δ) := by gcongr
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_mul hlam', ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul]

end Matrix
