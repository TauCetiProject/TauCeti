/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Enumeration
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Analytic.ExponentialIntegral
import TauCeti.Analysis.Matrix.Eigenvalues.Schur.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic
import TauCeti.Topology.Instances.Matrix

/-!
# Unitary orbital integrals

For square complex matrices `A` and `B` of the same size, the **unitary orbital integral** is

`I(A, B) = ∫ exp (tr (A U B U⋆)) dU`,

the integral over the unitary group against Haar probability measure. For Hermitian `A` and `B` it
is the Laplace transform of the uniform measure on the orbit of `B` under unitary conjugation, and
it is the integral evaluated by Harish-Chandra and by Itzykson and Zuber. This file treats
arbitrary complex matrices, where `I` is an entire function of the entries.

The main result is that `I(A, B)` depends on `A` and `B` only through their characteristic
polynomials (`Matrix.unitaryOrbitalIntegral_congr_charpoly`). For normal matrices this is the
invariance of Haar measure. In general, a Schur triangularization reduces it to an upper triangular
`B = T`. Conjugation by `diag(1, z, …, z^(n-1))`, for `|z| = 1`, multiplies the entry `T i j` by
`z^(i-j)`, so the entire function `w ↦ I(A, (T i j w^(j-i)))` is constant on the unit circle. By
the mean value property its value at `w = 0`, where the matrix is the diagonal part of `T`, is its
value at `w = 1`.

## Main definitions

* `Matrix.unitaryOrbitalIntegral`: the integral `I(A, B)`.

## Main results

* `Matrix.unitaryOrbitalIntegral_comm`: `I(A, B) = I(B, A)`.
* `Matrix.unitaryOrbitalIntegral_unitary_conj_left`,
  `Matrix.unitaryOrbitalIntegral_unitary_conj_right`: invariance under unitary conjugation of either
  matrix.
* `Matrix.unitaryOrbitalIntegral_add_smul_one_left`,
  `Matrix.unitaryOrbitalIntegral_add_smul_one_right`: adding `c • 1` to one matrix multiplies
  `I(A, B)` by `exp (c t)`, where `t` is the trace of the other.
* `Matrix.unitaryOrbitalIntegral_vecMulVec_eq_integral`: for an outer product `A = x yᵀ`, the
  integral is that of `exp (y ⬝ U B U⋆ x)`.
* `Matrix.continuous_unitaryOrbitalIntegral`, `Matrix.differentiable_unitaryOrbitalIntegral`: joint
  continuity, and holomorphy in parameters of the second matrix.
* `Matrix.unitaryOrbitalIntegral_eq_diagonal_right`,
  `Matrix.unitaryOrbitalIntegral_eq_diagonal_left`: either matrix may be replaced by the diagonal
  matrix of any enumeration of its eigenvalues.
* `Matrix.unitaryOrbitalIntegral_congr_charpoly`: `I(A, B)` depends only on the characteristic
  polynomials of `A` and `B`.

## References

* Harish-Chandra, *Differential operators on a semisimple Lie algebra*, Amer. J. Math. 79 (1957),
  87–120.
* C. Itzykson and J.-B. Zuber, *The planar approximation. II*, J. Math. Phys. 21 (1980), 411–421.
-/

public section

noncomputable section

open Complex Matrix MeasureTheory TauCeti
open scoped ComplexConjugate

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **unitary orbital integral** `I(A, B) = ∫ exp (tr (A U B U⋆)) dU` of two square complex
matrices, over the unitary group with its Haar probability measure. -/
def unitaryOrbitalIntegral (A B : Matrix ι ι ℂ) : ℂ :=
  ∫ U : unitaryGroup ι ℂ, exp (A * U.val * B * star U.val).trace ∂haarProb (unitaryGroup ι ℂ)

/-- The defining formula of the unitary orbital integral. -/
theorem unitaryOrbitalIntegral_def (A B : Matrix ι ι ℂ) :
    unitaryOrbitalIntegral A B =
      ∫ U : unitaryGroup ι ℂ, exp (A * U.val * B * star U.val).trace
        ∂haarProb (unitaryGroup ι ℂ) := (rfl)

private theorem continuous_exp_trace (A B : Matrix ι ι ℂ) :
    Continuous fun U : unitaryGroup ι ℂ ↦ exp (A * U.val * B * star U.val).trace := by
  fun_prop

/-- The integrand of the unitary orbital integral is integrable: it is continuous on a compact
group. -/
theorem integrable_exp_trace_mul_unitaryGroup (A B : Matrix ι ι ℂ) :
    Integrable (fun U : unitaryGroup ι ℂ ↦ exp (A * U.val * B * star U.val).trace)
      (haarProb (unitaryGroup ι ℂ)) :=
  (continuous_exp_trace A B).integrable_of_compactSpace

/-- The unitary orbital integral is symmetric in its two arguments. -/
theorem unitaryOrbitalIntegral_comm (A B : Matrix ι ι ℂ) :
    unitaryOrbitalIntegral A B = unitaryOrbitalIntegral B A := by
  rw [unitaryOrbitalIntegral_def, unitaryOrbitalIntegral_def, ← integral_inv_eq_self]
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  have h : (A * star U.val * B * U.val).trace = (B * U.val * A * star U.val).trace := by
    simpa only [Matrix.mul_assoc] using trace_mul_comm (A * star U.val) (B * U.val)
  simpa using congrArg exp h

/-- The unitary orbital integral is `1` when the first matrix is zero. -/
@[simp]
theorem unitaryOrbitalIntegral_zero_left (B : Matrix ι ι ℂ) : unitaryOrbitalIntegral 0 B = 1 := by
  simp [unitaryOrbitalIntegral_def]

/-- The unitary orbital integral is `1` when the second matrix is zero. -/
@[simp]
theorem unitaryOrbitalIntegral_zero_right (A : Matrix ι ι ℂ) : unitaryOrbitalIntegral A 0 = 1 := by
  rw [unitaryOrbitalIntegral_comm, unitaryOrbitalIntegral_zero_left]

/-- The orbital integral of `t • A` and `B` is the integral of `exp (t tr (A U B U⋆))`. -/
theorem unitaryOrbitalIntegral_smul_left_eq_integral (t : ℂ) (A B : Matrix ι ι ℂ) :
    unitaryOrbitalIntegral (t • A) B =
      ∫ U : unitaryGroup ι ℂ, exp (t * (A * U.val * B * star U.val).trace)
        ∂haarProb (unitaryGroup ι ℂ) := by
  simp only [unitaryOrbitalIntegral_def, Matrix.smul_mul, trace_smul, smul_eq_mul]

/-- Adding a scalar matrix `c • 1` to the first matrix multiplies the unitary orbital integral by
`exp (c tr B)`. -/
theorem unitaryOrbitalIntegral_add_smul_one_left (c : ℂ) (A B : Matrix ι ι ℂ) :
    unitaryOrbitalIntegral (A + c • 1) B = exp (c * B.trace) * unitaryOrbitalIntegral A B := by
  have h (U : unitaryGroup ι ℂ) : (U.val * B * star U.val).trace = B.trace := by
    simpa only [Unitary.conjStarAlgAut_apply] using trace_conjStarAlgAut (S := ℂ) U B
  simp only [unitaryOrbitalIntegral_def, ← integral_const_mul, ← exp_add]
  refine integral_congr_ae (.of_forall fun U ↦ congrArg exp ?_)
  simp only [Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul, h,
    add_comm]

/-- Adding a scalar matrix `c • 1` to the second matrix multiplies the unitary orbital integral by
`exp (c tr A)`. -/
theorem unitaryOrbitalIntegral_add_smul_one_right (c : ℂ) (A B : Matrix ι ι ℂ) :
    unitaryOrbitalIntegral A (B + c • 1) = exp (c * A.trace) * unitaryOrbitalIntegral A B := by
  rw [unitaryOrbitalIntegral_comm A, unitaryOrbitalIntegral_add_smul_one_left,
    unitaryOrbitalIntegral_comm B]

/-- The unitary orbital integral of a scalar matrix `c • 1` and `B` is `exp (c tr B)`. -/
@[simp]
theorem unitaryOrbitalIntegral_smul_one_left (c : ℂ) (B : Matrix ι ι ℂ) :
    unitaryOrbitalIntegral (c • 1) B = exp (c * B.trace) := by
  simpa using unitaryOrbitalIntegral_add_smul_one_left c 0 B

/-- The unitary orbital integral of `A` and a scalar matrix `c • 1` is `exp (c tr A)`. -/
@[simp]
theorem unitaryOrbitalIntegral_smul_one_right (c : ℂ) (A : Matrix ι ι ℂ) :
    unitaryOrbitalIntegral A (c • 1) = exp (c * A.trace) := by
  rw [unitaryOrbitalIntegral_comm, unitaryOrbitalIntegral_smul_one_left]

/-- The unitary orbital integral of the identity matrix and `B` is `exp (tr B)`. -/
@[simp]
theorem unitaryOrbitalIntegral_one_left (B : Matrix ι ι ℂ) :
    unitaryOrbitalIntegral 1 B = exp B.trace := by
  simpa only [one_smul, one_mul] using unitaryOrbitalIntegral_smul_one_left 1 B

/-- The unitary orbital integral of `A` and the identity matrix is `exp (tr A)`. -/
@[simp]
theorem unitaryOrbitalIntegral_one_right (A : Matrix ι ι ℂ) :
    unitaryOrbitalIntegral A 1 = exp A.trace := by
  rw [unitaryOrbitalIntegral_comm, unitaryOrbitalIntegral_one_left]

/-- The orbital integral of the outer product `x yᵀ` and `B` is the integral of the exponential of
the bilinear form `y ⬝ᵥ (U B U⋆) *ᵥ x`. For `y = star x` it is the quadratic form of `B` at the
vector `U⋆ x`. -/
theorem unitaryOrbitalIntegral_vecMulVec_eq_integral (x y : ι → ℂ) (B : Matrix ι ι ℂ) :
    unitaryOrbitalIntegral (vecMulVec x y) B =
      ∫ U : unitaryGroup ι ℂ, exp (y ⬝ᵥ (U.val * B * star U.val) *ᵥ x)
        ∂haarProb (unitaryGroup ι ℂ) := by
  rw [unitaryOrbitalIntegral_def]
  refine integral_congr_ae (.of_forall fun U ↦ congrArg exp ?_)
  simp only [Matrix.mul_assoc, vecMulVec_mul, trace_vecMulVec, dotProduct_mulVec, dotProduct_comm x,
    vecMul_vecMul]

/-- A scalar factor may be moved from one matrix to the other. -/
theorem unitaryOrbitalIntegral_smul_left (c : ℂ) (A B : Matrix ι ι ℂ) :
    unitaryOrbitalIntegral (c • A) B = unitaryOrbitalIntegral A (c • B) := by
  simp only [unitaryOrbitalIntegral_def, Matrix.smul_mul, Matrix.mul_smul]

/-- Conjugating the second matrix by a unitary matrix does not change the orbital integral. -/
@[simp]
theorem unitaryOrbitalIntegral_unitary_conj_right (A B : Matrix ι ι ℂ) (V : unitaryGroup ι ℂ) :
    unitaryOrbitalIntegral A (V.val * B * star V.val) = unitaryOrbitalIntegral A B := by
  rw [unitaryOrbitalIntegral_def, unitaryOrbitalIntegral_def, ← integral_mul_right_eq_self
    (fun U : unitaryGroup ι ℂ ↦ exp (A * U.val * B * star U.val).trace) V]
  simp only [Submonoid.coe_mul, star_mul, Matrix.mul_assoc]

/-- Conjugating the first matrix by a unitary matrix does not change the orbital integral. -/
@[simp]
theorem unitaryOrbitalIntegral_unitary_conj_left (A B : Matrix ι ι ℂ) (V : unitaryGroup ι ℂ) :
    unitaryOrbitalIntegral (V.val * A * star V.val) B = unitaryOrbitalIntegral A B := by
  rw [unitaryOrbitalIntegral_comm, unitaryOrbitalIntegral_unitary_conj_right,
    unitaryOrbitalIntegral_comm]

/-- The complex conjugate of `I(A, B)` is `I(Aᴴ, Bᴴ)`. -/
theorem conj_unitaryOrbitalIntegral (A B : Matrix ι ι ℂ) :
    conj (unitaryOrbitalIntegral A B) = unitaryOrbitalIntegral Aᴴ Bᴴ := by
  rw [unitaryOrbitalIntegral_comm Aᴴ, unitaryOrbitalIntegral_def, unitaryOrbitalIntegral_def,
    ← integral_conj, ← integral_inv_eq_self]
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  have h : conj (A * star U.val * B * U.val).trace = (Bᴴ * U.val * Aᴴ * star U.val).trace := by
    rw [starRingEnd_apply, ← trace_conjTranspose]
    simpa only [star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc] using trace_mul_comm (star U.val) (Bᴴ * U.val * Aᴴ)
  simpa [← exp_conj] using congrArg exp h

/-- The unitary orbital integral is jointly continuous in its two arguments. -/
@[fun_prop]
theorem continuous_unitaryOrbitalIntegral :
    Continuous fun p : Matrix ι ι ℂ × Matrix ι ι ℂ ↦ unitaryOrbitalIntegral p.1 p.2 := by
  have h : Continuous (Function.uncurry
      fun (p : Matrix ι ι ℂ × Matrix ι ι ℂ) (U : unitaryGroup ι ℂ) ↦
        exp (p.1 * U.val * p.2 * star U.val).trace) := by
    fun_prop
  simpa only [unitaryOrbitalIntegral_def] using
    continuous_parametric_integral_of_compactSpace (haarProb (unitaryGroup ι ℂ)) h

/-- The unitary orbital integral is an entire function of the entries of the second matrix. -/
private theorem differentiable_unitaryOrbitalIntegral_of (A : Matrix ι ι ℂ) :
    Differentiable ℂ fun z : ι → ι → ℂ ↦ unitaryOrbitalIntegral A (of z) := by
  -- The exponent is the linear functional `Φ U : z ↦ tr (A U z U⋆)`.
  let Φ (U : unitaryGroup ι ℂ) : StrongDual ℂ (ι → ι → ℂ) :=
    (traceLinearMap ι ℂ ℂ ∘ₗ LinearMap.mulLeftRight ℂ (A * U.val, star U.val) ∘ₗ
      (ofLinearEquiv ℂ).toLinearMap).toContinuousLinearMap
  have hΦ_apply (U : unitaryGroup ι ℂ) (z : ι → ι → ℂ) :
      Φ U z = (A * U.val * of z * star U.val).trace := by
    simp [Φ]
  have hΦ : Continuous Φ := continuous_clm_apply.2 fun z ↦ by
    simp only [hΦ_apply]
    fun_prop
  simpa only [unitaryOrbitalIntegral_def, hΦ_apply, smul_eq_mul, mul_one] using
    differentiable_integral_cexp_apply_smul_of_hasCompactSupport
      (μ := haarProb (unitaryGroup ι ℂ)) hΦ (integrable_const (1 : ℂ)) (.of_compactSpace _)

/-- The unitary orbital integral is holomorphic in the second matrix: if the entries of `Z v` depend
holomorphically on a parameter `v` in a complex normed space, then so does `I(A, Z v)`. -/
theorem differentiable_unitaryOrbitalIntegral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (A : Matrix ι ι ℂ) {Z : V → Matrix ι ι ℂ} (hZ : ∀ i j, Differentiable ℂ fun v ↦ Z v i j) :
    Differentiable ℂ fun v ↦ unitaryOrbitalIntegral A (Z v) :=
  (differentiable_unitaryOrbitalIntegral_of A).comp (f := fun v i j ↦ Z v i j)
    (differentiable_pi'' fun i ↦ differentiable_pi'' fun j ↦ hZ i j)

/-- Relabelling both matrices along the same bijection does not change the orbital integral. Tagged
`simp↓` so that it fires before `Matrix.reindex_apply` expands the relabellings to submatrices. -/
@[simp↓]
theorem unitaryOrbitalIntegral_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (A B : Matrix ι ι ℂ) :
    unitaryOrbitalIntegral (A.reindex e e) (B.reindex e e) = unitaryOrbitalIntegral A B := by
  let φ : unitaryGroup ι ℂ ≃ₜ* unitaryGroup κ ℂ := unitaryReindexContinuousMulEquiv ℂ e
  have hφ : Continuous φ := φ.continuous
  have : ((haarProb (unitaryGroup ι ℂ)).map φ).IsHaarMeasure := φ.isHaarMeasure_map _
  have h : (haarProb (unitaryGroup ι ℂ)).map φ = haarProb (unitaryGroup κ ℂ) :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
  rw [unitaryOrbitalIntegral_def, ← h, integral_map hφ.aemeasurable
    (continuous_exp_trace _ _).aestronglyMeasurable, unitaryOrbitalIntegral_def]
  refine integral_congr_ae (.of_forall fun U ↦ ?_)
  have hmul : A.reindex e e * (φ U).val * B.reindex e e * star (φ U).val =
      (A * U.val * B * star U.val).reindex e e := by
    simp only [φ, coe_unitaryReindexContinuousMulEquiv_apply, star_eq_conjTranspose,
      reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv]
  exact congrArg exp (by rw [hmul, trace_reindex_self])

/-- For an upper triangular matrix `T`, the orbital integral `I(A, T)` depends only on the diagonal
of `T`. -/
private theorem unitaryOrbitalIntegral_eq_diagonal_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    {T : Matrix (Fin n) (Fin n) ℂ} (hT : T.IsUpperTriangular) :
    unitaryOrbitalIntegral A T = unitaryOrbitalIntegral A (diagonal T.diag) := by
  -- `S w` interpolates between the diagonal part `S 0` of `T` and `S 1 = T`.
  let S (w : ℂ) : Matrix (Fin n) (Fin n) ℂ := of fun i j ↦ T i j * w ^ ((j : ℕ) - i)
  have hS : Differentiable ℂ fun w ↦ unitaryOrbitalIntegral A (S w) :=
    differentiable_unitaryOrbitalIntegral A fun i j ↦ by simp only [S, of_apply]; fun_prop
  have hS0 : S 0 = diagonal T.diag := by
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [S, h.ne, Nat.sub_ne_zero_of_lt h]
    · simp [S]
    · simp [S, h.ne', hT h]
  -- For `|w| = 1`, `S w` is conjugate to `T` by the diagonal unitary matrix with entries `w ^ j`.
  have hS1 (w : ℂ) (hw : w ∈ Metric.sphere (0 : ℂ) |1|) :
      unitaryOrbitalIntegral A (S w) = unitaryOrbitalIntegral A T := by
    let z : Circle := ⟨w, by simpa [Submonoid.unitSphere] using hw⟩
    let V := unitaryTorusHom (Fin n) fun j ↦ z ^ (j : ℕ)
    rw [← unitaryOrbitalIntegral_unitary_conj_right A (S w) V]
    congr 1
    ext i j
    rw [coe_unitaryTorusHom, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal,
      diagonal_mul]
    rcases lt_or_ge j i with h | h
    · simp [S, hT h]
    · have hz : (z : ℂ) ^ (j : ℕ) * conj ((z : ℂ) ^ (j : ℕ)) = 1 := by
        rw [mul_conj, normSq_eq_norm_sq]; simp
      have hzw : (z : ℂ) ^ (i : ℕ) * w ^ ((j : ℕ) - i) = (z : ℂ) ^ (j : ℕ) := by
        rw [← pow_add, Nat.add_sub_cancel' h]
      simp only [S, of_apply, Circle.coe_pow, Pi.star_apply, ← starRingEnd_apply]
      linear_combination T i j * conj ((z : ℂ) ^ (j : ℕ)) * hzw + T i j * hz
  have h := (hS.diffContOnCl (s := Metric.ball 0 |1|)).circleAverage
  rw [Real.circleAverage_const_on_circle hS1, hS0] at h
  exact h

/-- **The unitary orbital integral depends on `B` only through its eigenvalues.** -/
theorem unitaryOrbitalIntegral_eq_diagonal_right (A : Matrix ι ι ℂ) {B : Matrix ι ι ℂ} {b : ι → ℂ}
    (hb : B.IsEigenvalueEnumeration b) :
    unitaryOrbitalIntegral A B = unitaryOrbitalIntegral A (diagonal b) := by
  let e := Fintype.equivFin ι
  have hb' : (B.reindex e e).charpoly = ∏ i, (Polynomial.X - Polynomial.C ((b ∘ e.symm) i)) := by
    rw [← isEigenvalueEnumeration_iff_charpoly_eq_prod, isEigenvalueEnumeration_reindex_iff]
    simpa [Function.comp_assoc] using hb
  obtain ⟨U, hU, hdiag⟩ := (exists_unitary_isUpperTriangular_diag_iff _ _).2 hb'
  have h : star U.val * B.reindex e e * U.val =
      (star U).val * B.reindex e e * star (star U).val := by simp
  rw [← unitaryOrbitalIntegral_reindex e, ← unitaryOrbitalIntegral_unitary_conj_right _ _ (star U),
    ← h, unitaryOrbitalIntegral_eq_diagonal_diag _ hU, hdiag, ← unitaryOrbitalIntegral_reindex e A]
  simp only [reindex_apply, submatrix_diagonal_equiv]

/-- The first matrix of a unitary orbital integral may be replaced by the diagonal matrix of any
enumeration of its eigenvalues. -/
theorem unitaryOrbitalIntegral_eq_diagonal_left {A : Matrix ι ι ℂ} {a : ι → ℂ}
    (ha : A.IsEigenvalueEnumeration a) (B : Matrix ι ι ℂ) :
    unitaryOrbitalIntegral A B = unitaryOrbitalIntegral (diagonal a) B := by
  rw [unitaryOrbitalIntegral_comm A B, unitaryOrbitalIntegral_eq_diagonal_right B ha,
    unitaryOrbitalIntegral_comm B (diagonal a)]

/-- **The unitary orbital integral depends on its arguments only through their characteristic
polynomials.** -/
theorem unitaryOrbitalIntegral_congr_charpoly {A A' B B' : Matrix ι ι ℂ}
    (hA : A.charpoly = A'.charpoly) (hB : B.charpoly = B'.charpoly) :
    unitaryOrbitalIntegral A B = unitaryOrbitalIntegral A' B' := by
  have key (C : Matrix ι ι ℂ) {D D' : Matrix ι ι ℂ} (hD : D.charpoly = D'.charpoly) :
      unitaryOrbitalIntegral C D = unitaryOrbitalIntegral C D' := by
    obtain ⟨d, hd⟩ := exists_isEigenvalueEnumeration D
    have hd' : D'.IsEigenvalueEnumeration d := by
      rwa [isEigenvalueEnumeration_iff_isRootEnumeration, ← hD,
        ← isEigenvalueEnumeration_iff_isRootEnumeration]
    rw [unitaryOrbitalIntegral_eq_diagonal_right C hd,
      unitaryOrbitalIntegral_eq_diagonal_right C hd']
  rw [key A hB, unitaryOrbitalIntegral_comm, key B' hA, unitaryOrbitalIntegral_comm]

end Matrix
