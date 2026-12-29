/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Bochner.Matrix
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Calculus.Deriv.Matrix

/-!
# Fundamental modes for an arbitrary complex matrix

For a finite complex square matrix `B`, the first mode is `exp (-2πy B)`.
A primitive of `y ^ (-k) exp (4πy B)` supplies the second mode by reduction of order.
The height derivatives, differential equation, Wronskian and height-one Cauchy data
are defined without a Jordan decomposition. Derivatives are stated entrywise.

Bruinier–Funke, *On Two Geometric Theta Lifts*, arXiv:math/0212286v4, §3, pp. 8–9,
provides the scalar reduction-of-order motivation under `k ∈ ½ℤ` and `k ≠ 1`.
The arbitrary-matrix and real-weight statements below are proved independently.
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology
namespace TauCeti
namespace ParabolicFundamentalModes
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix exponential at a real rate and height. -/
def modeExp (B : Matrix ι ι ℂ) (c y : ℝ) : Matrix ι ι ℂ :=
  NormedSpace.exp ((c * y) • B)

theorem modeExp_def (B : Matrix ι ι ℂ) (c y : ℝ) :
    modeExp B c y = NormedSpace.exp ((c * y) • B) := (rfl)

theorem modeExp_mul (B : Matrix ι ι ℂ) (c d y : ℝ) :
    modeExp B c y * modeExp B d y = modeExp B (c + d) y := by
  rw [modeExp, modeExp, modeExp, add_mul, add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl B).smul_left (c * y)).smul_right (d * y)

@[simp] theorem modeExp_rate_zero (B : Matrix ι ι ℂ) (y : ℝ) : modeExp B 0 y = 1 := by
  simp [modeExp]

theorem commute_modeExp (B : Matrix ι ι ℂ) (c y : ℝ) : Commute B (modeExp B c y) :=
  ((Commute.refl B).smul_right (c * y)).exp_right

theorem hasDerivAt_modeExp_apply (B : Matrix ι ι ℂ) (c y : ℝ) (i j : ι) :
    HasDerivAt (fun t ↦ modeExp B c t i j) ((c • (modeExp B c y * B)) i j) y := by
  simpa only [Function.comp_def, modeExp, Matrix.smul_apply, mul_one] using!
    (Matrix.hasDerivAt_exp_smul_apply (𝕂 := ℝ) B i j (c * y)).scomp y
      ((hasDerivAt_id y).const_mul c)

/-- The first fundamental mode. -/
def firstMode (B : Matrix ι ι ℂ) (y : ℝ) : Matrix ι ι ℂ := modeExp B (-2 * Real.pi) y
theorem firstMode_def (B : Matrix ι ι ℂ) (y : ℝ) :
    firstMode B y = modeExp B (-2 * Real.pi) y := (rfl)

/-- The first derivative of `firstMode B` with respect to the height `y`. -/
def firstModeDeriv (B : Matrix ι ι ℂ) (y : ℝ) : Matrix ι ι ℂ :=
  (-2 * Real.pi) • (firstMode B y * B)

theorem firstModeDeriv_def (B : Matrix ι ι ℂ) (y : ℝ) :
    firstModeDeriv B y = (-2 * Real.pi) • (firstMode B y * B) := (rfl)

/-- The second derivative of `firstMode B` with respect to the height `y`. -/
def firstModeDerivDeriv (B : Matrix ι ι ℂ) (y : ℝ) : Matrix ι ι ℂ :=
  ((-2 * Real.pi) * (-2 * Real.pi)) • (firstMode B y * (B * B))

theorem firstModeDerivDeriv_def (B : Matrix ι ι ℂ) (y : ℝ) :
    firstModeDerivDeriv B y =
      ((-2 * Real.pi) * (-2 * Real.pi)) • (firstMode B y * (B * B)) := (rfl)

/-- The first mode is the analytic matrix exponential. -/
theorem firstMode_eq_exp (B : Matrix ι ι ℂ) (y : ℝ) :
    firstMode B y = NormedSpace.exp ((-2 * Real.pi * y) • B) := by rw [firstMode, modeExp]

theorem hasDerivAt_firstMode_apply (B : Matrix ι ι ℂ) (y : ℝ) (i j : ι) :
    HasDerivAt (fun t ↦ firstMode B t i j) (firstModeDeriv B y i j) y :=
  hasDerivAt_modeExp_apply B (-2 * Real.pi) y i j

theorem hasDerivAt_firstModeDeriv_apply (B : Matrix ι ι ℂ) (y : ℝ) (i j : ι) :
    HasDerivAt (fun t ↦ firstModeDeriv B t i j) (firstModeDerivDeriv B y i j) y := by
  have h := hasDerivWithinAt_univ.mp (Matrix.hasDerivWithinAt_mul_of_entries (s := Set.univ)
    (B' := 0) (fun i j ↦ (hasDerivAt_firstMode_apply B y i j).hasDerivWithinAt)
    (fun i j ↦ (hasDerivAt_const y (B i j)).hasDerivWithinAt) i j)
  convert h.const_mul ((-2 * Real.pi : ℝ) : ℂ) using 1
  · funext t
    simp only [firstModeDeriv, Matrix.smul_apply, Complex.real_smul]
  · simp only [firstModeDeriv, firstModeDerivDeriv, Complex.real_smul, Matrix.mul_zero,
      add_zero, smul_mul_assoc, Matrix.smul_apply, Complex.ofReal_mul, mul_assoc]

theorem commute_firstMode_firstModeDeriv (B : Matrix ι ι ℂ) (y : ℝ) :
    Commute (firstMode B y) (firstModeDeriv B y) :=
  ((Commute.refl (firstMode B y)).mul_right
    (commute_modeExp B (-2 * Real.pi) y).symm).smul_right _

/-- The reduction-of-order kernel. -/
def reductionKernel (k : ℝ) (B : Matrix ι ι ℂ) (y : ℝ) : Matrix ι ι ℂ :=
  y ^ (-k) • modeExp B (4 * Real.pi) y
theorem reductionKernel_def (k : ℝ) (B : Matrix ι ι ℂ) (y : ℝ) :
    reductionKernel k B y = y ^ (-k) • modeExp B (4 * Real.pi) y := (rfl)

/-- The derivative of the reduction-of-order kernel. -/
def reductionKernelDeriv (k : ℝ) (B : Matrix ι ι ℂ) (y : ℝ) : Matrix ι ι ℂ :=
  ((-k) * y ^ (-k - 1)) • modeExp B (4 * Real.pi) y +
    y ^ (-k) • ((4 * Real.pi) • (modeExp B (4 * Real.pi) y * B))

theorem reductionKernelDeriv_def (k : ℝ) (B : Matrix ι ι ℂ) (y : ℝ) :
    reductionKernelDeriv k B y =
      ((-k) * y ^ (-k - 1)) • modeExp B (4 * Real.pi) y +
        y ^ (-k) • ((4 * Real.pi) • (modeExp B (4 * Real.pi) y * B)) := (rfl)

theorem hasDerivAt_reductionKernel_apply (k : ℝ) (B : Matrix ι ι ℂ)
    {y : ℝ} (hy : y ≠ 0) (i j : ι) :
    HasDerivAt (fun t ↦ reductionKernel k B t i j) (reductionKernelDeriv k B y i j) y := by
  have h := (Real.hasDerivAt_rpow_const (p := -k) (Or.inl hy)).ofReal_comp.mul
    (hasDerivAt_modeExp_apply B (4 * Real.pi) y i j)
  convert h using 1
  · funext t
    simp only [reductionKernel, Matrix.smul_apply, Complex.real_smul, Pi.mul_apply]
  · simp only [reductionKernelDeriv, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]

/-- The matrix expression for the fixed real-height Fourier-mode differential equation. -/
def modeODE (k y : ℝ) (B F F' F'' : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  F'' + (k / y) • F' + (2 * Real.pi * k / y) • (F * B) -
    (4 * Real.pi ^ 2) • (F * (B * B))

omit [DecidableEq ι] in
theorem modeODE_def (k y : ℝ) (B F F' F'' : Matrix ι ι ℂ) :
    modeODE k y B F F' F'' = F'' + (k / y) • F' + (2 * Real.pi * k / y) • (F * B) -
      (4 * Real.pi ^ 2) • (F * (B * B)) := (rfl)

/-- The fixed-height Fourier-mode equation on column vectors. -/
def vectorModeODE (k y : ℝ) (B : Matrix ι ι ℂ) (v v' v'' : ι → ℂ) : ι → ℂ :=
  v'' + (k / y) • v' +
    (2 * Real.pi * k / y) • Matrix.mulVec B v -
      (4 * Real.pi ^ 2) • Matrix.mulVec (B * B) v

omit [DecidableEq ι] in
theorem vectorModeODE_def (k y : ℝ) (B : Matrix ι ι ℂ) (v v' v'' : ι → ℂ) :
    vectorModeODE k y B v v' v'' = v'' + (k / y) • v' +
      (2 * Real.pi * k / y) • Matrix.mulVec B v -
        (4 * Real.pi ^ 2) • Matrix.mulVec (B * B) v := (rfl)

omit [DecidableEq ι] in
/-- The column-vector mode expression is additive in the solution and its derivatives. -/
theorem vectorModeODE_add (k y : ℝ) (B : Matrix ι ι ℂ) (u u' u'' v v' v'' : ι → ℂ) :
    vectorModeODE k y B (u + v) (u' + v') (u'' + v'') =
      vectorModeODE k y B u u' u'' + vectorModeODE k y B v v' v'' := by
  ext i
  simp only [vectorModeODE, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Matrix.mulVec_add]
  module

omit [DecidableEq ι] in
/-- Applying a commuting matrix solution to a constant column vector transports the matrix ODE
to the column-vector ODE. -/
theorem vectorModeODE_mulVec_eq (k y : ℝ) (B F F' F'' : Matrix ι ι ℂ) (v : ι → ℂ)
    (hBF : Commute B F) :
    vectorModeODE k y B (Matrix.mulVec F v) (Matrix.mulVec F' v) (Matrix.mulVec F'' v) =
      Matrix.mulVec (modeODE k y B F F' F'') v := by
  have hB2F : B * B * F = F * (B * B) := (hBF.mul_left hBF).eq
  simp only [vectorModeODE, modeODE, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.mulVec_mulVec, hBF.eq, hB2F]

/-- The first mode solves the fixed-height matrix equation. -/
theorem modeODE_firstMode_eq_zero (k y : ℝ) (B : Matrix ι ι ℂ) :
    modeODE k y B (firstMode B y) (firstModeDeriv B y) (firstModeDerivDeriv B y) = 0 := by
  unfold modeODE firstModeDeriv firstModeDerivDeriv
  module

/-- The derivative of `y ↦ firstMode B y * J y`, where `J` is a primitive of
`reductionKernel k B`, expressed using the value of `J` at the given height. -/
def secondModeDeriv (k : ℝ) (B : Matrix ι ι ℂ) (J : Matrix ι ι ℂ) (y : ℝ) :
    Matrix ι ι ℂ :=
  firstModeDeriv B y * J + firstMode B y * reductionKernel k B y

theorem secondModeDeriv_def (k : ℝ) (B : Matrix ι ι ℂ) (J : Matrix ι ι ℂ) (y : ℝ) :
    secondModeDeriv k B J y = firstModeDeriv B y * J + firstMode B y * reductionKernel k B y :=
  (rfl)

/-- The second derivative of `y ↦ firstMode B y * J y`, where `J` is a primitive of
`reductionKernel k B`, expressed using the value of `J` at the given height. -/
def secondModeDerivDeriv (k : ℝ) (B : Matrix ι ι ℂ) (J : Matrix ι ι ℂ) (y : ℝ) :
    Matrix ι ι ℂ :=
  firstModeDerivDeriv B y * J + firstModeDeriv B y * reductionKernel k B y +
    (firstModeDeriv B y * reductionKernel k B y + firstMode B y * reductionKernelDeriv k B y)

theorem secondModeDerivDeriv_def (k : ℝ) (B : Matrix ι ι ℂ) (J : Matrix ι ι ℂ) (y : ℝ) :
    secondModeDerivDeriv k B J y =
      firstModeDerivDeriv B y * J + firstModeDeriv B y * reductionKernel k B y +
        (firstModeDeriv B y * reductionKernel k B y +
          firstMode B y * reductionKernelDeriv k B y) := (rfl)

/-- If each entry of the primitive differentiates to the reduction kernel,
then the product with the first mode has the stated derivative. -/
theorem hasDerivAt_firstMode_mul_apply (k : ℝ) (B : Matrix ι ι ℂ) {J : ℝ → Matrix ι ι ℂ}
    {y : ℝ} (hJ : ∀ i j, HasDerivAt (fun t ↦ J t i j) (reductionKernel k B y i j) y) (i j : ι) :
    HasDerivAt (fun t ↦ (firstMode B t * J t) i j) (secondModeDeriv k B (J y) y i j) y :=
  hasDerivWithinAt_univ.mp (Matrix.hasDerivWithinAt_mul_of_entries (s := univ)
    (fun i j ↦ (hasDerivAt_firstMode_apply B y i j).hasDerivWithinAt)
    (fun i j ↦ (hJ i j).hasDerivWithinAt) i j)

/-- If every entry of `J` has the corresponding entry of the reductionKernel as
its derivative at a nonzero height, then every entry of `secondModeDeriv` along `J` has the
corresponding entry of `secondModeDerivDeriv` as its derivative. -/
theorem hasDerivAt_secondModeDeriv_apply (k : ℝ) (B : Matrix ι ι ℂ)
    {J : ℝ → Matrix ι ι ℂ} {y : ℝ} (hy : y ≠ 0)
    (hJ : ∀ i j, HasDerivAt (fun t ↦ J t i j) (reductionKernel k B y i j) y) (i j : ι) :
    HasDerivAt (fun t ↦ secondModeDeriv k B (J t) t i j)
      (secondModeDerivDeriv k B (J y) y i j) y := by
  have h₁ := Matrix.hasDerivWithinAt_mul_of_entries (s := univ)
    (fun i j ↦ (hasDerivAt_firstModeDeriv_apply B y i j).hasDerivWithinAt)
    (fun i j ↦ (hJ i j).hasDerivWithinAt) i j
  have h₂ := Matrix.hasDerivWithinAt_mul_of_entries (s := univ)
    (fun i j ↦ (hasDerivAt_firstMode_apply B y i j).hasDerivWithinAt)
    (fun i j ↦ (hasDerivAt_reductionKernel_apply k B hy i j).hasDerivWithinAt) i j
  simp only [secondModeDeriv, secondModeDerivDeriv, Matrix.add_apply]
  exact (hasDerivWithinAt_univ.mp h₁).fun_add (hasDerivWithinAt_univ.mp h₂)

/-- At a nonzero height, the explicit mode expressions satisfy the algebraic Fourier-mode
identity under the commutation hypothesis. For a primitive of the reductionKernel,
`hasDerivAt_firstMode_mul_apply` and `hasDerivAt_secondModeDeriv_apply` identify the derivative
expressions with the actual first and second derivatives. -/
theorem modeODE_firstMode_mul_eq_zero (k : ℝ) (B : Matrix ι ι ℂ) {y : ℝ} (hy : y ≠ 0)
    {J : Matrix ι ι ℂ} (hJ : Commute B J) :
    modeODE k y B (firstMode B y * J) (secondModeDeriv k B J y)
      (secondModeDerivDeriv k B J y) = 0 := by
  unfold modeODE secondModeDeriv secondModeDerivDeriv
  unfold firstModeDeriv firstModeDerivDeriv reductionKernelDeriv reductionKernel
  have hJ2 := (hJ.mul_left hJ).eq
  have hM := (commute_modeExp B (4 * Real.pi) y).eq
  have hry : (-k) * y ^ (-k - 1) + (k / y) * y ^ (-k) = 0 := by
    rw [Real.rpow_sub_one hy (-k)]
    field_simp
    ring
  simp only [mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc,
    sub_eq_add_neg, ← hJ.eq, ← hM]
  rw [← mul_assoc B B J, hJ2]
  calc
    _ = ((-k) * y ^ (-k - 1) + (k / y) * y ^ (-k)) •
        (firstMode B y * modeExp B (4 * Real.pi) y) := by
      module
    _ = 0 := by rw [hry, zero_smul]

/-- Matrix Wronskian of two modes together with their explicit derivative matrices. -/
def matrixWronskian (F F' G G' : Matrix ι ι ℂ) : Matrix ι ι ℂ := F * G' - F' * G

omit [DecidableEq ι] in
theorem matrixWronskian_def (F F' G G' : Matrix ι ι ℂ) :
    matrixWronskian F F' G G' = F * G' - F' * G := (rfl)

/-- `firstMode(y) * firstMode(y) * modeExp(4π)(y) = 1`. -/
theorem firstMode_mul_firstMode_mul_modeExp (B : Matrix ι ι ℂ) (y : ℝ)
    :
    firstMode B y * firstMode B y * modeExp B (4 * Real.pi) y = 1 := by
  rw [firstMode, modeExp_mul B _ _ y, modeExp_mul B _ _ y,
    show (-2 * Real.pi + -2 * Real.pi) + 4 * Real.pi = 0 by ring, modeExp_rate_zero B y]

/-- The algebraic Wronskian of the explicit mode expressions is `y ^ (-k) • 1`.
It is the Wronskian of the actual derivatives when `J` is a primitive of the reductionKernel, by
`hasDerivAt_firstMode_mul_apply`. -/
theorem matrixWronskian_firstMode_mul_eq_smul_one (k : ℝ) (B : Matrix ι ι ℂ)
    (J : Matrix ι ι ℂ) (y : ℝ) :
    matrixWronskian (firstMode B y) (firstModeDeriv B y) (firstMode B y * J)
      (secondModeDeriv k B J y) = y ^ (-k) • (1 : Matrix ι ι ℂ) := by
  have hcancel : firstMode B y * (firstModeDeriv B y * J) =
      firstModeDeriv B y * (firstMode B y * J) := by
    rw [← mul_assoc, (commute_firstMode_firstModeDeriv B y).eq, mul_assoc]
  have h : matrixWronskian (firstMode B y) (firstModeDeriv B y) (firstMode B y * J)
      (secondModeDeriv k B J y) = firstMode B y * firstMode B y * reductionKernel k B y := by
    simp only [matrixWronskian, secondModeDeriv]
    noncomm_ring [hcancel]
  rw [h, reductionKernel, mul_smul_comm, firstMode_mul_firstMode_mul_modeExp B y]


/-- Each kernel entry is continuous away from zero. -/
theorem continuousAt_reductionKernel_apply (k : ℝ) (B : Matrix ι ι ℂ)
    {y : ℝ} (hy : y ≠ 0) (i j : ι) :
    ContinuousAt (fun t ↦ reductionKernel k B t i j) y :=
  (hasDerivAt_reductionKernel_apply k B hy i j).continuousAt

/-- Each kernel entry is integrable between positive heights. -/
theorem intervalIntegrable_reductionKernel_apply (k : ℝ) (B : Matrix ι ι ℂ)
    {y : ℝ} (hy : 0 < y) (i j : ι) :
    IntervalIntegrable (fun t ↦ reductionKernel k B t i j) volume 1 y := by
  have hpos : Set.uIcc (1 : ℝ) y ⊆ Set.Ioi 0 :=
    ordConnected_Ioi.uIcc_subset zero_lt_one hy
  exact ContinuousOn.intervalIntegrable fun t ht ↦
    (continuousAt_reductionKernel_apply k B (hpos ht).ne' i j).continuousWithinAt

/-- The generator commutes with the reduction kernel. -/
theorem commute_reductionKernel (k : ℝ) (B : Matrix ι ι ℂ) (y : ℝ) :
    Commute B (reductionKernel k B y) :=
  (commute_modeExp B (4 * Real.pi) y).smul_right _

/-- The primitive with zero value at height one. -/
def primitiveAtOne (k : ℝ) (B : Matrix ι ι ℂ) (y : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ∫ t in (1 : ℝ)..y, reductionKernel k B t i j

theorem primitiveAtOne_apply (k : ℝ) (B : Matrix ι ι ℂ) (y : ℝ) (i j : ι) :
    primitiveAtOne k B y i j = ∫ t in (1 : ℝ)..y, reductionKernel k B t i j := (rfl)

@[simp] theorem primitiveAtOne_height_one (k : ℝ) (B : Matrix ι ι ℂ) :
    primitiveAtOne k B 1 = 0 := by
  ext i j
  simp [primitiveAtOne]

/-- At a positive height, the generator commutes with the height-one primitive. -/
theorem commute_primitiveAtOne (k : ℝ) (B : Matrix ι ι ℂ) {y : ℝ} (hy : 0 < y) :
    Commute B (primitiveAtOne k B y) :=
  MeasureTheory.commute_entrywise_intervalIntegral 1 y B (reductionKernel k B)
    (intervalIntegrable_reductionKernel_apply k B hy) (ae_of_all _ (commute_reductionKernel k B))

/-- At a positive height, each entry of the height-one primitive differentiates to the
corresponding entry of the reduction kernel. -/
theorem hasDerivAt_primitiveAtOne_apply (k : ℝ) (B : Matrix ι ι ℂ)
    {y : ℝ} (hy : 0 < y) (i j : ι) :
    HasDerivAt (fun t ↦ primitiveAtOne k B t i j) (reductionKernel k B y i j) y :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_reductionKernel_apply k B hy i j)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi
      (fun _ hx ↦ continuousAt_reductionKernel_apply k B (ne_of_gt hx) i j) y hy)
    (continuousAt_reductionKernel_apply k B hy.ne' i j)

/-- The tail primitive, when the kernel is integrable at infinity. -/
def primitiveAtTop (k : ℝ) (B : Matrix ι ι ℂ) (y : ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ -∫ t in Ioi y, reductionKernel k B t i j

theorem primitiveAtTop_apply (k : ℝ) (B : Matrix ι ι ℂ) (y : ℝ) (i j : ι) :
    primitiveAtTop k B y i j = -∫ t in Ioi y, reductionKernel k B t i j := (rfl)

/-- The tail-primitive expression tends to zero as its lower endpoint tends to infinity. This
requires no integrability hypothesis and therefore does not by itself assert convergence of a
nonintegrable tail integral. -/
theorem tendsto_primitiveAtTop_atTop (k : ℝ) (B : Matrix ι ι ℂ) :
    Tendsto (primitiveAtTop k B) atTop (𝓝 0) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  simpa only [primitiveAtTop, Matrix.of_apply, Matrix.zero_apply, id_eq, neg_zero] using!
    (tendsto_integral_Ioi_zero (f := fun t ↦ reductionKernel k B t i j)
      (μ := volume) tendsto_id).neg

/-- If every kernel entry is integrable on the tail, the generator commutes with the tail
primitive. -/
theorem commute_primitiveAtTop (k : ℝ) (B : Matrix ι ι ℂ) {y : ℝ}
    (hint : ∀ i j, IntegrableOn (fun t ↦ reductionKernel k B t i j) (Ioi y)) :
    Commute B (primitiveAtTop k B y) := by
  have h := (MeasureTheory.commute_entrywise_integral B (reductionKernel k B)
    (μ := volume.restrict (Ioi y)) hint
    (ae_of_all _ (commute_reductionKernel k B))).neg_right
  have hmatrix : primitiveAtTop k B y =
      -Matrix.of (fun i j ↦ ∫ t in Ioi y, reductionKernel k B t i j) := by
    ext i j
    simp only [primitiveAtTop_apply, Matrix.neg_apply, Matrix.of_apply]
  rw [hmatrix]
  exact h

/-- If the kernel is integrable on every positive tail, each entry of the tail primitive
differentiates to the corresponding kernel entry at every positive height. -/
theorem hasDerivAt_primitiveAtTop_apply (k : ℝ) (B : Matrix ι ι ℂ)
    (hint : ∀ ⦃t : ℝ⦄, 0 < t → ∀ i j,
      IntegrableOn (fun s ↦ reductionKernel k B s i j) (Ioi t))
    {y : ℝ} (hy : 0 < y) (i j : ι) :
    HasDerivAt (fun t ↦ primitiveAtTop k B t i j) (reductionKernel k B y i j) y := by
  simpa only [primitiveAtTop, Matrix.of_apply, neg_neg] using
    (MeasureTheory.hasDerivAt_integral_Ioi_of_continuousOn
      (fun t ht ↦ hint ht i j)
      (fun t ht ↦ (continuousAt_reductionKernel_apply k B ht.ne' i j).continuousWithinAt)
      hy).fun_neg

/-- The second solution supplied by a primitive of the reduction kernel. -/
def secondMode (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (y : ℝ) : Matrix ι ι ℂ :=
  firstMode B y * J y

theorem secondMode_def (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (y : ℝ) :
    secondMode B J y = firstMode B y * J y := (rfl)

/-- The second mode associated to the height-one primitive vanishes at height one. -/
@[simp] theorem secondMode_primitiveAtOne_height_one (k : ℝ) (B : Matrix ι ι ℂ) :
    secondMode B (primitiveAtOne k B) 1 = 0 := by
  simp [secondMode_def]

/-- The derivative of the second mode associated to the height-one primitive is
`exp (2πB)` at height one. It is stated at `J = 0`, the simp normal form of
`primitiveAtOne k B 1`. -/
@[simp] theorem secondModeDeriv_zero_height_one (k : ℝ) (B : Matrix ι ι ℂ) :
    secondModeDeriv k B 0 1 = modeExp B (2 * Real.pi) 1 := by
  rw [secondModeDeriv_def, mul_zero, zero_add, reductionKernel_def, Real.one_rpow, one_smul,
    firstMode_def, modeExp_mul, show -2 * Real.pi + 4 * Real.pi = 2 * Real.pi by ring]

/-- A constant-coefficient combination of the fundamental modes. -/
def vectorSolution (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (a b : ι → ℂ) (y : ℝ) : ι → ℂ :=
  Matrix.mulVec (firstMode B y) a + Matrix.mulVec (secondMode B J y) b

theorem vectorSolution_def (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) (a b : ι → ℂ)
    (y : ℝ) :
    vectorSolution B J a b y =
      Matrix.mulVec (firstMode B y) a + Matrix.mulVec (secondMode B J y) b := (rfl)

/-- The first derivative of a fundamental combination. -/
def vectorSolutionDeriv (k : ℝ) (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ)
    (a b : ι → ℂ) (y : ℝ) : ι → ℂ :=
  Matrix.mulVec (firstModeDeriv B y) a + Matrix.mulVec (secondModeDeriv k B (J y) y) b

theorem vectorSolutionDeriv_def (k : ℝ) (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ)
    (a b : ι → ℂ) (y : ℝ) :
    vectorSolutionDeriv k B J a b y =
      Matrix.mulVec (firstModeDeriv B y) a +
        Matrix.mulVec (secondModeDeriv k B (J y) y) b := (rfl)

/-- The second derivative of a fundamental combination. -/
def vectorSolutionDerivDeriv (k : ℝ) (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ)
    (a b : ι → ℂ) (y : ℝ) : ι → ℂ :=
  Matrix.mulVec (firstModeDerivDeriv B y) a + Matrix.mulVec (secondModeDerivDeriv k B (J y) y) b

theorem vectorSolutionDerivDeriv_def (k : ℝ) (B : Matrix ι ι ℂ)
    (J : ℝ → Matrix ι ι ℂ) (a b : ι → ℂ) (y : ℝ) :
    vectorSolutionDerivDeriv k B J a b y =
      Matrix.mulVec (firstModeDerivDeriv B y) a +
        Matrix.mulVec (secondModeDerivDeriv k B (J y) y) b := (rfl)

/-- If `J` differentiates entrywise to the reduction kernel, the derivative of the fundamental
combination is `vectorSolutionDeriv`. -/
theorem hasDerivAt_vectorSolution (k : ℝ) (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ)
    (a b : ι → ℂ) {y : ℝ}
    (hJ : ∀ i j, HasDerivAt (fun t ↦ J t i j) (reductionKernel k B y i j) y) :
    HasDerivAt (vectorSolution B J a b) (vectorSolutionDeriv k B J a b y) y := by
  have h₁ := Matrix.hasDerivAt_mulVec_of_entries (hasDerivAt_firstMode_apply B y)
    (hasDerivAt_const y a)
  have h₂ := Matrix.hasDerivAt_mulVec_of_entries (hasDerivAt_firstMode_mul_apply k B hJ)
    (hasDerivAt_const y b)
  rw [Matrix.mulVec_zero, add_zero] at h₁ h₂
  exact h₁.fun_add h₂

/-- At a nonzero height, if `J` differentiates entrywise to the reduction kernel, the derivative
of `vectorSolutionDeriv` is `vectorSolutionDerivDeriv`. -/
theorem hasDerivAt_vectorSolutionDeriv (k : ℝ) (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ)
    (a b : ι → ℂ) {y : ℝ} (hy : y ≠ 0)
    (hJ : ∀ i j, HasDerivAt (fun t ↦ J t i j) (reductionKernel k B y i j) y) :
    HasDerivAt (vectorSolutionDeriv k B J a b) (vectorSolutionDerivDeriv k B J a b y) y := by
  have h₁ := Matrix.hasDerivAt_mulVec_of_entries (hasDerivAt_firstModeDeriv_apply B y)
    (hasDerivAt_const y a)
  have h₂ := Matrix.hasDerivAt_mulVec_of_entries (hasDerivAt_secondModeDeriv_apply k B hy hJ)
    (hasDerivAt_const y b)
  rw [Matrix.mulVec_zero, add_zero] at h₁ h₂
  exact h₁.fun_add h₂

/-- At a nonzero height where `B` commutes with the primitive value, every fundamental
combination satisfies the vector mode equation. -/
theorem vectorModeODE_vectorSolution_eq_zero (k : ℝ) (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ)
    (a b : ι → ℂ) {y : ℝ} (hy : y ≠ 0) (hJ : Commute B (J y)) :
    vectorModeODE k y B (vectorSolution B J a b y) (vectorSolutionDeriv k B J a b y)
      (vectorSolutionDerivDeriv k B J a b y) = 0 := by
  have hB : Commute B (firstMode B y) := commute_modeExp B (-2 * Real.pi) y
  rw [vectorSolution, vectorSolutionDeriv, vectorSolutionDerivDeriv, secondMode, vectorModeODE_add,
    vectorModeODE_mulVec_eq _ _ _ _ _ _ _ hB,
    vectorModeODE_mulVec_eq _ _ _ _ _ _ _ (hB.mul_right hJ),
    modeODE_firstMode_eq_zero, modeODE_firstMode_mul_eq_zero k B hy hJ]
  simp

theorem modeExp_two_pi_mul_firstMode_one (B : Matrix ι ι ℂ) :
    modeExp B (2 * Real.pi) 1 * firstMode B 1 = 1 := by
  rw [firstMode, modeExp_mul,
    show 2 * Real.pi + -2 * Real.pi = 0 by ring, modeExp_rate_zero]

/-- Height-one value and derivative of the vector solution, as a linear map of the
coefficient pair. -/
def heightOneVectorInitialData (k : ℝ) (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) :
    ((ι → ℂ) × (ι → ℂ)) →ₗ[ℂ] ((ι → ℂ) × (ι → ℂ)) :=
  ((Matrix.mulVecLin (firstMode B 1)).coprod (Matrix.mulVecLin (secondMode B J 1))).prod
    ((Matrix.mulVecLin (firstModeDeriv B 1)).coprod
      (Matrix.mulVecLin (secondModeDeriv k B (J 1) 1)))

/-- The height-one data map evaluates the vector solution and its derivative at
height one. -/
@[simp]
theorem heightOneVectorInitialData_apply (k : ℝ) (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ)
    (ab : (ι → ℂ) × (ι → ℂ)) :
    heightOneVectorInitialData k B J ab =
      (vectorSolution B J ab.1 ab.2 1,
        vectorSolutionDeriv k B J ab.1 ab.2 1) := (rfl)

/-- The second coefficient recovered from height-one Cauchy data. -/
def heightOneSecondCoefficient (B : Matrix ι ι ℂ)
    (uv : (ι → ℂ) × (ι → ℂ)) : ι → ℂ :=
  Matrix.mulVec (firstMode B 1) uv.2 - Matrix.mulVec (firstModeDeriv B 1) uv.1

theorem heightOneSecondCoefficient_def (B : Matrix ι ι ℂ)
    (uv : (ι → ℂ) × (ι → ℂ)) :
    heightOneSecondCoefficient B uv =
      Matrix.mulVec (firstMode B 1) uv.2 - Matrix.mulVec (firstModeDeriv B 1) uv.1 := (rfl)

/-- Recover both coefficients from height-one Cauchy data. -/
def heightOneVectorCoefficients (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ)
    (uv : (ι → ℂ) × (ι → ℂ)) : (ι → ℂ) × (ι → ℂ) :=
  (Matrix.mulVec
      (modeExp B (2 * Real.pi) 1)
      (uv.1 - Matrix.mulVec (secondMode B J 1)
        (heightOneSecondCoefficient B uv)),
    heightOneSecondCoefficient B uv)

theorem heightOneVectorCoefficients_def (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ)
    (uv : (ι → ℂ) × (ι → ℂ)) :
    heightOneVectorCoefficients B J uv =
      (Matrix.mulVec (modeExp B (2 * Real.pi) 1)
        (uv.1 - Matrix.mulVec (secondMode B J 1)
          (heightOneSecondCoefficient B uv)),
      heightOneSecondCoefficient B uv) := (rfl)

/-- Recovering coefficients is a left inverse to taking
height-one data. -/
theorem leftInverse_heightOneVectorCoefficients (k : ℝ) (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) :
    Function.LeftInverse (heightOneVectorCoefficients B J)
      (heightOneVectorInitialData k B J) := by
  rintro ⟨a, b⟩
  have hW : firstMode B 1 * secondModeDeriv k B (J 1) 1 -
      firstModeDeriv B 1 * secondMode B J 1 = 1 := by
    simpa [matrixWronskian, secondMode] using! matrixWronskian_firstMode_mul_eq_smul_one k B (J 1) 1
  -- The Wronskian recovers the second coefficient.
  have hb : heightOneSecondCoefficient B
      (heightOneVectorInitialData k B J (a, b)) = b := by
    simp only [heightOneSecondCoefficient, heightOneVectorInitialData_apply,
      vectorSolution, vectorSolutionDeriv, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, (commute_firstMode_firstModeDeriv B 1).eq]
    rw [add_sub_add_left_eq_sub, ← Matrix.sub_mulVec, hW, Matrix.one_mulVec]
  simp only [heightOneVectorCoefficients, hb, Prod.mk.injEq, and_true]
  rw [heightOneVectorInitialData_apply, vectorSolution, add_sub_cancel_right,
    Matrix.mulVec_mulVec, modeExp_two_pi_mul_firstMode_one B, Matrix.one_mulVec]

/-- Recovering coefficients is a right inverse to taking
height-one data. -/
theorem rightInverse_heightOneVectorCoefficients (k : ℝ) (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) :
    Function.RightInverse (heightOneVectorCoefficients B J)
      (heightOneVectorInitialData k B J) := by
  have hleft := leftInverse_heightOneVectorCoefficients k B J
  exact hleft.rightInverse_of_surjective (LinearMap.surjective_of_injective hleft.injective)

/-- Coefficients and height-one Cauchy data are
linearly equivalent over `ℂ`. -/
def heightOneVectorInitialDataEquiv (k : ℝ) (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ) :
    ((ι → ℂ) × (ι → ℂ)) ≃ₗ[ℂ] ((ι → ℂ) × (ι → ℂ)) where
  __ := heightOneVectorInitialData k B J
  invFun := heightOneVectorCoefficients B J
  left_inv := leftInverse_heightOneVectorCoefficients k B J
  right_inv := rightInverse_heightOneVectorCoefficients k B J

@[simp]
theorem heightOneVectorInitialDataEquiv_apply (k : ℝ) (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ)
    (ab : (ι → ℂ) × (ι → ℂ)) :
    heightOneVectorInitialDataEquiv k B J ab =
      heightOneVectorInitialData k B J ab := (rfl)

@[simp]
theorem heightOneVectorInitialDataEquiv_symm_apply (k : ℝ) (B : Matrix ι ι ℂ) (J : ℝ → Matrix ι ι ℂ)
    (uv : (ι → ℂ) × (ι → ℂ)) :
    (heightOneVectorInitialDataEquiv k B J).symm uv =
      heightOneVectorCoefficients B J uv := (rfl)

/-- A vector solution has unique constant coefficients once
its height-one value and derivative are fixed. -/
theorem vectorSolution_coefficients_unique (k : ℝ) (B : Matrix ι ι ℂ)
    (J : ℝ → Matrix ι ι ℂ) (a b c d : ι → ℂ)
    (hvalue : vectorSolution B J a b 1 =
      vectorSolution B J c d 1)
    (hderiv : vectorSolutionDeriv k B J a b 1 =
      vectorSolutionDeriv k B J c d 1) : (a, b) = (c, d) :=
  (leftInverse_heightOneVectorCoefficients k B J).injective
    (by simp [hvalue, hderiv])

end ParabolicFundamentalModes
end TauCeti
