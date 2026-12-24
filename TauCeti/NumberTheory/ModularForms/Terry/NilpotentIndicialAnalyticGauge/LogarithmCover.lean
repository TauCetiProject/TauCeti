/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.NilpotentIndicialAnalyticGauge.Construction
import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import TauCeti.Analysis.Calculus.Deriv.Matrix
public import TauCeti.Analysis.Complex.Conformal.Continuation.Log
public import TauCeti.Analysis.ODE.Complex.ScalarLinear
public import TauCeti.Topology.Algebra.Module.Matrix

/-!
# Normalized logarithmic gauges and local monodromy

For a holomorphic coefficient matrix whose residue has one eigenvalue, the normalized
holomorphic gauge gives a fundamental matrix on the logarithm cover. This file continues the
horizontal solutions around a positive circle and computes the induced map on initial values.

This is the single-eigenvalue local case of Deligne, *Équations différentielles à points
singuliers réguliers*, LNM 163 (1970), II.5.6, p. 96. For the horizontal equation with coefficient
matrix B(z)/z, the connection is d − B(z) dz/z and its residue is −B(0).
-/

open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Operator Topology
open Filter Metric Set unitInterval Matrix
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance 100] LieRing.ofAssociativeRing
namespace TauCeti
@[expose] public section
section Determinant
variable {d : Type*} [Fintype d] [DecidableEq d]
/-- Trace antiderivative. -/
noncomputable def nilpotentDetExponent (B : ℕ → Matrix d d ℂ) (q : ℂ) : ℂ :=
  ∑' n : ℕ, (B (n + 1)).trace / (n + 1) * q ^ (n + 1)
omit [DecidableEq d] in
/-- Termwise differentiation of the trace antiderivative. -/
theorem hasDerivAt_nilpotentDetExponent {B : ℕ → Matrix d d ℂ} {q F : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ₑ < (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (B n).trace).radius)
    (hF : HasSum (fun n ↦ (B n).trace * q ^ n) F) : HasDerivAt (nilpotentDetExponent B)
      ((F - (B 0).trace) / q) q := by
  change HasDerivAt
    (fun z ↦ ∑' n : ℕ, (B (n + 1)).trace / (n + 1) * z ^ (n + 1))
    ((F - (B 0).trace) / q) q
  exact hasDerivAt_tsum_div_mul_pow_succ hq0 hq hF
omit [DecidableEq d] in
/-- Trace series. -/ theorem hasFPowerSeriesOnBall_matrix_trace {Bfun : ℂ → Matrix d d ℂ}
    {B : ℕ → Matrix d d ℂ} {R : ℝ≥0∞} (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R) :
    HasFPowerSeriesOnBall (fun q ↦ (Bfun q).trace)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (B n).trace) 0 R := by
  classical
  let tr : Matrix d d ℂ →L[ℂ] ℂ :=
    ⟨Matrix.traceLinearMap d ℂ ℂ, LinearMap.continuous_of_finiteDimensional _⟩
  rw [← mkPiRingSeries_eq_ofScalars]
  change HasFPowerSeriesOnBall (tr ∘ Bfun) (mkPiRingSeries ℂ (tr ∘ B)) 0 R
  rw [← ContinuousLinearMap.compFormalMultilinearSeries_mkPiRingSeries]
  exact tr.comp_hasFPowerSeriesOnBall hB
omit [DecidableEq d] in
/-- The trace antiderivative has the full radius of the input matrix series. -/
theorem hasFPowerSeriesOnBall_nilpotentDetExponent {Bfun : ℂ → Matrix d d ℂ}
    {B : ℕ → Matrix d d ℂ} {R : ℝ≥0∞} (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R) :
    HasFPowerSeriesOnBall (nilpotentDetExponent B)
      (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (B n).trace / n) 0 R := by
  classical
  change HasFPowerSeriesOnBall
    (fun z ↦ ∑' n : ℕ, (B (n + 1)).trace / (n + 1) * z ^ (n + 1))
    (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (B n).trace / n) 0 R
  exact hasFPowerSeriesOnBall_tsum_div_mul_pow_succ (𝕜 := ℂ)
    (fun n ↦ (B n).trace) hB.r_pos (hasFPowerSeriesOnBall_matrix_trace hB).r_le
omit [DecidableEq d] in
/-- The trace antiderivative has the expected derivative at the origin. -/
theorem deriv_nilpotentDetExponent_zero {Bfun : ℂ → Matrix d d ℂ}
    {B : ℕ → Matrix d d ℂ} {R : ℝ≥0∞} (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R) :
    deriv (nilpotentDetExponent B) 0 = (B 1).trace := by
  classical
  simpa using ((hasFPowerSeriesOnBall_nilpotentDetExponent hB).deriv_ofScalars.coeff_zero 1).symm
/-- The nonvanishing scalar predicted by the determinant formula. -/
noncomputable def nilpotentDetFormula (B : ℕ → Matrix d d ℂ) (q : ℂ) : ℂ :=
  Complex.exp (nilpotentDetExponent B q)
omit [DecidableEq d] in
/-- The predicted determinant is nonzero everywhere. -/
theorem nilpotentDetFormula_ne_zero (B : ℕ → Matrix d d ℂ) (q : ℂ) :
    nilpotentDetFormula B q ≠ 0 := Complex.exp_ne_zero _
omit [DecidableEq d] in
/-- Differential equation for the predicted determinant away from zero. -/
theorem hasDerivAt_nilpotentDetFormula {B : ℕ → Matrix d d ℂ} {q F : ℂ} (hq0 : q ≠ 0)
    (hq : ‖q‖ₑ < (FormalMultilinearSeries.ofScalars ℂ fun n ↦ (B n).trace).radius)
    (hF : HasSum (fun n ↦ (B n).trace * q ^ n) F) : HasDerivAt (nilpotentDetFormula B)
      (nilpotentDetFormula B q * ((F - (B 0).trace) / q)) q := by
  exact (Complex.hasDerivAt_exp _).comp q (hasDerivAt_nilpotentDetExponent hq0 hq hF)
omit [DecidableEq d] in
/-- The predicted determinant satisfies its scalar differential equation on the whole disc. -/
theorem hasDerivAt_nilpotentDetFormula_deriv {Bfun : ℂ → Matrix d d ℂ}
    {B : ℕ → Matrix d d ℂ} {R : ℝ≥0∞} (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    {q : ℂ} (hq : ‖q‖ₑ < R) : HasDerivAt (nilpotentDetFormula B)
      (nilpotentDetFormula B q * deriv (nilpotentDetExponent B) q) q := by
  classical
  have hΦ := ((hasFPowerSeriesOnBall_nilpotentDetExponent hB).analyticAt_of_mem
    (mem_eball_zero_iff.mpr hq)).differentiableAt.hasDerivAt
  exact (Complex.hasDerivAt_exp _).comp q hΦ
private theorem hasDerivAt_matrix_entry
    {H : ℂ → Matrix d d ℂ} {H' : Matrix d d ℂ} {z : ℂ}
    (hH : HasDerivAt H H' z) (i j : d) :
    HasDerivAt (fun q ↦ H q i j) (H' i j) z := by
  let row : Matrix d d ℂ →L[ℂ] (d → ℂ) := ContinuousLinearMap.proj i
  let entry : (d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
  change HasDerivAt ((entry.comp row) ∘ H) ((entry.comp row) H') z
  simpa [ContinuousLinearMap.comp_apply] using
    ((entry.comp row).hasFDerivAt.comp z hH.hasFDerivAt).hasDerivAt

/-- The determinant derivative at the regular singular point is `tr B₁`. -/
theorem hasDerivAt_det_nilpotentAnalyticGauge_zero {Bfun : ℂ → Matrix d d ℂ}
    {B : ℕ → Matrix d d ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hN : LieAlgebra.ad ℂ _ N ^ k = 0) : HasDerivAt
      (fun z ↦ (nilpotentAnalyticGauge B N k z).det) (B 1).trace 0 := by
  have hH := hasFPowerSeriesOnBall_nilpotentAnalyticGauge (N := N) (k := k) hB
  have hderiv := (hH.analyticAt_of_mem (mem_eball_self hB.r_pos)).differentiableAt.hasDerivAt
  have hdet := Matrix.hasDerivAt_det_of_entries_adjugate (hasDerivAt_matrix_entry hderiv)
  simpa [nilpotentAnalyticGauge_zero hB, deriv_nilpotentAnalyticGauge_zero hB,
    Matrix.adjugate_one, Matrix.one_mul,
    trace_nilpotentGaugeCoeff_one B N k hN] using hdet
/-- Determinant derivative after division by a nonzero Euler coordinate. -/
theorem hasDerivAt_det_of_smul_deriv_eq {H : ℂ → Matrix d d ℂ} {H' A B C : Matrix d d ℂ} {q : ℂ}
    (hH : HasDerivAt H H' q) (hA : H q = A) (hq : q ≠ 0)
    (heq : q • H' = B * A - A * C) :
    HasDerivAt (fun z ↦ (H z).det) (A.det * ((B.trace - C.trace) / q)) q := by
  have hH' : H' = q⁻¹ • (B * A - A * C) := by
    rw [← inv_smul_smul₀ hq H', heq]
  have hdet := Matrix.hasDerivAt_det_of_entries_adjugate (hasDerivAt_matrix_entry hH)
  have hleft : (A.adjugate * (B * A)).trace = A.det * B.trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have hright : (A.adjugate * (A * C)).trace = A.det * C.trace := by
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul]
  rw [hA, hH', Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sub, Matrix.trace_sub,
    hleft, hright] at hdet
  convert hdet using 1
  ring

/-- Determinant differential equation for the constructed analytic gauge. -/
theorem hasDerivAt_det_nilpotentAnalyticGauge {Bfun : ℂ → Matrix d d ℂ}
    {B : ℕ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N) (hN : LieAlgebra.ad ℂ _ N ^ k = 0)
    {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ₑ < R) : HasDerivAt
      (fun z ↦ (nilpotentAnalyticGauge B N k z).det)
      ((nilpotentAnalyticGauge B N k q).det * (((Bfun q).trace - (B 0).trace) / q)) q := by
  let H := nilpotentAnalyticGauge B N k
  have hH : AnalyticAt ℂ H q := by
    change AnalyticAt ℂ (nilpotentAnalyticGauge B N k) q
    exact (hasFPowerSeriesOnBall_nilpotentAnalyticGauge (N := N) (k := k) hB).analyticAt_of_mem
      (mem_eball_zero_iff.mpr hq)
  have heq : q • deriv H q = Bfun q * H q - H q * B 0 := by
    rw [hB0]
    exact nilpotentAnalyticGauge_smul_deriv_eq_rhs hB hB0 hN hq
  simpa [H] using hasDerivAt_det_of_smul_deriv_eq hH.differentiableAt.hasDerivAt rfl hq0 heq
/-- The actual gauge determinant satisfies the same scalar ODE on the whole disc. -/
theorem hasDerivAt_det_nilpotentAnalyticGauge_deriv {Bfun : ℂ → Matrix d d ℂ}
    {B : ℕ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N) (hN : LieAlgebra.ad ℂ _ N ^ k = 0)
    {q : ℂ} (hq : ‖q‖ₑ < R) : HasDerivAt (fun z ↦ (nilpotentAnalyticGauge B N k z).det)
      ((nilpotentAnalyticGauge B N k q).det * deriv (nilpotentDetExponent B) q) q := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simpa [nilpotentAnalyticGauge_zero hB, deriv_nilpotentDetExponent_zero hB] using
      hasDerivAt_det_nilpotentAnalyticGauge_zero hB hN
  · have htr := hasFPowerSeriesOnBall_matrix_trace hB
    have hΦ := hasDerivAt_nilpotentDetExponent hq0 (hq.trans_le htr.r_le) (htr.hasSum_ofScalars hq)
    simpa [hΦ.deriv] using hasDerivAt_det_nilpotentAnalyticGauge hB hB0 hN hq0 hq
/-- Exact determinant formula for the constructed gauge on the whole input disc. -/
theorem det_nilpotentAnalyticGauge_eq_nilpotentDetFormula {Bfun : ℂ → Matrix d d ℂ}
    {B : ℕ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N) (hN : LieAlgebra.ad ℂ _ N ^ k = 0) :
    Set.EqOn (fun q ↦ (nilpotentAnalyticGauge B N k q).det) (nilpotentDetFormula B)
      (Metric.eball 0 R) := by
  let g := fun q ↦ (nilpotentAnalyticGauge B N k q).det
  let f := nilpotentDetFormula B
  let U := Metric.eball (0 : ℂ) R
  have hg (q : ℂ) (hq : q ∈ U) :
      HasDerivAt g (deriv (nilpotentDetExponent B) q * g q) q := by
    simpa only [g, mul_comm] using
      hasDerivAt_det_nilpotentAnalyticGauge_deriv hB hB0 hN (mem_eball_zero_iff.mp hq)
  have hf (q : ℂ) (hq : q ∈ U) :
      HasDerivAt f (deriv (nilpotentDetExponent B) q * f q) q := by
    simpa only [f, mul_comm] using
      hasDerivAt_nilpotentDetFormula_deriv hB (mem_eball_zero_iff.mp hq)
  have hz : (0 : ℂ) ∈ U := mem_eball_self hB.r_pos
  obtain ⟨C, hC⟩ := Metric.isOpen_eball.exists_eq_const_mul_of_hasDerivAt_mul
    (S := Set.univ) isPreconnected_eball dense_univ
    (fun q hq ↦ (hg q hq).differentiableAt.differentiableWithinAt)
    (fun q hq ↦ (hf q hq).differentiableAt.differentiableWithinAt)
    hz (nilpotentDetFormula_ne_zero B 0)
    (fun q hq ↦ hg q hq.1) (fun q hq ↦ hf q hq.1)
  have hOne : C = 1 := by
    simpa [g, f, nilpotentAnalyticGauge_zero hB, nilpotentDetFormula,
      nilpotentDetExponent] using (hC 0 hz).symm
  intro q hq
  simpa only [hOne, one_mul] using hC q hq

/-- The constructed gauge is invertible everywhere on the input disc. -/
theorem isUnit_nilpotentAnalyticGauge {Bfun : ℂ → Matrix d d ℂ}
    {B : ℕ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N) (hN : LieAlgebra.ad ℂ _ N ^ k = 0)
    {q : ℂ} (hq : ‖q‖ₑ < R) : IsUnit (nilpotentAnalyticGauge B N k q) := by
  have hdet := det_nilpotentAnalyticGauge_eq_nilpotentDetFormula hB hB0 hN
    (mem_eball_zero_iff.mpr hq)
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [show (nilpotentAnalyticGauge B N k q).det = nilpotentDetFormula B q from hdet]
  exact (nilpotentDetFormula_ne_zero B q).isUnit

end Determinant
section LogarithmCover
variable {d : Type*} [Fintype d] [DecidableEq d]
section OperatorNorm
open scoped Matrix.Norms.Operator
/-- The constant indicial matrix `r I + N`. -/
def nilpotentIndicialMatrix (r : ℂ) (N : Matrix d d ℂ) : Matrix d d ℂ := r • 1 + N
/-- The exact local monodromy determined by the indicial matrix. -/
noncomputable def nilpotentLocalMonodromy (r : ℂ) (N : Matrix d d ℂ) : Matrix d d ℂ :=
  NormedSpace.exp ((2 * Real.pi * Complex.I) • nilpotentIndicialMatrix r N)
/-- The fundamental matrix constructed on the universal logarithm cover. -/
noncomputable def nilpotentLogFundamentalMatrix
    (B : ℕ → Matrix d d ℂ) (r : ℂ) (N : Matrix d d ℂ) (k : ℕ) (z : ℂ) : Matrix d d ℂ :=
  nilpotentAnalyticGauge B N k (Complex.exp z) *
    NormedSpace.exp (z • nilpotentIndicialMatrix r N)
end OperatorNorm
/-- The logarithm-cover fundamental matrix is invertible throughout its input domain. -/
theorem isUnit_nilpotentLogFundamentalMatrix
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hN : LieAlgebra.ad ℂ _ N ^ k = 0)
    {z : ℂ} (hz : ‖Complex.exp z‖ₑ < R) :
    IsUnit (nilpotentLogFundamentalMatrix B r N k z) :=
  (isUnit_nilpotentAnalyticGauge hB
    (by simpa [nilpotentIndicialMatrix] using hB0) hN hz).mul (Matrix.isUnit_exp _)
/-- The logarithm-cover fundamental matrix solves the pulled-back regular system. -/
theorem hasDerivAt_nilpotentLogFundamentalMatrix
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hN : LieAlgebra.ad ℂ _ N ^ k = 0)
    {z : ℂ} (hz : ‖Complex.exp z‖ₑ < R) :
    HasDerivAt (nilpotentLogFundamentalMatrix B r N k)
      (Bfun (Complex.exp z) * nilpotentLogFundamentalMatrix B r N k z) z := by
  let A := nilpotentIndicialMatrix r N; let H := nilpotentAnalyticGauge B N k
  have hH := hasFPowerSeriesOnBall_nilpotentAnalyticGauge (N := N) (k := k) hB
  have hHq : DifferentiableAt ℂ H (Complex.exp z) :=
    (hH.analyticAt_of_mem (mem_eball_zero_iff.mpr hz)).differentiableAt
  have hcomp : HasDerivAt (fun u ↦ H (Complex.exp u))
      (Complex.exp z • deriv H (Complex.exp z)) z := by
    change HasDerivAt (H ∘ Complex.exp) (Complex.exp z • deriv H (Complex.exp z)) z
    simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply] using
      (hHq.hasFDerivAt.comp z (Complex.hasDerivAt_exp z).hasFDerivAt).hasDerivAt
  have hgauge :
      Complex.exp z • deriv H (Complex.exp z) = Bfun (Complex.exp z) * H (Complex.exp z) -
        H (Complex.exp z) * A := nilpotentAnalyticGauge_smul_deriv_eq_rhs hB
      (by simpa [A, nilpotentIndicialMatrix] using hB0) hN hz
  have hexp := by
    open scoped Matrix.Norms.Operator in
      exact hasDerivAt_exp_smul_const' A z
  change HasDerivAt
    ((fun u ↦ H (Complex.exp u)) * (fun u ↦ NormedSpace.exp (u • A)))
    (Bfun (Complex.exp z) * (H (Complex.exp z) * NormedSpace.exp (z • A))) z
  convert hcomp.mul hexp using 1; rw [hgauge]; noncomm_ring

/-- Every column of the fundamental matrix solves the pulled-back vector system. -/
theorem hasDerivAt_nilpotentLogFundamentalVec
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hN : LieAlgebra.ad ℂ _ N ^ k = 0) (c : d → ℂ)
    {z : ℂ} (hz : ‖Complex.exp z‖ₑ < R) :
    HasDerivAt (fun u ↦ nilpotentLogFundamentalMatrix B r N k u *ᵥ c)
      (Bfun (Complex.exp z) *ᵥ (nilpotentLogFundamentalMatrix B r N k z *ᵥ c)) z := by
  let L := (Matrix.mulVecBilin ℂ ℂ (m := d) (n := d)).toContinuousBilinearMap.flip c
  have hY := hasDerivAt_nilpotentLogFundamentalMatrix hB hB0 hN hz
  have hcomp := (L.hasFDerivAt.comp z hY.hasFDerivAt).hasDerivAt
  change HasDerivAt (L ∘ nilpotentLogFundamentalMatrix B r N k)
    (Bfun (Complex.exp z) *ᵥ (nilpotentLogFundamentalMatrix B r N k z *ᵥ c)) z
  simpa [L, Matrix.mulVec_mulVec, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply] using hcomp
/-- Advancing once around the puncture acts by the exact right local monodromy. -/
theorem nilpotentLogFundamentalMatrix_add_two_pi_mul_I
    (B : ℕ → Matrix d d ℂ) (r : ℂ) (N : Matrix d d ℂ) (k : ℕ) (z : ℂ) :
    nilpotentLogFundamentalMatrix B r N k (z + 2 * Real.pi * Complex.I) =
      nilpotentLogFundamentalMatrix B r N k z * nilpotentLocalMonodromy r N := by
  have hcomm : Commute
      (z • nilpotentIndicialMatrix r N)
      ((2 * Real.pi * Complex.I) • nilpotentIndicialMatrix r N) :=
    ((Commute.refl (nilpotentIndicialMatrix r N)).smul_left z).smul_right
      (2 * Real.pi * Complex.I)
  rw [nilpotentLogFundamentalMatrix, nilpotentLogFundamentalMatrix,
    nilpotentLocalMonodromy, Complex.exp_periodic z, add_smul,
    NormedSpace.exp_add_of_commute hcomm, mul_assoc]
  rw [Matrix.mul_assoc]
end LogarithmCover

private theorem exists_logContinuation_with_exp {ρ : ℝ} (hρ : 0 < ρ) :
    let γ : I → ℂ := fun t ↦ circleMap 0 ρ (2 * Real.pi * t)
    ∃ L : I → ℂ → ℂ, IsAnalyticContinuationAlong L γ univ ∧
      L 0 = Complex.log ∧ (∀ z, L 1 z = Complex.log z + 2 * Real.pi * Complex.I) ∧
      ∀ t, (Complex.exp ∘ L t) =ᶠ[𝓝 (γ t)] id := by
  let γ : I → ℂ := fun t ↦ circleMap 0 ρ (2 * Real.pi * t)
  obtain ⟨L, hL, hL0, hL1⟩ := exists_isAnalyticContinuationAlong_log_circleMap hρ
  have hExp : IsAnalyticContinuationAlong (fun t ↦ Complex.exp ∘ L t) γ univ :=
    hL.analyticAt_comp (Φ := Complex.exp) (fun _ _ ↦ analyticAt_cexp)
  have h0 : (Complex.exp ∘ L 0) =ᶠ[𝓝 (γ 0)] id := by
    rw [hL0]
    filter_upwards [eventually_ne_nhds
      (circleMap_ne_center hρ.ne' : γ 0 ≠ 0)] with z hz
    exact Complex.exp_log hz
  exact ⟨L, hL, hL0, hL1, fun _ ↦ hExp.eventuallyEq_of_mapsTo
    (U := univ) isPreconnected_univ isOpen_univ differentiableOn_id (by simp)
    (mem_univ 0) (mem_univ _) h0⟩

private theorem hasDerivAt_nilpotentFundamental_log_branch
    {d : Type*} [Fintype d] [DecidableEq d]
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hN : LieAlgebra.ad ℂ _ N ^ k = 0) (c : d → ℂ)
    {q : ℂ} (hq : ‖q‖ₑ < R) {L : ℂ → ℂ} (hL : AnalyticAt ℂ L q)
    (hExp : (Complex.exp ∘ L) =ᶠ[𝓝 q] id) :
    let f : ℂ → d → ℂ := fun z ↦ nilpotentLogFundamentalMatrix B r N k (L z) *ᵥ c
    HasDerivAt f ((q⁻¹ • Bfun q) *ᵥ f q) q := by
  have heq : Complex.exp (L q) = q := hExp.eq_of_nhds
  have hcover := hasDerivAt_nilpotentLogFundamentalVec hB hB0 hN c
    (show ‖Complex.exp (L q)‖ₑ < R by rwa [heq])
  have hlog : HasDerivAt L (Complex.exp (L q))⁻¹ q :=
    HasDerivAt.of_local_left_inverse hL.continuousAt (Complex.hasDerivAt_exp (L q))
      (Complex.exp_ne_zero _) hExp
  rw [heq] at hlog
  have hchain := hcover.scomp q hlog
  rw [congrArg Bfun heq] at hchain
  simpa only [Function.comp_def, Matrix.smul_mulVec] using hchain

/-- A positive meridian acts on the initial-value fibre by the residue exponential
conjugated through the normalized logarithm-cover fundamental matrix. The equation
downstairs is the horizontal equation for the connection d − B(z) dz/z. -/
private theorem exists_nilpotent_regularSingular_meridian_continuation
    {d : Type*} [Fintype d] [DecidableEq d]
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hN : LieAlgebra.ad ℂ _ N ^ k = 0)
    {ρ : ℝ} (hρ : 0 < ρ) (hρR : ‖(ρ : ℂ)‖ₑ < R) (a : d → ℂ) :
    let γ : I → ℂ := fun t ↦ circleMap 0 ρ (2 * Real.pi * t)
    let Y₀ := nilpotentLogFundamentalMatrix B r N k (Complex.log (ρ : ℂ))
    ∃ f : I → ℂ → d → ℂ, IsAnalyticContinuationAlong f γ univ ∧
      (∀ t, ∀ᶠ z in 𝓝 (γ t), HasDerivAt (f t) ((z⁻¹ • Bfun z) *ᵥ f t z) z) ∧
      f 0 ρ = a ∧ f 1 ρ = Y₀ *ᵥ (nilpotentLocalMonodromy r N *ᵥ (Y₀⁻¹ *ᵥ a)) := by
  let γ : I → ℂ := fun t ↦ circleMap 0 ρ (2 * Real.pi * t)
  let Y := nilpotentLogFundamentalMatrix B r N k
  let Y₀ := Y (Complex.log (ρ : ℂ))
  let c := Y₀⁻¹ *ᵥ a
  let Φ : ℂ → d → ℂ := fun w ↦ Y w *ᵥ c
  obtain ⟨L, hL, hL0, hL1, hExp⟩ := exists_logContinuation_with_exp hρ
  have hγR (t : I) : ‖γ t‖ₑ < R := by
    have hn : ‖γ t‖ = ‖(ρ : ℂ)‖ := by simp [γ, norm_circleMap_zero]
    have hnₑ : ‖γ t‖ₑ = ‖(ρ : ℂ)‖ₑ := by simpa only [ofReal_norm] using congrArg ENNReal.ofReal hn
    rwa [hnₑ]
  have hΦ : AnalyticOnNhd ℂ Φ {w : ℂ | ‖Complex.exp w‖ₑ < R} := by
    have hopen : IsOpen {w : ℂ | ‖Complex.exp w‖ₑ < R} :=
      isOpen_lt (continuous_eNorm.comp Complex.continuous_exp) continuous_const
    have hD : DifferentiableOn ℂ Φ {w : ℂ | ‖Complex.exp w‖ₑ < R} :=
      fun _ hw ↦
        DifferentiableAt.differentiableWithinAt
          (hasDerivAt_nilpotentLogFundamentalVec hB hB0 hN c hw).differentiableAt
    exact hD.analyticOnNhd hopen
  refine ⟨fun t z ↦ Φ (L t z), hL.analyticAt_comp (Φ := Φ) (fun t _ ↦ ?_),
    ?_, ?_, ?_⟩
  · have heq : Complex.exp (L t (γ t)) = γ t := (hExp t).eq_of_nhds
    exact hΦ _ (show ‖Complex.exp (L t (γ t))‖ₑ < R by rw [heq]; exact hγR t)
  · intro t
    have hopen : IsOpen {z : ℂ | ‖z‖ₑ < R} := isOpen_lt continuous_eNorm continuous_const
    filter_upwards [hopen.mem_nhds (hγR t),
      (hL.analyticAt t (mem_univ _)).eventually_analyticAt,
      (hExp t).eventuallyEq_nhds] with z hzR hzL hzExp
    exact hasDerivAt_nilpotentFundamental_log_branch hB hB0 hN c hzR hzL hzExp
  · have hunit := isUnit_nilpotentLogFundamentalMatrix hB hB0 hN
      (show ‖Complex.exp (Complex.log (ρ : ℂ))‖ₑ < R by
        rwa [Complex.exp_log (by exact_mod_cast hρ.ne')])
    have hdet : IsUnit Y₀.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    change Y (L 0 ρ) *ᵥ c = a
    rw [hL0, show Y (Complex.log (ρ : ℂ)) = Y₀ from rfl]
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Y₀ hdet, Matrix.one_mulVec]
  · change Y (L 1 ρ) *ᵥ c = Y₀ *ᵥ (nilpotentLocalMonodromy r N *ᵥ c)
    rw [hL1]
    simp only [Y, Y₀, nilpotentLogFundamentalMatrix_add_two_pi_mul_I, Matrix.mulVec_mulVec]

/-- For the horizontal equation with coefficient B(z)/z and a single residue eigenvalue, a
positive meridian acts on initial values at a positive real basepoint by the residue exponential,
conjugated by a fixed invertible matrix. The continued functions solve the horizontal equation on
a neighborhood of each point of the meridian. -/
theorem exists_meridian_continuation_of_nilpotent_residue
    {d : Type*} [Fintype d] [DecidableEq d] {B : ℂ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {R : ℝ≥0∞}
    (hB : DifferentiableOn ℂ B (Metric.eball 0 R))
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N) (hN : IsNilpotent N)
    {ρ : ℝ} (hρ : 0 < ρ) (hρR : ‖(ρ : ℂ)‖ₑ < R) :
    ∃ P : Matrix d d ℂ, IsUnit P ∧ ∀ a : d → ℂ,
      let γ : I → ℂ := fun t ↦ circleMap 0 ρ (2 * Real.pi * t)
      ∃ f : I → ℂ → d → ℂ, IsAnalyticContinuationAlong f γ univ ∧
        (∀ t, ∀ᶠ z in 𝓝 (γ t), HasDerivAt (f t) ((z⁻¹ • B z) *ᵥ f t z) z) ∧
        f 0 ρ = a ∧
        f 1 ρ = P *ᵥ (NormedSpace.exp ((2 * Real.pi * Complex.I) • B 0) *ᵥ (P⁻¹ *ᵥ a)) := by
  obtain ⟨ℓ, hpow⟩ := hN
  let k := 2 * ℓ - 1
  let C := analyticMatrixTaylorCoeff B
  have hR : 0 < R := lt_of_le_of_lt bot_le hρR
  have hseries : HasFPowerSeriesOnBall B (mkPiRingSeries ℂ C) 0 R :=
    hB.hasFPowerSeriesOnBall_eball hR
  have hC0 : C 0 = nilpotentIndicialMatrix r N := by
    simpa [C, nilpotentIndicialMatrix] using hB0
  have had : LieAlgebra.ad ℂ _ N ^ k = 0 :=
    matrixCommutatorEnd_pow_two_mul_sub_one_eq_zero hpow
  let P := nilpotentLogFundamentalMatrix C r N k (Complex.log (ρ : ℂ))
  have hP : IsUnit P := isUnit_nilpotentLogFundamentalMatrix hseries hC0 had
    (by rwa [Complex.exp_log (by exact_mod_cast hρ.ne')])
  refine ⟨P, hP, fun a ↦ ?_⟩
  obtain ⟨f, hf, hsol, h0, h1⟩ :=
    exists_nilpotent_regularSingular_meridian_continuation hseries hC0 had hρ hρR a
  refine ⟨f, hf, hsol, h0, ?_⟩
  simpa only [P, hB0, nilpotentLocalMonodromy, nilpotentIndicialMatrix] using h1

end
end TauCeti
