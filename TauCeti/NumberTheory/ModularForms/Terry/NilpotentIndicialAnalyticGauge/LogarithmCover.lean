/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.NilpotentIndicialAnalyticGauge.Construction
public import Mathlib.Analysis.Normed.Module.Connected

/-! # Logarithm-cover and cusp-coordinate nilpotent fundamental matrices -/

open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Operator Topology
open Filter Metric
attribute [-instance] instTopologicalSpaceMatrix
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
/-- Nilpotence forces trace zero, including the zero-dimensional regression. -/
theorem trace_eq_zero_of_pow_eq_zero {N : Matrix d d ℂ} {ℓ : ℕ} (hN : N ^ ℓ = 0) :
    N.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent (M := N) ⟨ℓ, hN⟩).eq_zero
/-- Explicit determinant directional derivative, without assuming invertibility. -/
def matrixDetDeriv (A V : Matrix d d ℂ) : ℂ :=
  ∑ σ : Equiv.Perm d, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
  ∑ i : d, (∏ j ∈ Finset.univ.erase i, A (σ j) j) * V (σ i) i
/-- The explicit derivative is the sum of determinants with one column varied. -/
theorem matrixDetDeriv_eq_sum_updateCol (A V : Matrix d d ℂ) :
    matrixDetDeriv A V = ∑ i : d, (A.updateCol i fun j ↦ V j i).det := by
  rw [matrixDetDeriv]; simp_rw [Matrix.det_apply']; rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro σ _; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; congr 1
  rw [← Finset.prod_erase_mul Finset.univ
    (fun j ↦ A.updateCol i (fun k ↦ V k i) (σ j) j) (Finset.mem_univ i)]
  rw [Matrix.updateCol_self]; congr 1; apply Finset.prod_congr rfl; intro j hj
  exact (Matrix.updateCol_ne (Finset.ne_of_mem_erase hj)).symm
/-- Jacobi's determinant derivative formula, valid without invertibility. -/
theorem matrixDetDeriv_eq_trace_adjugate_mul (A V : Matrix d d ℂ) :
    matrixDetDeriv A V = (A.adjugate * V).trace := by
  rw [matrixDetDeriv_eq_sum_updateCol]
  simp_rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
  rfl
/-- Determinant evolution under a left-right matrix differential equation. -/
theorem matrixDetDeriv_mul_sub_mul (A B C : Matrix d d ℂ) :
    matrixDetDeriv A (B * A - A * C) = A.det * (B.trace - C.trace) := by
  have hleft : (A.adjugate * (B * A)).trace = A.det * B.trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]
  have hright : (A.adjugate * (A * C)).trace = A.det * C.trace := by
    rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_smul, smul_eq_mul]
  rw [matrixDetDeriv_eq_trace_adjugate_mul, Matrix.mul_sub, Matrix.trace_sub, hleft, hright]; ring
/-- The determinant derivative, obtained directly from the finite Leibniz formula. -/
theorem hasDerivAt_matrix_det {H : ℂ → Matrix d d ℂ} {H' : Matrix d d ℂ} {z : ℂ}
    (hH : HasDerivAt H H' z) :
    HasDerivAt (fun q ↦ (H q).det) (matrixDetDeriv (H z) H') z := by
  have hentry (i j : d) : HasDerivAt (fun q ↦ H q i j) (H' i j) z := by
    let row : Matrix d d ℂ →L[ℂ] (d → ℂ) := ContinuousLinearMap.proj i
    let entry : (d → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj j
    change HasDerivAt ((entry.comp row) ∘ H) ((entry.comp row) H') z
    simpa [ContinuousLinearMap.comp_apply] using
      ((entry.comp row).hasFDerivAt.comp z hH.hasFDerivAt).hasDerivAt
  rw [show (fun q ↦ (H q).det) =
      (fun q ↦ ∑ σ : Equiv.Perm d, ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ∏ i : d, H q (σ i) i) by
    funext q
    exact Matrix.det_apply' (H q)]
  simpa [matrixDetDeriv, Finset.smul_sum, smul_eq_mul] using
    HasDerivAt.fun_sum (u := Finset.univ) fun σ _ ↦
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ ↦ hentry (σ i) i).const_mul
        (((Equiv.Perm.sign σ : ℤ) : ℂ))
/-- The determinant derivative at the regular singular point is `tr B₁`. -/
theorem hasDerivAt_det_nilpotentAnalyticGauge_zero {Bfun : ℂ → Matrix d d ℂ}
    {B : ℕ → Matrix d d ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hN : matrixCommutatorEnd N ^ k = 0) : HasDerivAt
      (fun z ↦ (nilpotentAnalyticGauge B N k z).det) (B 1).trace 0 := by
  have hH := hasFPowerSeriesOnBall_nilpotentAnalyticGauge (N := N) (k := k) hB
  have hdet := hasDerivAt_matrix_det
    ((hH.analyticAt_of_mem (mem_eball_self hB.r_pos)).differentiableAt.hasDerivAt)
  simpa [nilpotentAnalyticGauge_zero hB, deriv_nilpotentAnalyticGauge_zero hB,
    matrixDetDeriv_eq_trace_adjugate_mul, Matrix.adjugate_one, Matrix.one_mul,
    trace_nilpotentGaugeCoeff_one B N k hN] using hdet
/-- Determinant derivative after division by a nonzero Euler coordinate. -/
theorem hasDerivAt_det_of_smul_deriv_eq {H : ℂ → Matrix d d ℂ} {H' A B C : Matrix d d ℂ} {q : ℂ}
    (hH : HasDerivAt H H' q) (hA : H q = A) (hq : q ≠ 0)
    (heq : q • H' = B * A - A * C) :
    HasDerivAt (fun z ↦ (H z).det) (A.det * ((B.trace - C.trace) / q)) q := by
  have hH' : H' = q⁻¹ • (B * A - A * C) := by
    rw [← inv_smul_smul₀ hq H', heq]
  have hdet := hasDerivAt_matrix_det hH
  rw [hA, hH', matrixDetDeriv_eq_trace_adjugate_mul, Matrix.mul_smul, Matrix.trace_smul,
    ← matrixDetDeriv_eq_trace_adjugate_mul, matrixDetDeriv_mul_sub_mul] at hdet
  simpa [smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdet
/-- Determinant differential equation for the constructed analytic gauge. -/
theorem hasDerivAt_det_nilpotentAnalyticGauge {Bfun : ℂ → Matrix d d ℂ}
    {B : ℕ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N) (hN : matrixCommutatorEnd N ^ k = 0)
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
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N) (hN : matrixCommutatorEnd N ^ k = 0)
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
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N) (hN : matrixCommutatorEnd N ^ k = 0) :
    Set.EqOn (fun q ↦ (nilpotentAnalyticGauge B N k q).det) (nilpotentDetFormula B)
      (Metric.eball 0 R) := by
  let g := fun q ↦ (nilpotentAnalyticGauge B N k q).det
  let f := nilpotentDetFormula B
  have hratio {q : ℂ} (hq : q ∈ Metric.eball 0 R) :
      HasDerivAt (fun z ↦ g z / f z) 0 q := by
    have hg := hasDerivAt_det_nilpotentAnalyticGauge_deriv hB hB0 hN
      (mem_eball_zero_iff.mp hq)
    have hf := hasDerivAt_nilpotentDetFormula_deriv hB (mem_eball_zero_iff.mp hq)
    have hquot := hg.div hf (nilpotentDetFormula_ne_zero B q)
    convert hquot using 1
    ring
  have hdiff : DifferentiableOn ℂ (fun z ↦ g z / f z) (Metric.eball 0 R) :=
    fun q hq ↦ (hratio hq).differentiableAt.differentiableWithinAt
  have hzero : Set.EqOn (deriv fun z ↦ g z / f z) 0 (Metric.eball 0 R) :=
    fun q hq ↦ (hratio hq).deriv
  intro q hq
  have hc := Metric.isOpen_eball.is_const_of_deriv_eq_zero isPreconnected_eball
    hdiff hzero hq (mem_eball_self hB.r_pos)
  have hone : g q / f q = 1 := by
    simpa [g, f, nilpotentDetFormula, nilpotentDetExponent,
      nilpotentAnalyticGauge_zero hB] using hc
  exact (div_eq_one_iff_eq (nilpotentDetFormula_ne_zero B q)).mp hone
/-- The constructed gauge is invertible everywhere on the input disc. -/
theorem isUnit_nilpotentAnalyticGauge {Bfun : ℂ → Matrix d d ℂ}
    {B : ℕ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = r • (1 : Matrix d d ℂ) + N) (hN : matrixCommutatorEnd N ^ k = 0)
    {q : ℂ} (hq : ‖q‖ₑ < R) : IsUnit (nilpotentAnalyticGauge B N k q) := by
  have hdet := det_nilpotentAnalyticGauge_eq_nilpotentDetFormula hB hB0 hN
    (mem_eball_zero_iff.mpr hq)
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [show (nilpotentAnalyticGauge B N k q).det = nilpotentDetFormula B q from hdet]
  exact (nilpotentDetFormula_ne_zero B q).isUnit

/-- Determinant formula specialized directly to the Taylor coefficients of an analytic `Bfun`. -/
theorem det_analytic_nilpotentAnalyticGauge_eq_nilpotentDetFormula
    {Bfun : ℂ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ}
    {k : ℕ} {R : ℝ≥0∞}
    (hB : DifferentiableOn ℂ Bfun (Metric.eball 0 R)) (hR : 0 < R)
    (hB0 : Bfun 0 = r • (1 : Matrix d d ℂ) + N)
    (hN : matrixCommutatorEnd N ^ k = 0) :
    Set.EqOn
      (fun q ↦ (nilpotentAnalyticGauge (analyticMatrixTaylorCoeff Bfun) N k q).det)
      (nilpotentDetFormula (analyticMatrixTaylorCoeff Bfun)) (Metric.eball 0 R) := by
  exact det_nilpotentAnalyticGauge_eq_nilpotentDetFormula
    (hasFPowerSeriesOnBall_analyticMatrixTaylorCoeff hB hR) (by simpa using hB0) hN

/-- The gauge constructed directly from an analytic `Bfun` is invertible on its whole disc. -/
theorem isUnit_analytic_nilpotentAnalyticGauge
    {Bfun : ℂ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ}
    {k : ℕ} {R : ℝ≥0∞}
    (hB : DifferentiableOn ℂ Bfun (Metric.eball 0 R)) (hR : 0 < R)
    (hB0 : Bfun 0 = r • (1 : Matrix d d ℂ) + N)
    (hN : matrixCommutatorEnd N ^ k = 0)
    {q : ℂ} (hq : ‖q‖ₑ < R) :
    IsUnit (nilpotentAnalyticGauge (analyticMatrixTaylorCoeff Bfun) N k q) := by
  exact isUnit_nilpotentAnalyticGauge
    (hasFPowerSeriesOnBall_analyticMatrixTaylorCoeff hB hR) (by simpa using hB0) hN hq

end Determinant
section LogarithmCover
variable {d : Type*} [Fintype d] [DecidableEq d]
section OperatorNorm
open scoped Matrix.Norms.Operator
/-- The constant indicial matrix `r I + N`. -/
def nilpotentIndicialMatrix (r : ℂ) (N : Matrix d d ℂ) : Matrix d d ℂ := r • 1 + N
/-- The exponential of a nilpotent matrix is the exact finite logarithmic polynomial. -/
theorem exp_smul_eq_sum_range_of_pow_eq_zero
    (N : Matrix d d ℂ) (z : ℂ) (hN : N ^ ℓ = 0) :
    NormedSpace.exp (z • N) =
      ∑ j ∈ Finset.range ℓ, (((j.factorial : ℂ)⁻¹ * z ^ j) • N ^ j) := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  change (∑' n : ℕ, ((n.factorial : ℂ)⁻¹ • (z • N) ^ n)) = _
  rw [tsum_eq_sum (s := Finset.range ℓ) (fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    rw [smul_pow, pow_eq_zero_of_le hn hN, smul_zero, smul_zero])]
  apply Finset.sum_congr rfl; intro j _hj; rw [smul_pow, smul_smul]
/-- The indicial exponential splits into its scalar and finite nilpotent factors. -/
theorem exp_smul_nilpotentIndicialMatrix_eq
    (r z : ℂ) (N : Matrix d d ℂ) (hN : N ^ ℓ = 0) :
    NormedSpace.exp (z • nilpotentIndicialMatrix r N) =
      Complex.exp (z * r) •
        ∑ j ∈ Finset.range ℓ, (((j.factorial : ℂ)⁻¹ * z ^ j) • N ^ j) := by
  have hcomm : Commute
      ((z * r) • (1 : Matrix d d ℂ)) (z • N) := by
    exact (Commute.one_left (z • N)).smul_left (z * r)
  have hscalar :
      NormedSpace.exp ((z * r) • (1 : Matrix d d ℂ)) =
        Complex.exp (z * r) • (1 : Matrix d d ℂ) := by
    have hmap := NormedSpace.map_exp (algebraMap ℂ (Matrix d d ℂ))
      (continuous_algebraMap ℂ (Matrix d d ℂ)) (z * r)
    simpa [Algebra.algebraMap_eq_smul_one, ← Complex.exp_eq_exp_ℂ] using hmap.symm
  rw [nilpotentIndicialMatrix, smul_add, smul_smul]
  calc
    NormedSpace.exp ((z * r) • (1 : Matrix d d ℂ) + z • N) =
        NormedSpace.exp ((z * r) • (1 : Matrix d d ℂ)) * NormedSpace.exp (z • N) :=
      NormedSpace.exp_add_of_commute hcomm
    _ = _ := by rw [hscalar, exp_smul_eq_sum_range_of_pow_eq_zero N z hN]; simp
/-- The last permitted nonzero nilpotent power has a nonzero polynomial coefficient. -/
theorem nilpotentLogPolynomial_top_coeff_ne_zero
    (N : Matrix d d ℂ) (hℓ : 0 < ℓ) (hN : N ^ (ℓ - 1) ≠ 0) :
    ℓ - 1 ∈ Finset.range ℓ ∧
      ((ℓ - 1 : ℕ).factorial : ℂ)⁻¹ • N ^ (ℓ - 1) ≠ 0 := by
  exact ⟨by simp [hℓ], smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero _))) hN⟩
/-- The exact local monodromy determined by the indicial matrix. -/
noncomputable def nilpotentLocalMonodromy (r : ℂ) (N : Matrix d d ℂ) : Matrix d d ℂ :=
  NormedSpace.exp ((2 * Real.pi * Complex.I) • nilpotentIndicialMatrix r N)
/-- Matrix exponentials are units for the ordinary matrix monoid as well as the normed-ring
structure used to construct the exponential. -/
theorem isUnit_matrixExp (A : Matrix d d ℂ) : IsUnit (NormedSpace.exp A) := by
  rcases NormedSpace.isUnit_exp A with ⟨u, hu⟩
  let v : Units (Matrix d d ℂ) :=
    { val := u.val
      inv := u.inv
      val_inv := u.val_inv
      inv_val := u.inv_val }
  exact ⟨v, hu⟩
/-- Local monodromy is automatically invertible; this uses no hypothesis on the nilpotent part. -/
theorem isUnit_nilpotentLocalMonodromy (r : ℂ) (N : Matrix d d ℂ) :
    IsUnit (nilpotentLocalMonodromy r N) := by
  exact isUnit_matrixExp ((2 * Real.pi * Complex.I) • nilpotentIndicialMatrix r N)
/-- Logarithm-cover coordinate attached to a strict cusp width. -/
noncomputable def cuspLogCoordinate (w : ℝ) (τ : ℂ) : ℂ := ((2 * Real.pi * Complex.I) / w) * τ
/-- The corresponding cusp parameter. -/
noncomputable def cuspParameter (w : ℝ) (τ : ℂ) : ℂ := Complex.exp (cuspLogCoordinate w τ)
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
    (hN : matrixCommutatorEnd N ^ k = 0)
    {z : ℂ} (hz : ‖Complex.exp z‖ₑ < R) :
    IsUnit (nilpotentLogFundamentalMatrix B r N k z) :=
  (isUnit_nilpotentAnalyticGauge hB
    (by simpa [nilpotentIndicialMatrix] using hB0) hN hz).mul (isUnit_matrixExp _)
/-- Full logarithmic polynomial expansion of the constructed fundamental matrix. -/
theorem nilpotentLogFundamentalMatrix_eq_sum_range
    (B : ℕ → Matrix d d ℂ) (r : ℂ) (N : Matrix d d ℂ) (k ℓ : ℕ)
    (hN : N ^ ℓ = 0) (z : ℂ) :
    nilpotentLogFundamentalMatrix B r N k z =
      Complex.exp (z * r) •
        (nilpotentAnalyticGauge B N k (Complex.exp z) *
          ∑ j ∈ Finset.range ℓ, (((j.factorial : ℂ)⁻¹ * z ^ j) • N ^ j)) := by
  rw [nilpotentLogFundamentalMatrix,
    exp_smul_nilpotentIndicialMatrix_eq r z N hN]; simp
/-- The logarithm-cover solution has an explicit exponential times polynomial norm bound. -/
theorem norm_nilpotentLogFundamentalMatrix_le
    (B : ℕ → Matrix d d ℂ) (r : ℂ) (N : Matrix d d ℂ) (k ℓ : ℕ)
    (hN : N ^ ℓ = 0) (z : ℂ) :
    ‖nilpotentLogFundamentalMatrix B r N k z‖ ≤
      ‖Complex.exp (z * r)‖ *
        (‖nilpotentAnalyticGauge B N k (Complex.exp z)‖ *
          ∑ j ∈ Finset.range ℓ, ‖((j.factorial : ℂ)⁻¹)‖ * ‖z‖ ^ j * ‖N ^ j‖) := by
  rw [nilpotentLogFundamentalMatrix_eq_sum_range B r N k ℓ hN, norm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc
    ‖nilpotentAnalyticGauge B N k (Complex.exp z) *
        ∑ j ∈ Finset.range ℓ, (((j.factorial : ℂ)⁻¹ * z ^ j) • N ^ j)‖
        ≤ ‖nilpotentAnalyticGauge B N k (Complex.exp z)‖ *
          ‖∑ j ∈ Finset.range ℓ, (((j.factorial : ℂ)⁻¹ * z ^ j) • N ^ j)‖ := norm_mul_le _ _
    _ ≤ ‖nilpotentAnalyticGauge B N k (Complex.exp z)‖ *
        ∑ j ∈ Finset.range ℓ, ‖((j.factorial : ℂ)⁻¹)‖ * ‖z‖ ^ j * ‖N ^ j‖ := by
      gcongr
      refine (norm_sum_le _ _).trans ?_
      apply Finset.sum_le_sum
      intro j _hj
      simp [norm_smul, norm_pow, mul_assoc]
/-- The growth bound has an explicit exponential factor and a polynomial of degree below `ℓ`.
On every fixed period strip, the remaining gauge factor is the constructed holomorphic one. -/
theorem norm_nilpotentLogFundamentalMatrix_le_exp_re
    (B : ℕ → Matrix d d ℂ) (r : ℂ) (N : Matrix d d ℂ) (k ℓ : ℕ)
    (hN : N ^ ℓ = 0) (z : ℂ) :
    ‖nilpotentLogFundamentalMatrix B r N k z‖ ≤
      Real.exp (z * r).re *
        (‖nilpotentAnalyticGauge B N k (Complex.exp z)‖ *
          ∑ j ∈ Finset.range ℓ, ‖((j.factorial : ℂ)⁻¹)‖ * ‖z‖ ^ j * ‖N ^ j‖) := by
  simpa [Complex.norm_exp] using norm_nilpotentLogFundamentalMatrix_le B r N k ℓ hN z

/-- On each fixed horizontal period strip, a left-half-plane cutoff removes the holomorphic
gauge factor and leaves an explicit exponential times polynomial bound. -/
theorem exists_cutoff_norm_nilpotentLogFundamentalMatrix_le_on_strip
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k ℓ : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hN : N ^ ℓ = 0) (T : ℝ) :
    ∃ a : ℝ, ∀ z : ℂ, z.re < a → |z.im| ≤ T →
      ‖nilpotentLogFundamentalMatrix B r N k z‖ ≤
        Real.exp (z * r).re *
          ((‖(1 : Matrix d d ℂ)‖ + 1) *
            ∑ j ∈ Finset.range ℓ,
              ‖((j.factorial : ℂ)⁻¹)‖ * (|z.re| + T) ^ j * ‖N ^ j‖) := by
  obtain ⟨a, ha⟩ := exists_log_cutoff_norm_nilpotentAnalyticGauge_lt
    (N := N) (k := k) hB
  refine ⟨a, fun z hz him ↦ ?_⟩
  calc
    ‖nilpotentLogFundamentalMatrix B r N k z‖ ≤
        Real.exp (z * r).re *
          (‖nilpotentAnalyticGauge B N k (Complex.exp z)‖ *
            ∑ j ∈ Finset.range ℓ,
              ‖((j.factorial : ℂ)⁻¹)‖ * ‖z‖ ^ j * ‖N ^ j‖) :=
      norm_nilpotentLogFundamentalMatrix_le_exp_re B r N k ℓ hN z
    _ ≤ Real.exp (z * r).re *
        ((‖(1 : Matrix d d ℂ)‖ + 1) *
          ∑ j ∈ Finset.range ℓ,
            ‖((j.factorial : ℂ)⁻¹)‖ * (|z.re| + T) ^ j * ‖N ^ j‖) := by
      gcongr
      · exact (ha z hz).le
      · exact (Complex.norm_le_abs_re_add_abs_im z).trans (by
          simpa [add_comm] using add_le_add_left him |z.re|)

/-- Fixed-strip cusp growth specialized directly to an analytic coefficient function. -/
theorem exists_cutoff_norm_analytic_nilpotentLogFundamentalMatrix_le_on_strip
    {Bfun : ℂ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ}
    {k ℓ : ℕ} {R : ℝ≥0∞}
    (hB : DifferentiableOn ℂ Bfun (Metric.eball 0 R)) (hR : 0 < R)
    (hN : N ^ ℓ = 0) (T : ℝ) :
    ∃ a : ℝ, ∀ z : ℂ, z.re < a → |z.im| ≤ T →
      ‖nilpotentLogFundamentalMatrix (analyticMatrixTaylorCoeff Bfun) r N k z‖ ≤
        Real.exp (z * r).re *
          ((‖(1 : Matrix d d ℂ)‖ + 1) *
            ∑ j ∈ Finset.range ℓ,
              ‖((j.factorial : ℂ)⁻¹)‖ * (|z.re| + T) ^ j * ‖N ^ j‖) := by
  exact exists_cutoff_norm_nilpotentLogFundamentalMatrix_le_on_strip
    (hasFPowerSeriesOnBall_analyticMatrixTaylorCoeff hB hR) hN T

/-- After multiplication by the constructed gauge, the top logarithmic coefficient stays nonzero. -/
theorem nilpotentLogFundamentalMatrix_maximal_log_degree
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k ℓ : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hcomm : matrixCommutatorEnd N ^ k = 0)
    (hℓ : 0 < ℓ) (hN : N ^ ℓ = 0) (htop : N ^ (ℓ - 1) ≠ 0)
    {z : ℂ} (hz : ‖Complex.exp z‖ₑ < R) :
    ℓ - 1 ∈ Finset.range ℓ ∧
      (∀ j, ℓ ≤ j →
        (j.factorial : ℂ)⁻¹ •
          (nilpotentAnalyticGauge B N k (Complex.exp z) * N ^ j) = 0) ∧
      ((ℓ - 1).factorial : ℂ)⁻¹ •
        (nilpotentAnalyticGauge B N k (Complex.exp z) * N ^ (ℓ - 1)) ≠ 0 := by
  refine ⟨by simp [hℓ], fun j hj ↦ by simp [pow_eq_zero_of_le hj hN], ?_⟩
  have hH := isUnit_nilpotentAnalyticGauge hB
    (by simpa [nilpotentIndicialMatrix] using hB0) hcomm hz
  apply smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  intro hzero
  apply htop
  apply hH.mul_left_cancel
  simpa using hzero
/-- The pulled-back coefficient matrix acts analytically by left multiplication. -/
theorem analyticAt_matrixLeftMulCLM_comp_exp
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    {z : ℂ} (hz : ‖Complex.exp z‖ₑ < R) :
    AnalyticAt ℂ (fun u ↦ matrixLeftMulCLM (Bfun (Complex.exp u))) z := by
  have hexp : AnalyticAt ℂ (fun u : ℂ ↦ Complex.exp u) z := by
    simpa [← Complex.exp_eq_exp_ℂ] using (NormedSpace.exp_analytic z)
  have hcomp := (hB.analyticAt_of_mem (mem_eball_zero_iff.mpr hz)).comp hexp
  simpa [Function.comp_def] using (matrixLeftMulCLMCLM.analyticAt _).comp hcomp
omit [DecidableEq d] in
/-- The pulled-back coefficient matrix acts analytically on column vectors. -/
theorem analyticAt_matrixMulVecCLM_comp_exp
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    {z : ℂ} (hz : ‖Complex.exp z‖ₑ < R) :
    AnalyticAt ℂ (fun u ↦ matrixMulVecCLM (Bfun (Complex.exp u))) z := by
  classical
  have hexp : AnalyticAt ℂ (fun u : ℂ ↦ Complex.exp u) z := by
    simpa [← Complex.exp_eq_exp_ℂ] using (NormedSpace.exp_analytic z)
  have hcomp := (hB.analyticAt_of_mem (mem_eball_zero_iff.mpr hz)).comp hexp
  simpa [Function.comp_def] using (matrixMulVecCLMCLM.analyticAt _).comp hcomp
/-- The logarithm-cover fundamental matrix solves the pulled-back regular system. -/
theorem hasDerivAt_nilpotentLogFundamentalMatrix
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hN : matrixCommutatorEnd N ^ k = 0)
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

/-- The logarithm-cover equation specialized directly to an analytic coefficient function. -/
theorem hasDerivAt_analytic_nilpotentLogFundamentalMatrix
    {Bfun : ℂ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ}
    {k : ℕ} {R : ℝ≥0∞}
    (hB : DifferentiableOn ℂ Bfun (Metric.eball 0 R)) (hR : 0 < R)
    (hB0 : Bfun 0 = nilpotentIndicialMatrix r N)
    (hN : matrixCommutatorEnd N ^ k = 0)
    {z : ℂ} (hz : ‖Complex.exp z‖ₑ < R) :
    HasDerivAt
      (nilpotentLogFundamentalMatrix (analyticMatrixTaylorCoeff Bfun) r N k)
      (Bfun (Complex.exp z) *
        nilpotentLogFundamentalMatrix (analyticMatrixTaylorCoeff Bfun) r N k z) z := by
  exact hasDerivAt_nilpotentLogFundamentalMatrix
    (hasFPowerSeriesOnBall_analyticMatrixTaylorCoeff hB hR)
    (by simpa using hB0) hN hz

/-- Every column of the fundamental matrix solves the pulled-back vector system. -/
theorem hasDerivAt_nilpotentLogFundamentalVec
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hN : matrixCommutatorEnd N ^ k = 0) (c : d → ℂ)
    {z : ℂ} (hz : ‖Complex.exp z‖ₑ < R) :
    HasDerivAt (fun u ↦ nilpotentLogFundamentalMatrix B r N k u *ᵥ c)
      (Bfun (Complex.exp z) *ᵥ (nilpotentLogFundamentalMatrix B r N k z *ᵥ c)) z := by
  let L := matrixMulVecCLMCLM.flip c
  have hY := hasDerivAt_nilpotentLogFundamentalMatrix hB hB0 hN hz
  have hcomp := (L.hasFDerivAt.comp z hY.hasFDerivAt).hasDerivAt
  change HasDerivAt (L ∘ nilpotentLogFundamentalMatrix B r N k)
    (Bfun (Complex.exp z) *ᵥ (nilpotentLogFundamentalMatrix B r N k z *ᵥ c)) z
  simpa [L, Matrix.mulVec_mulVec, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply] using hcomp
/-- A solution agreeing once with a constant right multiple of the fundamental matrix agrees on
the whole connected logarithm-cover domain. -/
theorem eqOn_nilpotentLogFundamentalMatrix_mul_const
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hN : matrixCommutatorEnd N ^ k = 0)
    {U : Set ℂ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hdom : ∀ z ∈ U, ‖Complex.exp z‖ₑ < R)
    {X : ℂ → Matrix d d ℂ}
    (hXode : ∀ z ∈ U, HasDerivAt X (Bfun (Complex.exp z) * X z) z)
    {C : Matrix d d ℂ}
    (hX₀ : X z₀ = nilpotentLogFundamentalMatrix B r N k z₀ * C) :
    Set.EqOn X (fun z ↦ nilpotentLogFundamentalMatrix B r N k z * C) U := by
  let A := fun z ↦ matrixLeftMulCLM (Bfun (Complex.exp z))
  let Y := nilpotentLogFundamentalMatrix B r N k
  have hYode : ∀ z ∈ U, HasDerivAt (fun u ↦ Y u * C) (A z (Y z * C)) z := by
    intro z hz
    simpa [A, Y, Matrix.mul_assoc] using
      (hasDerivAt_nilpotentLogFundamentalMatrix hB hB0 hN (hdom z hz)).mul_const C
  have hnhds : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
  apply eqOn_of_hasDerivAt_clm_apply_add (A := A)
    (b := fun _ : ℂ ↦ (0 : Matrix d d ℂ)) hU hUconn hz₀
    (by simpa [A] using analyticAt_matrixLeftMulCLM_comp_exp hB (hdom z₀ hz₀))
    (fun z hz ↦ (hXode z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hYode z hz).differentiableAt.differentiableWithinAt)
  · filter_upwards [hnhds] with z hz
    simpa [A] using hXode z hz
  · filter_upwards [hnhds] with z hz
    simpa using hYode z hz
  · simpa [Y] using hX₀
/-- Every holomorphic matrix solution on a connected logarithm-cover domain is a unique constant
right multiple of the constructed fundamental matrix. -/
theorem existsUnique_eqOn_nilpotentLogFundamentalMatrix_mul_const
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hN : matrixCommutatorEnd N ^ k = 0)
    {U : Set ℂ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hdom : ∀ z ∈ U, ‖Complex.exp z‖ₑ < R)
    {X : ℂ → Matrix d d ℂ}
    (hXode : ∀ z ∈ U, HasDerivAt X (Bfun (Complex.exp z) * X z) z) :
    ∃! C : Matrix d d ℂ,
      Set.EqOn X (fun z ↦ nilpotentLogFundamentalMatrix B r N k z * C) U := by
  let Y := nilpotentLogFundamentalMatrix B r N k
  have hYunit := isUnit_nilpotentLogFundamentalMatrix hB hB0 hN (hdom z₀ hz₀)
  have hYdet : IsUnit (Y z₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hYunit
  let C := (Y z₀)⁻¹ * X z₀
  have hX₀ : X z₀ = Y z₀ * C := by
    change X z₀ = Y z₀ * ((Y z₀)⁻¹ * X z₀)
    rw [Matrix.mul_nonsing_inv_cancel_left (Y z₀) (X z₀) hYdet]
  refine ⟨C, eqOn_nilpotentLogFundamentalMatrix_mul_const hB hB0 hN hU hUconn hz₀ hdom
    hXode hX₀, fun D hD ↦ ?_⟩
  apply hYunit.mul_left_cancel
  exact (hD hz₀).symm.trans hX₀
/-- Every vector solution on a connected logarithm-cover domain is a unique constant column of the
constructed fundamental matrix. -/
theorem existsUnique_eqOn_nilpotentLogFundamentalMatrix_mulVec
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hN : matrixCommutatorEnd N ^ k = 0)
    {U : Set ℂ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hdom : ∀ z ∈ U, ‖Complex.exp z‖ₑ < R)
    {v : ℂ → d → ℂ}
    (hv : ∀ z ∈ U, HasDerivAt v (Bfun (Complex.exp z) *ᵥ v z) z) :
    ∃! c : d → ℂ,
      Set.EqOn v (fun z ↦ nilpotentLogFundamentalMatrix B r N k z *ᵥ c) U := by
  let A := fun z ↦ matrixMulVecCLM (Bfun (Complex.exp z))
  let Y := nilpotentLogFundamentalMatrix B r N k
  have hYunit := isUnit_nilpotentLogFundamentalMatrix hB hB0 hN (hdom z₀ hz₀)
  have hYdet : IsUnit (Y z₀).det := (Matrix.isUnit_iff_isUnit_det _).mp hYunit
  let c := (Y z₀)⁻¹ *ᵥ v z₀
  have hv₀ : v z₀ = Y z₀ *ᵥ c := by
    change v z₀ = Y z₀ *ᵥ ((Y z₀)⁻¹ *ᵥ v z₀)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (Y z₀) hYdet, Matrix.one_mulVec]
  have hfund : Set.EqOn v (fun z ↦ Y z *ᵥ c) U := by
    have hnhds : U ∈ 𝓝 z₀ := hU.mem_nhds hz₀
    apply eqOn_of_hasDerivAt_clm_apply_add (A := A)
      (b := fun _ : ℂ ↦ (0 : d → ℂ)) hU hUconn hz₀
      (by simpa [A] using analyticAt_matrixMulVecCLM_comp_exp hB (hdom z₀ hz₀))
      (fun z hz ↦ (hv z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hasDerivAt_nilpotentLogFundamentalVec hB hB0 hN c (hdom z hz))
        |>.differentiableAt.differentiableWithinAt)
    · filter_upwards [hnhds] with z hz
      simpa [A] using hv z hz
    · filter_upwards [hnhds] with z hz
      simpa [A, Y] using hasDerivAt_nilpotentLogFundamentalVec hB hB0 hN c (hdom z hz)
    · simpa [Y] using hv₀
  refine ⟨c, by simpa [Y] using hfund, fun e he ↦ ?_⟩
  apply Matrix.mulVec_injective_iff_isUnit.mpr hYunit
  exact (he hz₀).symm.trans hv₀

/-- Every vector solution for an analytic `Bfun` has unique coordinates in the directly
constructed logarithm-cover fundamental matrix. -/
theorem existsUnique_eqOn_analytic_nilpotentLogFundamentalMatrix_mulVec
    {Bfun : ℂ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ}
    {k : ℕ} {R : ℝ≥0∞}
    (hB : DifferentiableOn ℂ Bfun (Metric.eball 0 R)) (hR : 0 < R)
    (hB0 : Bfun 0 = nilpotentIndicialMatrix r N)
    (hN : matrixCommutatorEnd N ^ k = 0)
    {U : Set ℂ} (hU : IsOpen U) (hUconn : IsPreconnected U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hdom : ∀ z ∈ U, ‖Complex.exp z‖ₑ < R)
    {v : ℂ → d → ℂ}
    (hv : ∀ z ∈ U, HasDerivAt v (Bfun (Complex.exp z) *ᵥ v z) z) :
    ∃! c : d → ℂ,
      Set.EqOn v (fun z ↦
        nilpotentLogFundamentalMatrix (analyticMatrixTaylorCoeff Bfun) r N k z *ᵥ c) U := by
  exact existsUnique_eqOn_nilpotentLogFundamentalMatrix_mulVec
    (hasFPowerSeriesOnBall_analyticMatrixTaylorCoeff hB hR)
    (by simpa using hB0) hN hU hUconn hz₀ hdom hv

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
/-- The same constructed fundamental matrix in a cusp coordinate of strict width `w`. -/
noncomputable def nilpotentCuspFundamentalMatrix
    (B : ℕ → Matrix d d ℂ) (r : ℂ) (N : Matrix d d ℂ) (k : ℕ)
    (w : ℝ) (τ : ℂ) : Matrix d d ℂ :=
  nilpotentLogFundamentalMatrix B r N k (cuspLogCoordinate w τ)
/-- The cusp-coordinate derivative equation has exact factor `2πi / w`. -/
theorem hasDerivAt_nilpotentCuspFundamentalMatrix
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hN : matrixCommutatorEnd N ^ k = 0)
    {w : ℝ} {τ : ℂ} (hτ : ‖cuspParameter w τ‖ₑ < R) :
    HasDerivAt (nilpotentCuspFundamentalMatrix B r N k w)
      (((2 * Real.pi * Complex.I) / w) •
        (Bfun (cuspParameter w τ) * nilpotentCuspFundamentalMatrix B r N k w τ)) τ := by
  have hlog := hasDerivAt_nilpotentLogFundamentalMatrix hB hB0 hN
    (z := cuspLogCoordinate w τ) (by simpa [cuspParameter] using hτ)
  have hcoord : HasDerivAt (cuspLogCoordinate w) ((2 * Real.pi * Complex.I) / w) τ := by
    change HasDerivAt (fun y : ℂ ↦ ((2 * Real.pi * Complex.I) / w) * y)
      ((2 * Real.pi * Complex.I) / w) τ
    exact hasDerivAt_const_mul (x := τ) ((2 * Real.pi * Complex.I) / w)
  have hcomp := hlog.hasFDerivAt.comp τ hcoord.hasFDerivAt
  change HasDerivAt
    (nilpotentLogFundamentalMatrix B r N k ∘ cuspLogCoordinate w)
    (((2 * Real.pi * Complex.I) / w) •
      (Bfun (cuspParameter w τ) * nilpotentCuspFundamentalMatrix B r N k w τ)) τ
  simpa [nilpotentCuspFundamentalMatrix, cuspParameter, cuspLogCoordinate,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply] using
    hcomp.hasDerivAt
/-- The normalized cusp derivative carries exactly the factor `1 / w`. -/
theorem inv_two_pi_I_smul_deriv_nilpotentCuspFundamentalMatrix
    {Bfun : ℂ → Matrix d d ℂ} {B : ℕ → Matrix d d ℂ}
    {r : ℂ} {N : Matrix d d ℂ} {k : ℕ} {R : ℝ≥0∞}
    (hB : HasFPowerSeriesOnBall Bfun (mkPiRingSeries ℂ B) 0 R)
    (hB0 : B 0 = nilpotentIndicialMatrix r N)
    (hN : matrixCommutatorEnd N ^ k = 0)
    {w : ℝ} {τ : ℂ} (hτ : ‖cuspParameter w τ‖ₑ < R) :
    (2 * Real.pi * Complex.I)⁻¹ • deriv (nilpotentCuspFundamentalMatrix B r N k w) τ =
      (w : ℂ)⁻¹ •
        (Bfun (cuspParameter w τ) * nilpotentCuspFundamentalMatrix B r N k w τ) := by
  rw [(hasDerivAt_nilpotentCuspFundamentalMatrix hB hB0 hN hτ).deriv, smul_smul]
  by_cases hw0 : w = 0
  · simp [hw0]
  · congr 1
    have hw0' : (w : ℂ) ≠ 0 := by exact_mod_cast hw0
    field_simp [Complex.two_pi_I_ne_zero, hw0']

/-- The exact normalized cusp derivative for a directly supplied analytic coefficient matrix. -/
theorem inv_two_pi_I_smul_deriv_analytic_nilpotentCuspFundamentalMatrix
    {Bfun : ℂ → Matrix d d ℂ} {r : ℂ} {N : Matrix d d ℂ}
    {k : ℕ} {R : ℝ≥0∞}
    (hB : DifferentiableOn ℂ Bfun (Metric.eball 0 R)) (hR : 0 < R)
    (hB0 : Bfun 0 = nilpotentIndicialMatrix r N)
    (hN : matrixCommutatorEnd N ^ k = 0)
    {w : ℝ} {τ : ℂ} (hτ : ‖cuspParameter w τ‖ₑ < R) :
    (2 * Real.pi * Complex.I)⁻¹ • deriv
        (nilpotentCuspFundamentalMatrix
          (analyticMatrixTaylorCoeff Bfun) r N k w) τ =
      (w : ℂ)⁻¹ •
        (Bfun (cuspParameter w τ) *
          nilpotentCuspFundamentalMatrix
            (analyticMatrixTaylorCoeff Bfun) r N k w τ) := by
  exact inv_two_pi_I_smul_deriv_nilpotentCuspFundamentalMatrix
    (hasFPowerSeriesOnBall_analyticMatrixTaylorCoeff hB hR)
    (by simpa using hB0) hN hτ

end LogarithmCover
end
end TauCeti
