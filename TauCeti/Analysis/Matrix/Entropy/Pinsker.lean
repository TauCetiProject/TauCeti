/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Entropy.DataProcessing
import TauCeti.Analysis.Matrix.Entropy.Diagonal
import TauCeti.Analysis.Matrix.Entropy.Isometry
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# The quantum Pinsker inequality

This file proves the quantum Pinsker inequality: for density matrices `ρ` and `σ`, half the square
of the trace norm of `ρ - σ` is at most the relative entropy `D(ρ ‖ σ)`, with natural logarithms.

The trace norm of a Hermitian matrix `X` is `Tr |X|`, written `(cfc (fun x : ℝ ↦ |x|) X).trace.re`.
The proof passes to the diagonals of `ρ` and `σ` in an orthonormal eigenbasis of `ρ - σ` and applies
the classical Pinsker inequality to them.

## Main results

* `Matrix.PosSemidef.sq_traceNorm_le_two_mul_trace_mul_relativeEntropy`: for positive semidefinite
  `ρ` and `σ` of equal trace, `(Tr |ρ - σ|)² / 2 ≤ Tr ρ · D(ρ ‖ σ)`.
* `Matrix.PosSemidef.sq_traceNorm_le_two_mul_relativeEntropy`: the quantum Pinsker inequality
  `(Tr |ρ - σ|)² / 2 ≤ D(ρ ‖ σ)` for density matrices.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  Theorem 5.38 (p. 282), with logarithms to base `2`.
-/

public section

open MeasureTheory InformationTheory
open scoped ComplexOrder ENNReal

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The classical Pinsker inequality for diagonal matrices: if `p` and `q` are nonnegative with
equal sums, then `(∑ i, |p i - q i|)² / 2 ≤ (∑ i, p i) · D(diagonal p ‖ diagonal q)`. -/
private theorem sq_sum_abs_sub_le_mul_relativeEntropy_diagonal {p q : n → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hpq : ∑ i, p i = ∑ i, q i) :
    (((∑ i, |p i - q i|) ^ 2 / 2 : ℝ) : EReal) ≤ ((∑ i, p i : ℝ) : EReal) *
      relativeEntropy (diagonal fun i ↦ (p i : ℂ)) (diagonal fun i ↦ (q i : ℂ)) := by
  -- Read `p` and `q` as the point masses of finite measures.
  let _ : MeasurableSpace n := ⊤
  let μ (f : n → ℝ) : Measure n := Measure.count.withDensity fun i ↦ ENNReal.ofReal (f i)
  have (f : n → ℝ) : IsFiniteMeasure (μ f) := isFiniteMeasure_withDensity_ofReal .of_finite
  have hμ {f : n → ℝ} (hf : ∀ i, 0 ≤ f i) (i : n) : (μ f).real {i} = f i := by
    simp [μ, measureReal_def, withDensity_apply, hf i]
  have huniv {f : n → ℝ} (hf : ∀ i, 0 ≤ f i) : (μ f).real Set.univ = ∑ i, f i := by
    rw [← Finset.coe_univ, ← sum_measureReal_singleton]
    exact Finset.sum_congr rfl fun i _ ↦ hμ hf i
  have hmass : μ p Set.univ = μ q Set.univ := by
    rw [← measureReal_eq_measureReal_iff, huniv hp, huniv hq, hpq]
  have hD := (μ p).relativeEntropy_diagonal_measureReal (𝕜 := ℂ) (μ q)
  simp only [hμ hp, hμ hq, huniv hp, huniv hq, hpq, sub_self, EReal.coe_zero, add_zero,
    RCLike.ofReal_eq_complex_ofReal] at hD
  have hP := TauCeti.etvDist_sq_le_two_mul_mass_mul_klDiv hmass
  rw [← ofReal_tvDist, tvDist_eq_tsum_abs_singleton, tsum_fintype, mul_assoc] at hP
  simp only [hμ hp, hμ hq] at hP
  calc (((∑ i, |p i - q i|) ^ 2 / 2 : ℝ) : EReal)
      = (ENNReal.ofReal ((∑ i, |p i - q i|) ^ 2 / 2) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    _ ≤ ((μ p Set.univ * klDiv (μ p) (μ q) : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_le_coe_ennreal_iff, ENNReal.ofReal_div_of_pos two_pos,
          ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat]
        exact ENNReal.div_le_of_le_mul' hP
    _ = _ := by
        rw [EReal.coe_ennreal_mul, ← hD, ← huniv hp, measureReal_def,
          EReal.coe_ennreal_toReal (measure_ne_top _ _)]

/-- **The quantum Pinsker inequality for matrices of equal trace.** For positive semidefinite
complex matrices `ρ` and `σ` with `Tr ρ = Tr σ`, half the square of the trace norm of the Hermitian
matrix `ρ - σ`, written out as `Tr |ρ - σ|`, is at most `Tr ρ · D(ρ ‖ σ)`. -/
theorem PosSemidef.sq_traceNorm_le_two_mul_trace_mul_relativeEntropy {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (htr : ρ.trace = σ.trace) :
    (((cfc (fun x : ℝ ↦ |x|) (ρ - σ)).trace.re ^ 2 / 2 : ℝ) : EReal) ≤
      (ρ.trace.re : EReal) * relativeEntropy ρ σ := by
  have hH : (ρ - σ).IsHermitian := hρ.1.sub hσ.1
  let U : Matrix n n ℂ := hH.eigenvectorUnitary
  have hU : Uᴴᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose, ← star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self _
  -- `p τ` is the diagonal of `τ` in the eigenbasis of `ρ - σ`.
  let p (τ : Matrix n n ℂ) (i : n) : ℝ := ((Uᴴ * τ * U) i i).re
  have hp {τ : Matrix n n ℂ} (hτ : τ.PosSemidef) (i : n) : 0 ≤ p τ i :=
    (Complex.nonneg_iff.1 (hτ.conjTranspose_mul_mul_same U).diag_nonneg).1
  have hdiag {τ : Matrix n n ℂ} (hτ : τ.PosSemidef) :
      (Uᴴ * τ * U).diag = fun i ↦ (p τ i : ℂ) :=
    (hτ.conjTranspose_mul_mul_same U).1.coe_re_diag.symm
  have hsum (τ : Matrix n n ℂ) : ∑ i, p τ i = τ.trace.re := by
    rw [← trace_mul_mul_of_mul_eq_one hU τ, conjTranspose_conjTranspose]
    simp only [p, trace, diag_apply, Complex.re_sum]
  have hev (i : n) : hH.eigenvalues i = p ρ i - p σ i := by
    have h := congr_fun₂ hH.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary i i
    simpa [p, U, star_eq_conjTranspose, mul_sub, sub_mul] using (congrArg Complex.re h).symm
  have hT : (cfc (fun x : ℝ ↦ |x|) (ρ - σ)).trace.re = ∑ i, |p ρ i - p σ i| := by
    simp [hH.trace_cfc, hev]
  have hD : relativeEntropy (diagonal fun i ↦ (p ρ i : ℂ)) (diagonal fun i ↦ (p σ i : ℂ)) ≤
      relativeEntropy ρ σ := by
    rw [← hdiag hρ, ← hdiag hσ, ← relativeEntropy_mul_mul_conjTranspose hU ρ σ,
      conjTranspose_conjTranspose]
    exact (hρ.conjTranspose_mul_mul_same U).relativeEntropy_diagonal_diag_le
      (hσ.conjTranspose_mul_mul_same U)
  rw [hT, ← hsum ρ]
  exact (sq_sum_abs_sub_le_mul_relativeEntropy_diagonal (hp hρ) (hp hσ)
    (by rw [hsum, hsum, htr])).trans
      (mul_le_mul_of_nonneg_left hD (EReal.coe_nonneg.2 (Finset.sum_nonneg fun i _ ↦ hp hρ i)))

/-- **The quantum Pinsker inequality.** For density matrices `ρ` and `σ`, that is positive
semidefinite complex matrices of trace one, half the square of the trace norm of `ρ - σ` is at most
the relative entropy `D(ρ ‖ σ)`, with natural logarithms. The trace norm of the Hermitian matrix
`ρ - σ` is written out as `Tr |ρ - σ|`. -/
theorem PosSemidef.sq_traceNorm_le_two_mul_relativeEntropy {ρ σ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (hρ1 : ρ.trace = 1) (hσ1 : σ.trace = 1) :
    (((cfc (fun x : ℝ ↦ |x|) (ρ - σ)).trace.re ^ 2 / 2 : ℝ) : EReal) ≤ relativeEntropy ρ σ := by
  simpa [hρ1] using
    hρ.sq_traceNorm_le_two_mul_trace_mul_relativeEntropy hσ (hρ1.trans hσ1.symm)

end Matrix
