/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Length
public import TauCeti.Analysis.Normed.Module.GaussianSum.Matrix.Complex
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Gaussian extremality for complex matrix synthesis

Let `S` be a rectangular complex matrix and let `Sx` denote its row combinations of a tuple
of vectors. An upper scalar bound `‖Sa‖₂ ≤ A ‖a‖₂` gives
`‖Sx‖₂ ≤ C A G₂(x)` in a space of circular Gaussian cotype two with constant `C`.
A lower scalar bound `B ‖a‖₂ ≤ ‖Sa‖₂` gives
`B G₂(x) ≤ T ‖Sx‖₂` in a space of circular Gaussian type two with constant `T`.
The two estimates use their respective scalar bound separately. A type or cotype bound
at the number of rows suffices; a uniform bound supplies this through
`TauCeti.TypeCotype.typeAt_le_tau` or `TauCeti.TypeCotype.cotypeAt_le_cot`.

These are the finite matrix estimates for scalar synthesis. On a common disjoint partition,
the matrix entries are the scalar function values multiplied by square roots of cell masses.
Thus its vector row norm is the Bochner second moment of the synthesized simple function.
The Gaussian law is normalized by `E |g|² = 1`. Empty index types, zero bounds and incomplete
complex normed spaces are allowed.

The upper estimate uses `Matrix.eLpNorm_complexGaussianSum_le`; the lower estimate uses
`TauCeti.eLpNorm_complexGaussianSum_le_of_weakTwo_le` on the scalar evaluations of the rows.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Propositions 7.1.20–7.1.21, pp. 69–71.
-/

public section

open MeasureTheory MeasureTheory.Measure TauCeti.TypeCotype TauCeti.Probability
open scoped ENNReal NNReal Matrix.Norms.L2Operator

namespace Matrix

variable {ι κ E : Type*} [Fintype ι] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- An upper scalar synthesis bound gives the vector synthesis bound with the circular
Gaussian cotype-two constant. Only the upper scalar bound is needed. -/
theorem ofReal_norm_toLp_sum_smul_le_mul_lawNorm (S : Matrix ι κ ℂ) (x : κ → E)
    {A C : ℝ≥0} (hC : cotypeAt E properComplexGaussianScalar 2 2 (Fintype.card ι) ≤ C)
    (hS : ∀ a : EuclideanSpace ℂ κ, ‖WithLp.toLp 2 (S *ᵥ WithLp.ofLp a)‖ ≤ A * ‖a‖) :
    ENNReal.ofReal ‖WithLp.toLp 2 (fun i ↦ ∑ j, S i j • x j)‖ ≤
      C * A * lawNorm properComplexGaussianScalar 2 x := by
  classical
  have hnorm : ‖S‖ ≤ A := S.l2_opNorm_le_of_forall_norm_mulVec_le A.coe_nonneg hS
  have hmem := memLp_id_properComplexGaussianScalar 2 (by simp)
  have hrows := (hmem.cotypeAt_card_le_iff (by simp : (C : ℝ≥0∞) ≠ ∞)).1
    hC (fun i ↦ ∑ j, S i j • x j)
  have hgauss := S.eLpNorm_complexGaussianSum_le x (p := 2) (by simp)
  rw [← lawNorm_def, ← lawNorm_def] at hgauss
  calc
    _ ≤ C * lawNorm properComplexGaussianScalar 2
        (fun i ↦ ∑ j, S i j • x j) := hrows
    _ ≤ C * (ENNReal.ofReal ‖S‖ * lawNorm
        properComplexGaussianScalar 2 x) := by gcongr
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      exact ENNReal.ofReal_le_coe.mpr hnorm

/-- A lower scalar synthesis bound gives the reverse vector synthesis bound with the circular
Gaussian type-two constant. No upper scalar bound or injectivity hypothesis is needed. -/
theorem mul_lawNorm_le_mul_ofReal_norm_toLp_sum_smul (S : Matrix ι κ ℂ) (x : κ → E)
    {B T : ℝ≥0} (hT : typeAt E properComplexGaussianScalar 2 2 (Fintype.card ι) ≤ T)
    (hS : ∀ a : EuclideanSpace ℂ κ, B * ‖a‖ ≤ ‖WithLp.toLp 2 (S *ᵥ WithLp.ofLp a)‖) :
    B * lawNorm properComplexGaussianScalar 2 x ≤
      T * ENNReal.ofReal ‖WithLp.toLp 2 (fun i ↦ ∑ j, S i j • x j)‖ := by
  have hcov (f : StrongDual ℂ E) :
      ∑ j, ‖f ((B : ℂ) • x j)‖ ^ 2 ≤ ∑ i, ‖f (∑ j, S i j • x j)‖ ^ 2 := by
    have h := pow_le_pow_left₀ (by positivity)
      (hS (WithLp.toLp 2 fun j ↦ f (x j))) 2
    simpa only [mul_pow, EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp,
      _root_.map_sum, map_smul, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg B.coe_nonneg, ← Finset.mul_sum, Matrix.mulVec, dotProduct] using h
  have hgauss := TauCeti.eLpNorm_complexGaussianSum_le_of_weakTwo_le
    (fun j ↦ (B : ℂ) • x j) (fun i ↦ ∑ j, S i j • x j) hcov (p := 2) (by simp)
  rw [← lawNorm_def, ← lawNorm_def] at hgauss
  have hscale : lawNorm properComplexGaussianScalar 2
      (fun j ↦ (B : ℂ) • x j) = B * lawNorm
        properComplexGaussianScalar 2 x := by
    rw [← Pi.smul_def, lawNorm_smul, ← ofReal_norm]
    simp
  rw [hscale] at hgauss
  exact hgauss.trans ((typeAt_card_le_iff.1 hT) _)

end Matrix
