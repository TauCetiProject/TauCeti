/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.NumericalAnalysis.FiniteElement.Cell.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.NumericalAnalysis.FiniteElement.InverseEstimate

/-!
# The inverse estimate for gradients in terms of integrals of squares

On a simplex `K` with `h_K ≤ σ ρ_K`, a polynomial `v` satisfies `h_K² ∫_K |∇v|² ≤ C² ∫_K v²`, where
`C` depends only on the dimension, the degree and `σ`
(`TauCeti.exists_sq_cellDiam_mul_setIntegral_norm_gradient_sq_le`). This is the case `p = q = 2` of
`TauCeti.exists_inverse_estimate` for first derivatives, without `Lᵖ` seminorms.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer, 2021,
  Lemma 12.1.
-/

public section

open MeasureTheory
open scoped ENNReal Gradient

namespace TauCeti

/-- **Inverse estimate for gradients in `L²`.** For every `k` and `σ` there is `C ≥ 0` such that for
every `d`-simplex `K` of `ℝᵈ` with `h_K ≤ σ ρ_K` and every polynomial `v` of total degree at most
`k`, `h_K² ∫_K |∇v|² ≤ C² ∫_K v²`. -/
theorem exists_sq_cellDiam_mul_setIntegral_norm_gradient_sq_le {d : ℕ} [NeZero d] (k : ℕ) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d,
      K.cellDiam ≤ σ * K.cellInball → ∀ v ∈ polynomialsDegLE (Fin d) k,
        K.cellDiam ^ 2 * (∫ x in K.closedInterior, ‖∇ v x‖ ^ 2) ≤
          C ^ 2 * ∫ x in K.closedInterior, v x ^ 2 := by
  obtain ⟨C, hC, hinv⟩ := exists_inverse_estimate (d := d) k (m := 0) (l := 1) zero_le_one
    (p := 2) (q := 2) one_le_two one_le_two σ
  refine ⟨C, hC, fun K hK v hv ↦ ?_⟩
  have hh := K.cellDiam_pos
  have hdiff := contDiff_of_mem_polynomialsDegLE (n := 1) hv
  have hmem : MemLp v 2 (volume.restrict K.closedInterior) :=
    hdiff.continuous.continuousOn.memLp_restrict_of_subset_isCompact K.isCompact_closedInterior
      K.isClosed_closedInterior.measurableSet subset_rfl 2
  have hcont := hdiff.continuous_iteratedFDeriv le_rfl
  have h := hinv K hK v hv
  simp only [Nat.cast_zero, Nat.cast_one, zero_sub, sub_self, mul_zero, add_zero,
    Real.rpow_neg_one, eLpNorm_iteratedFDeriv_zero] at h
  have hsq := integral_rpow_le_mul_integral_rpow_of_eLpNorm_le
    (μ := volume.restrict K.closedInterior) (ν := volume.restrict K.closedInterior)
    (u := fun x ↦ ‖iteratedFDeriv ℝ 1 v x‖) (v := fun x ↦ ‖v x‖) (c := C * K.cellDiam⁻¹)
    zero_lt_two (by positivity) (ae_of_all _ fun x ↦ norm_nonneg _)
    (ae_of_all _ fun x ↦ norm_nonneg _) (by simpa only [ENNReal.ofReal_ofNat] using hmem.norm)
    (by simpa only [ENNReal.ofReal_ofNat, eLpNorm_norm _ hmem.aestronglyMeasurable,
      eLpNorm_norm _ hcont.aestronglyMeasurable] using h)
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_one] at hsq
  simp only [norm_gradient_eq_norm_fderiv]
  refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq ?_
  field_simp

end TauCeti
