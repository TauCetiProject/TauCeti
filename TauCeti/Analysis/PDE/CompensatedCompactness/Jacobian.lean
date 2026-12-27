/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Cofactor
public import TauCeti.Analysis.PDE.CompensatedCompactness.DivCurl
import TauCeti.Analysis.Calculus.FDeriv.EuclideanTrace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Compensated compactness for Jacobian determinants

By Laplace expansion (`TauCeti.det_fderiv_eq_inner_fderivCofactorRow_gradient`) the Jacobian
determinant of `u : ℝⁿ → ℝⁿ` is the inner product of the `i`-th cofactor row
`TauCeti.fderivCofactorRow u i` with the gradient of the `i`-th component of `u`. The div–curl lemma
of Coifman, Lions, Meyer and Semmes applies to such a product when the first factor is solenoidal.
This file proves that for `C²` maps, from the pointwise Piola identity
`TauCeti.sum_fderiv_fderivCofactorRow_eq_zero`. With the `L^{n/(n-1)}` bound of the first factor,
`TauCeti.eLpNorm_fderivCofactorRow_le`, it deduces the Jacobian estimate for `C²` maps in dimension
`n ≥ 2`, stated for the integral of the smooth maximal function.

## Main results

* `ContDiffOn.isSolenoidalOn_fderivCofactorRow`: if `u` is `C²` on an open set `Ω`, its cofactor
  rows are solenoidal on `Ω`, for every additive Haar measure.
* `MeasureTheory.Measure.exists_forall_lintegral_smoothMaximalFunction_det_fderiv_le`: the Jacobian
  estimate `∫ M_φ(det Du) ≤ C * M * ‖Du‖_n ^ n` for `C²` maps in dimension
  `n ≥ 2`, `C¹` functions `φ` with support in the open unit ball and `‖∇ φ‖ ≤ M`, and an
  additive Haar measure.

## References

* R. Coifman, P.-L. Lions, Y. Meyer and S. Semmes, *Compensated compactness and Hardy spaces*,
  J. Math. Pures Appl. (9) 72 (1993), 247–286.
-/

public section

open MeasureTheory Metric TopologicalSpace TauCeti
open scoped ENNReal NNReal Gradient

variable {n : ℕ}

/-- **The Piola identity in the sense of distributions.** If `u : ℝⁿ → ℝⁿ` is `C²` on an open set
`Ω`, then each of its cofactor rows is a solenoidal field on `Ω`, for every additive Haar
measure. -/
theorem ContDiffOn.isSolenoidalOn_fderivCofactorRow {μ : Measure (EuclideanSpace ℝ (Fin n))}
    [μ.IsAddHaarMeasure] {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hu : ContDiffOn ℝ 2 u Ω)
    (i : Fin n) : IsSolenoidalOn μ Ω (fderivCofactorRow u i) := by
  have hdu : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen Ω.isOpen (by norm_num)
  have hσ : ContDiffOn ℝ 1 (fderivCofactorRow u i) Ω :=
    hu.fderivCofactorRow_of_isOpen Ω.isOpen (by norm_num) i
  refine hσ.isSolenoidalOn_iff.2 fun x hx ↦ ?_
  have hx' := Ω.isOpen.mem_nhds hx
  rw [trace_fderiv_eq_sum_fderiv_apply_single ((hσ.contDiffAt hx').differentiableAt one_ne_zero)]
  exact sum_fderiv_fderivCofactorRow_eq_zero
    ((Ω.isOpen.eventually_mem hx).mono fun y hy ↦
      (hu.contDiffAt (Ω.isOpen.mem_nhds hy)).differentiableAt two_ne_zero)
    ((hdu.contDiffAt hx').differentiableAt one_ne_zero) i

/-- **The Jacobian estimate of Coifman, Lions, Meyer and Semmes** for `C²` maps, in terms of
the smooth maximal function. For an additive Haar measure on `ℝⁿ`, `n ≥ 2`, there is a
constant `C` such that, for every `C²` map `u : ℝⁿ → ℝⁿ` and every `C¹` function `φ` with
support in the open unit ball and `‖∇ φ‖ ≤ M`, `∫ M_φ(det Du) ≤ C * M * ‖Du‖_n ^ n`. -/
theorem MeasureTheory.Measure.exists_forall_lintegral_smoothMaximalFunction_det_fderiv_le
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [μ.IsAddHaarMeasure] (hn : 2 ≤ n) :
    ∃ C : ℝ≥0, ∀ ⦃u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)⦄
      ⦃φ : EuclideanSpace ℝ (Fin n) → ℝ⦄ ⦃M : ℝ⦄,
      ContDiff ℝ 2 u → ContDiff ℝ 1 φ →
        tsupport φ ⊆ ball 0 1 → (∀ y, ‖∇ φ y‖ ≤ M) →
          ∫⁻ x, smoothMaximalFunction μ φ (fun y ↦ (fderiv ℝ u y).det) x ∂μ ≤
            C * ENNReal.ofReal M * eLpNorm (fderiv ℝ u) n μ ^ n := by
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn₁ : ((n - 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
  have : ENNReal.HolderConjugate ((n : ℝ≥0∞) / (n - 1 : ℕ)) n := by
    have hsum : ((n - 1 : ℕ) : ℝ≥0∞) + 1 = n := by
      exact_mod_cast Nat.sub_add_cancel (by omega)
    rw [ENNReal.holderConjugate_iff, ENNReal.inv_div (.inl (ENNReal.natCast_ne_top _)) (.inl hn₁),
      ← one_div, ← ENNReal.add_div, hsum]
    exact ENNReal.div_self hn₀ (ENNReal.natCast_ne_top _)
  obtain ⟨C, hC⟩ := μ.exists_forall_lintegral_smoothMaximalFunction_inner_gradient_le
    (by simpa using hn) (p := (n : ℝ≥0∞) / (n - 1 : ℕ)) (q := n)
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hn₁) (ENNReal.natCast_ne_top _)
  refine ⟨C, fun u φ M hu hφ hsupp hM ↦ ?_⟩
  let i : Fin n := ⟨0, by omega⟩
  -- Expand the determinant along row `i` and apply the div–curl lemma to the product.
  simp only [det_fderiv_eq_inner_fderivCofactorRow_gradient u i]
  calc _ ≤ C * ENNReal.ofReal M * eLpNorm (fderivCofactorRow u i) (n / (n - 1 : ℕ)) μ *
        eLpNorm (∇ fun y ↦ u y i) n μ :=
        hC (hu.contDiffOn.isSolenoidalOn_fderivCofactorRow i)
          ((contDiff_euclidean.1 hu i).of_le one_le_two) hφ hsupp hM
    _ ≤ C * ENNReal.ofReal M * eLpNorm (fderiv ℝ u) n μ ^ (n - 1) *
        eLpNorm (fderiv ℝ u) n μ := by
        gcongr
        · exact eLpNorm_fderivCofactorRow_le u i n μ
        · exact eLpNorm_gradient_piLp_apply_le_eLpNorm_fderiv
            (.of_forall (hu.differentiable two_ne_zero)) n i
    _ = C * ENNReal.ofReal M * eLpNorm (fderiv ℝ u) n μ ^ n := by
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega)]
