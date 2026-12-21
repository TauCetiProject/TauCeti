/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Calculus.FDeriv.Cofactor
public import TauCeti.Analysis.PDE.CompensatedCompactness.DivCurl
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.Gradient

/-!
# The Coifman–Lions–Meyer–Semmes Jacobian estimate

This file lifts the pointwise Piola identity from `TauCeti.Analysis.Calculus.FDeriv.Cofactor` to
the distributional solenoidal property `TauCeti.IsSolenoidalOn`, proves the `L^{(n+1)/n}`
integrability bound for every cofactor row `TauCeti.fderivCofactorRow u i`, and deduces the
Coifman–Lions–Meyer–Semmes `H¹` maximal-function bound for the Jacobian determinant
`(fderiv ℝ u y).det`.

## Main results

* `TauCeti.isSolenoidalOn_fderivCofactorRow`: every cofactor row `fderivCofactorRow u i` of a
  map `u` that is `C²` on an open set `Ω` is solenoidal on `Ω` with respect to any additive
  Haar measure.
* `TauCeti.eLpNorm_fderivCofactorRow_le`: for every row `i` and `C¹` map `u`,
  `‖fderivCofactorRow u i‖_{L^{(n+1)/n}(μ)} ≤ (n + 1) * n! * ‖fderiv ℝ u‖_{L^{n+1}(μ)} ^ n`.
* `TauCeti.exists_lintegral_smoothMaximalFunction_det_fderiv_le`: for `n ≥ 1` (dimension
  `n + 1 ≥ 2`), an additive Haar measure `μ`, and `φ ∈ C_c¹(B(0, 1))` with `‖∇φ‖ ≤ M`,
  there is a finite constant `C = C(n, M, μ)` such that every `C²` map
  `u : ℝ^{n+1} → ℝ^{n+1}` satisfies
  `∫⁻ x, M_φ(fun y => (fderiv ℝ u y).det)(x) ∂μ ≤ C · ‖Du‖_{L^{n+1}(μ)}^{n+1}`.

## References

* R. Coifman, P.-L. Lions, Y. Meyer and S. Semmes, *Compensated compactness and Hardy spaces*,
  J. Math. Pures Appl. (9) 72 (1993), 247–286.
-/

public section

namespace TauCeti

open _root_.MeasureTheory Metric Module Set MaximalFunction
open scoped ENNReal Gradient RealInnerProductSpace

section Jacobian

variable {n : ℕ}

/-- Every cofactor row `fderivCofactorRow u i` of a map `u` that is `C²` on an open set `Ω`
is solenoidal on `Ω` with respect to any additive Haar measure `μ`. -/
theorem isSolenoidalOn_fderivCofactorRow
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) [μ.IsAddHaarMeasure]
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hu : ContDiffOn ℝ 2 u Ω) (i : Fin (n + 1)) :
    IsSolenoidalOn μ Ω (fderivCofactorRow u i) := by
  have hσ_c1 : ContDiffOn ℝ 1 (fderivCofactorRow u i) Ω :=
    contDiffOn_fderivCofactorRow (k := 1) Ω.isOpen (hu.of_le (by norm_num)) i
  refine hσ_c1.isSolenoidalOn_iff.mpr fun x hx => ?_
  -- Express `trace (fderiv (fderivCofactorRow u i) x)` in the standard orthonormal basis.
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hσ_diff : DifferentiableAt ℝ (fderivCofactorRow u i) x :=
    (hσ_c1.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have hterm : ∀ j : Fin (n + 1),
      ⟪b j, (fderiv ℝ (fderivCofactorRow u i) x).toLinearMap (b j)⟫ =
        fderiv ℝ (fun y => fderivCofactorRow u i y j) x (EuclideanSpace.single j 1) := fun j => by
    have hcomp := fderiv_euclideanSpace_comp_apply hσ_diff j
    rw [hcomp, ContinuousLinearMap.comp_apply]
    simp only [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      ContinuousLinearMap.coe_coe, conj_trivial, one_mul]
    rfl
  simp_rw [hterm]
  exact sum_fderiv_fderivCofactorRow_eq_zero (hu.contDiffAt (Ω.isOpen.mem_nhds hx)) i

/-- Helper: rewrite `eLpNorm f (ENNReal.ofReal r) μ` as `(∫⁻ ‖f‖ₑ ^ r) ^ r⁻¹` for `0 < r`. -/
private theorem eLpNorm_ofReal_eq_lintegral_rpow {E F : Type*} [MeasurableSpace E]
    [NormedAddCommGroup F] {μ : Measure E} {f : E → F} {r : ℝ} (hr : 0 < r)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal r) μ = (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ^ r⁻¹ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hr.le, one_div]

/-- `L^((n+1)/n)` bound for the `i`-th cofactor row in terms of `‖fderiv ℝ u‖_{L^{n+1}}^n`. -/
theorem eLpNorm_fderivCofactorRow_le (μ : Measure (EuclideanSpace ℝ (Fin (n + 1))))
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} (hu : ContDiff ℝ 1 u)
    (i : Fin (n + 1)) :
    eLpNorm (fderivCofactorRow u i) (ENNReal.ofReal ((n + 1 : ℝ) / (n : ℝ))) μ ≤
      ENNReal.ofReal ((n + 1 : ℝ) * (Nat.factorial n : ℝ)) *
        eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) μ ^ n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [Nat.cast_zero, div_zero, ENNReal.ofReal_zero,
      eLpNorm_exponent_zero
        (contDiff_fderivCofactorRow (k := 0) (by simpa using hu) i).continuous.aestronglyMeasurable,
      zero_le]
  -- Raise the pointwise cofactor bound to the power `p = (n + 1) / n` and integrate.
  set p : ℝ := (n + 1 : ℝ) / (n : ℝ)
  have hp_pos : 0 < p := by positivity
  have hnp_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  set K : ℝ := (n + 1 : ℝ) * (Nat.factorial n : ℝ)
  have hK0 : 0 ≤ K := by positivity
  have hσ_meas : AEStronglyMeasurable (fderivCofactorRow u i) μ :=
    (contDiff_fderivCofactorRow (k := 0) (by simpa using hu) i).continuous.aestronglyMeasurable
  have hdu_meas : AEStronglyMeasurable (fderiv ℝ u) μ :=
    (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable
  rw [eLpNorm_ofReal_eq_lintegral_rpow hp_pos hσ_meas,
    eLpNorm_ofReal_eq_lintegral_rpow hnp_pos hdu_meas]
  have hpt : ∀ x, ‖fderivCofactorRow u i x‖ₑ ^ p ≤
      ENNReal.ofReal K ^ p * ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) := fun x => by
    have h1 : ‖fderivCofactorRow u i x‖ₑ ≤ ENNReal.ofReal K * ‖fderiv ℝ u x‖ₑ ^ n := by
      simp only [eNorm_eq_nnNorm, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm]
      rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hK0]
      exact ENNReal.ofReal_le_ofReal (norm_fderivCofactorRow_le u i x)
    calc ‖fderivCofactorRow u i x‖ₑ ^ p
        ≤ (ENNReal.ofReal K * ‖fderiv ℝ u x‖ₑ ^ n) ^ p := ENNReal.rpow_le_rpow h1 hp_pos.le
      _ = ENNReal.ofReal K ^ p * (‖fderiv ℝ u x‖ₑ ^ n) ^ p :=
          ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le
      _ = ENNReal.ofReal K ^ p * ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
          congr 2; simp only [p]; field_simp
  calc (∫⁻ x, ‖fderivCofactorRow u i x‖ₑ ^ p ∂μ) ^ p⁻¹
      ≤ (∫⁻ x, ENNReal.ofReal K ^ p * ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) ∂μ) ^ p⁻¹ := by
        gcongr with x; exact hpt x
    _ = (ENNReal.ofReal K ^ p * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) ∂μ) ^ p⁻¹ := by
        rw [lintegral_const_mul' _ _
          (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)]
    _ = (ENNReal.ofReal K ^ p) ^ p⁻¹ *
          (∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) ∂μ) ^ p⁻¹ :=
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hp_pos.le)
    _ = ENNReal.ofReal K * ((∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ (n + 1 : ℝ) ∂μ) ^ (n + 1 : ℝ)⁻¹) ^ n := by
        rw [← ENNReal.rpow_mul, mul_inv_cancel₀ hp_pos.ne', ENNReal.rpow_one,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        congr 2; simp only [p]; field_simp

/-- **The Coifman–Lions–Meyer–Semmes Jacobian estimate in `H¹` (maximal-function form).**
For `n ≥ 1` (dimension `n + 1 ≥ 2`), an additive Haar measure `μ`, and `φ ∈ C_c¹(B(0, 1))` with
`‖∇φ‖ ≤ M`, there exists a finite constant `C = C(n, M, μ)` such that every `C²` map
`u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))` satisfies

`∫⁻ x, M_φ(fun y => (fderiv ℝ u y).det)(x) ∂μ ≤ C · ‖Du‖_{L^{n+1}(μ)}^{n+1}`. -/
theorem exists_lintegral_smoothMaximalFunction_det_fderiv_le
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) [μ.IsAddHaarMeasure]
    (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsupp : tsupport φ ⊆ ball 0 1) {M : ℝ} (hM : ∀ y, ‖∇ φ y‖ ≤ M) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))},
        ContDiff ℝ 2 u →
        ∫⁻ x, smoothMaximalFunction μ φ
            (fun y => (fderiv ℝ u y).det) x ∂μ ≤
          C * eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) μ ^ (n + 1) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdim : 2 ≤ finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  set p : ℝ := (n + 1 : ℝ) / (n : ℝ)
  have hp : p.HolderConjugate (n + 1 : ℝ) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hn_pos).2 (by linarith), ?_⟩
    simp only [p]; field_simp
  obtain ⟨C₁, hC₁_ne, hC₁⟩ :=
    exists_lintegral_smoothMaximalFunction_inner_gradient_le μ hdim hp hφ hsupp hM
  set K : ℝ := (n + 1 : ℝ) * (Nat.factorial n : ℝ)
  refine ⟨C₁ * ENNReal.ofReal K, ENNReal.mul_ne_top hC₁_ne ENNReal.ofReal_ne_top, fun {u} hu => ?_⟩
  have hdet_eq :
      (fun y => (fderiv ℝ u y).det) =
        fun y => ⟪fderivCofactorRow u 0 y, ∇ (fun z => u z 0) y⟫ :=
    funext fun y => det_fderiv_eq_inner_fderivCofactorRow_gradient u 0 y
  rw [hdet_eq]
  have hmain := hC₁ (isSolenoidalOn_fderivCofactorRow μ ⊤ hu.contDiffOn 0)
    ((((contDiff_piLp (p := 2)).1 hu) 0).of_le one_le_two)
  have hσ_norm := eLpNorm_fderivCofactorRow_le μ (hu.of_le one_le_two) 0
  have hgrad0_norm := eLpNorm_gradient_coord_le_eLpNorm_fderiv μ
    (ENNReal.ofReal (n + 1 : ℝ)) (hu.differentiable (by norm_num)) 0
  calc ∫⁻ x, smoothMaximalFunction μ φ
          (fun y => ⟪fderivCofactorRow u 0 y, ∇ (fun z => u z 0) y⟫) x ∂μ
      ≤ C₁ * eLpNorm (fderivCofactorRow u 0) (ENNReal.ofReal p) μ *
          eLpNorm (∇ (fun z => u z 0)) (ENNReal.ofReal (n + 1 : ℝ)) μ := hmain
    _ ≤ C₁ * (ENNReal.ofReal K * eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) μ ^ n) *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) μ := by gcongr
    _ = C₁ * ENNReal.ofReal K *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal (n + 1 : ℝ)) μ ^ (n + 1) := by
        rw [pow_succ]; ring

end Jacobian

end TauCeti
