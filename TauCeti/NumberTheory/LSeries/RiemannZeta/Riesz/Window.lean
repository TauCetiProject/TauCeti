/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LSeries.RiemannZeta.FirstRieszSum
public import TauCeti.NumberTheory.LSeries.RiemannZeta.RiemannHypothesis
import TauCeti.Analysis.Complex.Hadamard.RieszWindow
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity
import TauCeti.NumberTheory.LFunctions.Zeros.Counting.InverseSquare

/-!
# Zeta zeros in a geometric Riesz window

A zero-free region to the right of `σ` gives an error of order `x^σ (1 + log T) / T`
in the geometric second difference of the zero sum, for a relative step at most
`1 / T`. The contribution from the origin cancels and the gamma terms are bounded.
-/

public section

open Complex

namespace TauCeti

open LFunctions

/-- A bound uniform in the window, cutoff and zero-free exponent. -/
theorem exists_norm_rieszZeroSeries_zeta_geometric_sub_le :
    ∃ C > (0 : ℝ), ∀ {σ : ℝ}, ZeroFreeRightOf σ riemannZeta →
      ∀ {x r T : ℝ}, 1 ≤ x → 1 ≤ r → r ≤ 2 → 2 ≤ T → T * (r - 1) ≤ 1 →
        let Z := rieszZeroSeries zetaEntireCompletion
        ‖Z (x * r * r) - (1 + r : ℂ) * Z (x * r) + (r : ℂ) * Z x‖ ≤
          C * x ^ σ * ((1 + Real.log T) / T) := by
  obtain ⟨A, hA, hcount⟩ := exists_sum_analyticOrderNatAt_LFunction_div_add_abs_im_sq_le
  refine ⟨32 * A, by positivity, fun {σ} hσ {x r T} hx hr hr₂ hT hstep ↦ ?_⟩
  intro Z
  have hz (ρ : ℂ) (hρ : zetaEntireCompletion ρ = 0) : ρ.re ≤ σ := by
    have hm := zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mpr hρ
    exact le_of_not_gt fun h ↦ zeroFreeRightOf_riemannZeta_iff.mp hσ ρ h
      (zetaZeroMult_ne_zero_iff_riemannZeta_eq_zero.mp hm).1
  rw [show 32 * A * x ^ σ * ((1 + Real.log T) / T) =
      32 * x ^ σ * (A * ((1 + Real.log T) / T)) by ring]
  refine orderLE_zetaEntireCompletion.norm_rieszZeroSeries_geometric_sub_le (by norm_num)
    differentiable_zetaEntireCompletion
    (fun ρ hρ ↦ (re_mem_Ioo_of_zetaEntireCompletion_eq_zero hρ).2.le) hz hx hr hr₂
    (two_pos.trans_le hT) hstep fun S hS ↦ ?_
  have hc := hcount (1 : DirichletCharacter ℂ 1) DirichletCharacter.isPrimitive_one_level_one
    hT S (fun ρ hρ ↦ Set.Ioo_subset_Icc_self (re_mem_Ioo_of_zetaEntireCompletion_eq_zero (hS ρ hρ)))
  rw [DirichletCharacter.LFunction_modOne_eq] at hc
  simp only [Nat.cast_one, one_mul] at hc
  refine le_trans (Finset.sum_le_sum fun ρ hρ ↦ le_of_eq ?_) hc
  rw [← zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion,
    zetaZeroMult_eq_analyticOrderNatAt_riemannZeta
      (Gammaℝ_ne_zero_of_re_pos (re_mem_Ioo_of_zetaEntireCompletion_eq_zero (hS ρ hρ)).1)]

namespace PrimitiveDirichletCharacter

-- The origin contributes a constant and vanishes in this combination.
private theorem exists_norm_geometric_correction_le :
    ∃ B ≥ (0 : ℝ), ∀ {x r : ℝ}, 1 ≤ x → 1 ≤ r → r ≤ 2 →
      let G := rieszGammaCorrection 2 2
      ‖G (x * r * r) - (1 + r : ℂ) * G (x * r) + (r : ℂ) * G x‖ ≤ B := by
  obtain ⟨D, hD⟩ := exists_norm_rieszGammaCorrection_le (a := 2) (d := 2)
    (by norm_num) (by norm_num)
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (by simpa using hD 1 le_rfl)
  have hg (y : ℝ) (hy : 1 ≤ y) : ‖rieszGammaCorrection 2 2 y‖ ≤ D := by
    exact (hD y hy).trans (mul_le_of_le_one_right hD₀ (Real.rpow_le_one_of_one_le_of_nonpos
      hy (by norm_num)))
  refine ⟨6 * D, by positivity, fun {x r} hx hr hr₂ ↦ ?_⟩
  intro G
  have hxr := one_le_mul_of_one_le_of_one_le hx hr
  have hr₀ := zero_le_one.trans hr
  refine (norm_add_le ..).trans ((add_le_add_left (norm_sub_le ..) _).trans ?_)
  rw [norm_mul, norm_mul, ← ofReal_one, ← ofReal_add, norm_real, norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr₀, abs_of_nonneg (by linarith : 0 ≤ 1 + r)]
  calc
    _ ≤ D + (1 + 2) * D + 2 * D := by
      exact add_le_add (add_le_add (hg _ (one_le_mul_of_one_le_of_one_le hxr hr))
        (mul_le_mul (by linarith) (hg _ hxr) (norm_nonneg _) (by norm_num)))
        (mul_le_mul hr₂ (hg _ hx) (norm_nonneg _) (by norm_num))
    _ = _ := by ring

/-- The geometric window of the conductor-one remainder is bounded by the
weighted zero estimate and an absolute constant. -/
theorem exists_norm_rieszRemainder_one_geometric_sub_le :
    ∃ C > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ {σ : ℝ}, ZeroFreeRightOf σ riemannZeta →
      ∀ {x r T : ℝ}, 1 ≤ x → 1 ≤ r → r ≤ 2 → 2 ≤ T → T * (r - 1) ≤ 1 →
        let R := (1 : PrimitiveDirichletCharacter).rieszRemainder
        ‖R (x * r * r) - (1 + r : ℂ) * R (x * r) + (r : ℂ) * R x‖ ≤
          C * x ^ σ * ((1 + Real.log T) / T) + B := by
  obtain ⟨C, hC, hZ⟩ := exists_norm_rieszZeroSeries_zeta_geometric_sub_le
  obtain ⟨B, hB, hG⟩ := exists_norm_geometric_correction_le
  refine ⟨C, hC, B, hB, fun {σ} hσ {x r T} hx hr hr₂ hT hstep ↦ ?_⟩
  intro R
  have hxr := one_le_mul_of_one_le_of_one_le hx hr
  let Z := rieszZeroSeries zetaEntireCompletion
  let G := rieszGammaCorrection 2 2
  have he : R (x * r * r) - (1 + r : ℂ) * R (x * r) + (r : ℂ) * R x =
      (Z (x * r * r) - (1 + r : ℂ) * Z (x * r) + (r : ℂ) * Z x) +
      (G (x * r * r) - (1 + r : ℂ) * G (x * r) + (r : ℂ) * G x) := by
    unfold R Z G
    rw [rieszRemainder_one_eq_riemannZetaRieszZeroSide (one_le_mul_of_one_le_of_one_le hxr hr),
      rieszRemainder_one_eq_riemannZetaRieszZeroSide hxr,
      rieszRemainder_one_eq_riemannZetaRieszZeroSide hx]
    simp only [riemannZetaRieszZeroSide_def]
    ring
  rw [he]
  exact (norm_add_le ..).trans (add_le_add (hZ hσ hx hr hr₂ hT hstep) (hG hx hr hr₂))

end PrimitiveDirichletCharacter

end TauCeti
