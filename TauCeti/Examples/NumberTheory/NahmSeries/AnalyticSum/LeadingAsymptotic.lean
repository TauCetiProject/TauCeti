/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.AnalyticSum.LeadingAsymptotic
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Examples for the leading asymptotics of Nahm sums

* For `A = 1` and `B = 0` the leading constant is `1`, in every rank.
* For the Rogers–Ramanujan sum, `A = 2` and `B = 0` in rank one, the leading constant is
  `φ / √(φ + 2) = 0.8506…`, with the golden ratio `φ`.
* The Rogers–Ramanujan sum is `O(exp (π² / (60 t)))` near `-1`.
-/

public section

namespace TauCeti.Examples

open Asymptotics Filter Matrix
open scoped Real Topology goldenRatio

/-- For the identity matrix and `B = 0` the leading constant is `1`. -/
theorem nahmLeadingConstant_one_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    nahmLeadingConstant (1 : Matrix ι ι ℝ) 0 = 1 := by
  have h : nahmHessian (1 : Matrix ι ι ℝ) (nahmSolution 1) = diagonal fun _ ↦ 2 := by
    rw [nahmHessian_def, nahmSolution_one, ← diagonal_one, diagonal_add]
    norm_num
  have h₂ : (2 : ℝ) ^ (-(1 / 2) : ℝ) * (1 - 1 / 2) ^ (-(1 / 2) : ℝ) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  rw [nahmLeadingConstant_def, h, det_diagonal]
  simp only [nahmSolution_one, Pi.zero_apply, Real.rpow_zero, one_mul]
  rw [← Real.finsetProd_rpow _ _ fun _ _ ↦ two_pos.le, ← Finset.prod_mul_distrib, h₂,
    Finset.prod_const_one]

/-- For the Rogers–Ramanujan sum the leading constant is `φ / √(φ + 2)`. -/
theorem nahmLeadingConstant_two_zero :
    nahmLeadingConstant (2 : Matrix (Fin 1) (Fin 1) ℝ) 0 = φ / √(φ + 2) := by
  -- `φ` is reducible to `(1 + √5) / 2`; argue from `φ ^ 2 = φ + 1` for an opaque `t` instead.
  have key (t : ℝ) (ht : t ^ 2 = t + 1) (h₀ : 0 < t) :
      (2 + t⁻¹ / (1 - t⁻¹)) ^ (-(1 / 2) : ℝ) * (1 - t⁻¹) ^ (-(1 / 2) : ℝ) = t / √(t + 2) := by
    have h₁ : 1 - t⁻¹ = (t ^ 2)⁻¹ := by
      field_simp
      linear_combination ht
    have h₂ : 2 + t⁻¹ / (1 - t⁻¹) = t + 2 := by
      rw [h₁]
      field_simp
      ring
    rw [h₂, h₁, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, Real.sqrt_inv, inv_inv, Real.sqrt_sq h₀.le, inv_mul_eq_div]
  have h : nahmHessian (2 : Matrix (Fin 1) (Fin 1) ℝ) (nahmSolution 2) =
      diagonal fun _ ↦ 2 + φ⁻¹ / (1 - φ⁻¹) := by
    rw [nahmHessian_def, nahmSolution_two, ← diagonal_ofNat, diagonal_add]
  rw [nahmLeadingConstant_def, h, det_diagonal, nahmSolution_two]
  simp only [Finset.univ_unique, Finset.prod_singleton, Pi.zero_apply, Real.rpow_zero, one_mul]
  exact key φ Real.goldenRatio_sq Real.goldenRatio_pos

/-- The Rogers–Ramanujan sum is `O(exp (π² / (60 t)))` on the radial path to `-1`. -/
example (D : NahmDatum ℝ (Fin 1)) (hA : D.A = 2) :
    ∃ C, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ a : ℤ, IsCoprime a (2 : ℕ) →
      ‖analyticNahmSum D ((a / (2 : ℕ) : ℝ) + Complex.I * ((t / (2 * π) : ℝ) : ℂ))‖ ≤
        C * Real.exp (π ^ 2 / (60 * t)) := by
  obtain ⟨C, hC⟩ := exists_eventually_forall_norm_analyticNahmSum_div_add_le D two_ne_zero
  refine ⟨C, hC.mono fun t ht a ha ↦ (ht a ha).trans_eq ?_⟩
  rw [hA, nahmRogersValue_two, Fintype.card_fin]
  congr 2
  push_cast
  field_simp
  norm_num

end TauCeti.Examples
