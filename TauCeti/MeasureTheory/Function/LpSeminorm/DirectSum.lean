/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Lᵖ seminorms of finite families with values in an ℓᵖ direct sum

For a function on a finite discrete measure space with values in an arbitrary ℓᵖ direct sum,
the pth power of its Lᵖ seminorm is the sum of the pth powers of its coordinate seminorms.
The coordinate index set need not be countable, and the coordinate spaces may differ.
Consequently, a common comparison of coordinate seminorms gives the same comparison of the
direct-sum-valued seminorms. These identities apply to finite probability models with arbitrary
atom masses, including null atoms.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 291–294, on matching-exponent stability of martingale transform bounds.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace MeasureTheory

variable {α ι : Type*} [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {μ : Measure α}

/-- On a finite discrete measure space, the pth power of the Lᵖ seminorm of an ℓᵖ-valued
function is the sum of the pth powers of its coordinate seminorms. The coordinate index set
is arbitrary, and the measure need not be finite. -/
theorem eLpNorm_lp_rpow_eq_tsum (hp : p ≠ ∞) (f : α → lp E p) :
    eLpNorm f p μ ^ p.toReal = ∑' i, eLpNorm (fun a ↦ f a i) p μ ^ p.toReal := by
  classical
  let := Fintype.ofFinite α
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hnorm (a : α) : ‖f a‖ₑ ^ p.toReal = ∑' i, ‖f a i‖ₑ ^ p.toReal := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le,
      lp.norm_rpow_eq_tsum hr, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
        ((lp.memℓp (f a)).summable hr)]
    simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
  simp_rw [← lintegral_rpow_enorm_eq_eLpNorm_rpow hp0 hp .of_discrete,
    lintegral_fintype, hnorm, ← ENNReal.tsum_mul_right]
  simpa only [tsum_fintype] using
    (tsum_comm (f := fun a i ↦ ‖f a i‖ₑ ^ p.toReal * μ {a}))

/-- A common coordinatewise comparison of two finite families in an arbitrary ℓᵖ direct sum
gives the same comparison of their Lᵖ seminorms, at the matching finite exponent. The families
may be measured on different finite discrete spaces, with arbitrary measures. -/
theorem eLpNorm_lp_le_mul_of_forall_coordinate
    {β : Type*} [MeasurableSpace β] [Finite β] [MeasurableSingletonClass β]
    {ν : Measure β} (f : α → lp E p) (g : β → lp E p) (hp : p ≠ ∞)
    {C : ℝ≥0∞}
    (h : ∀ i, eLpNorm (fun a ↦ f a i) p μ ≤ C * eLpNorm (fun b ↦ g b i) p ν) :
    eLpNorm f p μ ≤ C * eLpNorm g p ν := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [← ENNReal.rpow_le_rpow_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
    eLpNorm_lp_rpow_eq_tsum hp, eLpNorm_lp_rpow_eq_tsum hp,
    ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun i ↦ by
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ hr.le] using
      ENNReal.rpow_le_rpow (h i) hr.le

end MeasureTheory
