/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.MeasureTheory.Integral.Dilation
import TauCeti.MeasureTheory.Measure.ContinuousFamily

/-!
# Constant-coefficient operators on slowly varying functions

Let `L φ = b₀ φ + b₁ φ' + ⋯ + b_N φ^(N)` be a differential operator on the line with constant real
coefficients. On a slowly varying function the terms with derivatives are negligible: for `ψ`
smooth of compact support and `ψ_ε(t) = ψ(ε t)`, the quotient `∫ |L ψ_ε|^p / ∫ |ψ_ε|^p` tends to
`|b₀|^p` as `ε → 0`. So no constant larger than `|b₀|^p` is a lower bound for this quotient on the
smooth functions of compact support.

In logarithmic polar coordinates, scale-invariant differential operators act on radial functions as
constant-coefficient operators. This is how the best constants in the inequalities of Hardy and
Rellich are found.

## Main results

* `TauCeti.exists_lintegral_sum_mul_iteratedDeriv_lt`: for every `c > |b₀|^p` there is a smooth
  `φ` of compact support with `∫ |L φ|^p < c ∫ |φ|^p`.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Topology

namespace TauCeti

/-- For `ψ` smooth of compact support, `∫ |∑ i, b i * ε ^ i * ψ^(i)|^p` tends to
`|b 0|^p ∫ |ψ|^p` as `ε → 0`. -/
private theorem tendsto_lintegral_sum_mul_pow_mul_iteratedDeriv {p : ℝ} (hp : 0 < p) {N : ℕ}
    (b : Fin (N + 1) → ℝ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    Tendsto (fun ε : ℝ ↦ ∫⁻ t, ‖∑ i, b i * (ε ^ (i : ℕ) * iteratedDeriv i ψ t)‖ₑ ^ p) (𝓝 0)
      (𝓝 (‖b 0‖ₑ ^ p * ∫⁻ t, ‖ψ t‖ₑ ^ p)) := by
  have hψ' (i : ℕ) : Continuous (iteratedDeriv i ψ) :=
    hψ.continuous_iteratedDeriv i (by exact_mod_cast le_top)
  have hJ : Continuous fun ε : ℝ ↦
      ∫⁻ t, ‖∑ i, b i * (ε ^ (i : ℕ) * iteratedDeriv i ψ t)‖ₑ ^ p := by
    refine continuous_lintegral_of_forall_notMem_eq_zero
      (Φ := fun q : ℝ × ℝ ↦ ‖∑ i, b i * (q.1 ^ (i : ℕ) * iteratedDeriv i ψ q.2)‖ₑ ^ p)
      (ENNReal.continuous_rpow_const.comp (by fun_prop))
      (fun q ↦ ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top) hψc.isCompact fun ε t ht ↦ ?_
    have h0 (i : ℕ) : iteratedDeriv i ψ t = 0 := by
      rw [iteratedDeriv_eq_iteratedFDeriv,
        image_eq_zero_of_notMem_tsupport fun h ↦ ht (tsupport_iteratedFDeriv_subset i h),
        zero_apply]
    simp [h0, hp]
  refine hJ.tendsto' 0 _ ?_
  simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_mul, iteratedDeriv_zero, Fin.val_succ,
    ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_mul,
    mul_zero, Finset.sum_const_zero, add_zero, eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  exact lintegral_const_mul _ (hψ.continuous.eNorm.measurable.pow_const p)

/-- A constant-coefficient operator `φ ↦ ∑ i, b i * φ^(i)` on the line is no larger than its term
of order zero on slowly varying functions: for `p > 0` and every `c > |b 0|^p` there is a smooth
`φ` of compact support with `∫ |∑ i, b i * φ^(i)|^p < c ∫ |φ|^p`. -/
theorem exists_lintegral_sum_mul_iteratedDeriv_lt {p : ℝ} (hp : 0 < p) {N : ℕ}
    (b : Fin (N + 1) → ℝ) {c : ℝ≥0∞} (hc : ‖b 0‖ₑ ^ p < c) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∫⁻ t, ‖∑ i, b i * iteratedDeriv i φ t‖ₑ ^ p < c * ∫⁻ t, ‖φ t‖ₑ ^ p := by
  obtain ⟨ψ, hψ, hψc, hψ0⟩ :
      ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ψ 0 = 1 :=
    let ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
    ⟨ψ, ψ.contDiff, ψ.hasCompactSupport,
      ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le)⟩
  have hmass : Continuous fun t ↦ ‖ψ t‖ₑ ^ p :=
    ENNReal.continuous_rpow_const.comp hψ.continuous.eNorm
  have hpos : 0 < ∫⁻ t, ‖ψ t‖ₑ ^ p := by
    refine (lintegral_pos_iff_support hmass.measurable).2
      (hmass.isOpen_support.measure_pos volume ⟨0, ?_⟩)
    simp [hψ0]
  have hfin : ∫⁻ t, ‖ψ t‖ₑ ^ p < ⊤ :=
    lintegral_lt_top_of_forall_notMem_eq_zero hmass
      (fun t ↦ ENNReal.rpow_ne_top_of_nonneg hp.le eNorm_ne_top) hψc.isCompact
      fun t ht ↦ by simp [image_eq_zero_of_notMem_tsupport ht, hp]
  -- The inequality holds in the limit `ε → 0`, hence for some `ε > 0`.
  have hlim := (tendsto_lintegral_sum_mul_pow_mul_iteratedDeriv hp b hψ hψc).eventually
    (gt_mem_nhds (ENNReal.mul_lt_mul_left hpos.ne' hfin.ne hc))
  obtain ⟨ε, hε, hεpos⟩ :=
    ((hlim.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hε0 : ε ≠ 0 := (mem_Ioi.1 hεpos).ne'
  refine ⟨fun t ↦ ψ (ε * t), hψ.comp (contDiff_const.mul contDiff_id),
    by simpa only [smul_eq_mul] using hψc.comp_smul hε0, ?_⟩
  have hderiv (i : ℕ) (t : ℝ) :
      iteratedDeriv i (fun t ↦ ψ (ε * t)) t = ε ^ i * iteratedDeriv i ψ (ε * t) :=
    congrFun (iteratedDeriv_comp_const_mul (hψ.of_le (by exact_mod_cast le_top)) ε) t
  have hscale (g : ℝ → ℝ≥0∞) :
      ∫⁻ t, g (ε * t) = ENNReal.ofReal |ε⁻¹| * ∫⁻ t, g t := by
    simpa only [add_zero] using volume.lintegral_comp_mul_add g hε0 0
  simp only [hderiv]
  rw [hscale fun t ↦ ‖∑ i, b i * (ε ^ (i : ℕ) * iteratedDeriv i ψ t)‖ₑ ^ p,
    hscale fun t ↦ ‖ψ t‖ₑ ^ p, mul_left_comm]
  exact ENNReal.mul_lt_mul_right (by simpa using hε0) ENNReal.ofReal_ne_top hε

end TauCeti
