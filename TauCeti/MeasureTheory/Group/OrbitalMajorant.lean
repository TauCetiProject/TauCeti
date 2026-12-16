/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Prod
public import TauCeti.MeasureTheory.Group.DecayMajorant
import Mathlib.Analysis.Real.Sqrt

/-!
# Energy normalization of orbital majorants

An orbital integral of a nonnegative kernel can bound a weighted vector-valued function.
When orbit multiplication unfolds to the ambient measure, the integral of the majorant is
just the ambient integral of the kernel. A uniform orbital bound proportional to the squared
`L²` norm then pays for normalization to a prescribed energy.

This is the normalization argument of `New.exists_isDecayMajorant_besselAverage` in
[lsernau/grh-lean][short-proof], `New/Spanning/Bessel/CutTailBound.lean`, separated from the
particular unitary kernel and its norm-ball estimate.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Spanning/Bessel/CutTailBound.lean
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory.MeasurePreserving

/-- Suppose orbit multiplication unfolds `μq × ν` to `μ`, and a weighted field `W` is bounded
by orbital integrals of a nonnegative kernel `φ`. If every orbit integral is at most `B` times
the finite nonzero energy of `W`, then one can rescale `W` to any finite energy `N`, with an
invariant majorant `A ≤ a < ∞` satisfying `a * ∫⁻ A ≤ B * N * ∫⁻ φ`, that is, a decay majorant
(`TauCeti.IsDecayMajorant`) of the rescaled field. No invariance of `W` or
of the weight is needed for this estimate. -/
theorem exists_smul_lintegral_orbital_majorant {G S E : Type*} [Monoid G] [Group S]
    [MeasurableSpace G] [MeasurableSpace S] [MeasurableMul S]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {μq μ : Measure G} {ν : Measure S}
    [SFinite ν] [ν.IsMulRightInvariant] {j : S →* G}
    (hunfold : MeasurePreserving (fun p : G × S ↦ j p.2 * p.1) (μq.prod ν) μ)
    {φ : G → ℝ≥0∞} (hφ : Measurable φ) {W : G → E} {w : G → ℝ≥0∞}
    {B : ℝ≥0} (N : ℝ≥0)
    (hzero : (∫⁻ y, ‖W y‖ₑ ^ 2 ∂μq) ≠ 0) (hfinite : (∫⁻ y, ‖W y‖ₑ ^ 2 ∂μq) ≠ ∞)
    (hdecay : ∀ y, w y * ‖W y‖ₑ ≤ ∫⁻ s, φ (j s * y) ∂ν)
    (hbound : ∀ y, (∫⁻ s, φ (j s * y) ∂ν) ≤ B * ∫⁻ z, ‖W z‖ₑ ^ 2 ∂μq) :
    ∃ (c : ℝ) (A : G → ℝ≥0∞) (a : ℝ≥0∞), (∫⁻ y, ‖c • W y‖ₑ ^ 2 ∂μq) = N ∧
      TauCeti.IsDecayMajorant j μq w (B * N * ∫⁻ g, φ g ∂μ) (fun _ : Unit ↦ c • W) A a := by
  let Q := ∫⁻ y, ‖W y‖ₑ ^ 2 ∂μq
  let F (y : G) := ∫⁻ s, φ (j s * y) ∂ν
  let c := Real.sqrt ((N : ℝ) / Q.toReal)
  have hQfinite : Q ≠ ∞ := hfinite
  have hc : ‖c‖ₑ ^ 2 * Q = (N : ℝ≥0∞) := by
    have hQ : 0 < Q.toReal := ENNReal.toReal_pos hzero hfinite
    have hc₀ : 0 ≤ c := Real.sqrt_nonneg _
    rw [← ofReal_norm, Real.norm_of_nonneg hc₀, ← ENNReal.ofReal_pow hc₀,
      Real.sq_sqrt (div_nonneg N.coe_nonneg hQ.le)]
    calc
      _ = ENNReal.ofReal (↑N / Q.toReal) * ENNReal.ofReal Q.toReal := by
        rw [ENNReal.ofReal_toReal hQfinite]
      _ = _ := by
        rw [← ENNReal.ofReal_mul (div_nonneg N.coe_nonneg hQ.le), div_mul_cancel₀ _ hQ.ne']
        simp
  have hφprod : Measurable (fun p : G × S ↦ φ (j p.2 * p.1)) := hφ.comp hunfold.measurable
  have hF : Measurable F := hφprod.lintegral_prod_right'
  have hmass : (∫⁻ y, F y ∂μq) = ∫⁻ g, φ g ∂μ :=
    (lintegral_prod _ hφprod.aemeasurable).symm.trans (hunfold.lintegral_comp hφ)
  refine ⟨c, fun y ↦ ‖c‖ₑ * F y, ‖c‖ₑ * (B * Q), ?_, ⟨measurable_const.mul hF,
    ?_, fun _ ↦ ?_, fun y ↦ mul_le_mul_right (hbound y) _,
    ENNReal.mul_ne_top eNorm_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hfinite), ?_⟩⟩
  · simp only [eNorm_smul, mul_pow, lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
    exact hc
  · intro s y
    have he := lintegral_mul_right_eq_self (μ := ν) (fun t ↦ φ (j t * y)) s
    simpa only [F, map_mul, mul_assoc] using congrArg (‖c‖ₑ * ·) he
  · intro y
    -- `(c • W) y` unfolds to `c • W y` by `Pi.smul_apply`
    rw [Pi.smul_apply, eNorm_smul, mul_left_comm]
    exact mul_le_mul_right (hdecay y) _
  · rw [lintegral_const_mul _ hF, hmass]
    exact le_of_eq (calc
      _ = B * (‖c‖ₑ ^ 2 * Q) * (∫⁻ g, φ g ∂μ) := by ring
      _ = _ := by rw [hc])

end MeasureTheory.MeasurePreserving
