/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Normed.Lp.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SequenceValued
import TauCeti.MeasureTheory.Integral.Lebesgue.Tsum

/-!
# Integrals of sequence-valued functions

Almost everywhere strongly measurable functions into `lp E p` for finite `p ≥ 1` have
almost everywhere a common countable coordinate support. Consequently Tonelli's theorem
identifies integrated powers of their norms with sums of coordinate integrals. Conversely,
measurable coordinates with a common countable support and finite integrated norm power
assemble to an `Lᵖ` function.

## References

* [Lean evaluation submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré Conjecture](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open MeasureTheory Filter Set Function
open scoped ENNReal lp

namespace MeasureTheory

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ENNReal} [Fact (1 ≤ p)]

/-- Evaluation at a coordinate preserves `MemLp` for sequence-valued functions. -/
theorem MemLp.eval_lp {q : ENNReal} {F : α → lp E p} (hF : MemLp F q μ) (i : ι) :
    MemLp (fun t ↦ F t i) q μ :=
  (lp.lipschitzWith_one_eval (E := E) p i).comp_memLp (by simp) hF

end MeasureTheory

namespace TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {s : Set ι}

variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ENNReal} [Fact (1 ≤ p)]

private theorem exponent_ne_zero : p ≠ 0 :=
  ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))

/-- Measurable coefficients supported almost everywhere on a common countable set belong
to `ℓᵖ` almost everywhere if their integrated sum of norm powers is finite. -/
theorem ae_memℓp_of_lintegral_tsum_enorm_rpow_lt_top (hp : p ≠ ∞)
    (hs : s.Countable) {a : α → ∀ i, E i} (hsupp : ∀ᵐ t ∂μ, ∀ i ∉ s, a t i = 0)
    (ha : ∀ i, AEStronglyMeasurable (fun t ↦ a t i) μ)
    (henergy : (∫⁻ t, ∑' i, ‖a t i‖ₑ ^ p.toReal ∂μ) < ∞) :
    ∀ᵐ t ∂μ, Memℓp (a t) p := by
  have hpos := ENNReal.toReal_pos (exponent_ne_zero (p := p)) hp
  have hm : AEMeasurable (fun t ↦ ∑' i, ‖a t i‖ₑ ^ p.toReal) μ :=
    aemeasurable_tsum_of_ae_support hs
      (hsupp.mono fun t ht i hi ↦ by rw [ht i hi, eNorm_zero, ENNReal.zero_rpow_of_pos hpos])
      fun i ↦ (ha i).eNorm.pow_const _
  filter_upwards [ae_lt_top' hm henergy.ne] with t ht
  apply (memℓp_gen_iff hpos).mpr
  simpa only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpos.le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using ENNReal.summable_toReal ht.ne

/-- Under a.e. membership in `ℓᵖ`, the integrated norm power is the integrated coordinate sum. -/
theorem lintegral_enorm_rpow_ofCoeffs (hp : p ≠ ∞) {a : α → ∀ i, E i}
    (hmem : ∀ᵐ t ∂μ, Memℓp (a t) p) :
    (∫⁻ t, ‖lp.ofCoeffs p (a t)‖ₑ ^ p.toReal ∂μ) = ∫⁻ t, ∑' i, ‖a t i‖ₑ ^ p.toReal ∂μ := by
  apply lintegral_congr_ae
  filter_upwards [hmem] with t ht
  rw [lp.enorm_rpow_eq_tsum (ENNReal.toReal_pos (exponent_ne_zero (p := p)) hp)]
  simp only [lp.ofCoeffs_apply ht]

/-- Measurable coefficients with common countable support and finite integrated norm power
assemble to an `Lᵖ` function. -/
theorem memLp_ofCoeffs (hp : p ≠ ∞) (hs : s.Countable) {a : α → ∀ i, E i}
    (hsupp : ∀ᵐ t ∂μ, ∀ i ∉ s, a t i = 0)
    (ha : ∀ i, AEStronglyMeasurable (fun t ↦ a t i) μ)
    (henergy : (∫⁻ t, ∑' i, ‖a t i‖ₑ ^ p.toReal ∂μ) < ∞) :
    MemLp (fun t ↦ lp.ofCoeffs p (a t)) p μ := by
  have hm := ae_memℓp_of_lintegral_tsum_enorm_rpow_lt_top hp hs hsupp ha henergy
  have hsm := aestronglyMeasurable_ofCoeffs hp hs hsupp ha hm
  apply (memLp_iff_lintegral_rpow_eNorm_lt_top (exponent_ne_zero (p := p)) hp hsm).mpr
  rwa [lintegral_enorm_rpow_ofCoeffs hp hm]

/-- The real integral of the norm power is the value of the integrated coordinate sum. -/
theorem integral_norm_rpow_ofCoeffs (hp : p ≠ ∞) (hs : s.Countable) {a : α → ∀ i, E i}
    (hsupp : ∀ᵐ t ∂μ, ∀ i ∉ s, a t i = 0)
    (ha : ∀ i, AEStronglyMeasurable (fun t ↦ a t i) μ)
    (henergy : (∫⁻ t, ∑' i, ‖a t i‖ₑ ^ p.toReal ∂μ) < ∞) :
    (∫ t, ‖lp.ofCoeffs p (a t)‖ ^ p.toReal ∂μ) =
      (∫⁻ t, ∑' i, ‖a t i‖ₑ ^ p.toReal ∂μ).toReal := by
  have hm := ae_memℓp_of_lintegral_tsum_enorm_rpow_lt_top hp hs hsupp ha henergy
  have hF := memLp_ofCoeffs hp hs hsupp ha henergy
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (hF.integrable_norm_rpow (exponent_ne_zero (p := p)) hp).aestronglyMeasurable]
  simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm]
  rw [lintegral_enorm_rpow_ofCoeffs hp hm]

end TauCeti

namespace MeasureTheory

open TauCeti

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ENNReal} [Fact (1 ≤ p)]

/-- The extended integral of a sequence norm power is the sum of coordinate integrals. -/
theorem AEStronglyMeasurable.tsum_lintegral_enorm_rpow_eval {F : α → lp E p}
    (hF : AEStronglyMeasurable F μ) (hp : p ≠ ∞) :
    (∑' i, ∫⁻ t, ‖F t i‖ₑ ^ p.toReal ∂μ) = ∫⁻ t, ‖F t‖ₑ ^ p.toReal ∂μ := by
  obtain ⟨s, hs, hsupp⟩ := hF.exists_countable_lp_support hp
  have hpos := ENNReal.toReal_pos (exponent_ne_zero (p := p)) hp
  rw [← lintegral_tsum_of_ae_support hs
    (hsupp.mono fun t ht i hi ↦ by rw [ht i hi, eNorm_zero, ENNReal.zero_rpow_of_pos hpos])
    (fun i ↦
      ((lp.lipschitzWith_one_eval p i).continuous.comp_aestronglyMeasurable hF).eNorm.pow_const _)]
  exact lintegral_congr fun t ↦ (lp.enorm_rpow_eq_tsum hpos (F t)).symm

/-- The sum of the extended values of the coordinate norm-power integrals. -/
theorem MemLp.tsum_ofReal_integral_norm_rpow_eval {F : α → lp E p}
    (hF : MemLp F p μ) (hp : p ≠ ∞) :
    (∑' i, ENNReal.ofReal (∫ t, ‖F t i‖ ^ p.toReal ∂μ)) = ∫⁻ t, ‖F t‖ₑ ^ p.toReal ∂μ := by
  calc
    _ = ∑' i, ∫⁻ t, ‖F t i‖ₑ ^ p.toReal ∂μ := by
      apply tsum_congr
      intro i
      rw [ofReal_integral_eq_lintegral_ofReal
        ((hF.eval_lp i).integrable_norm_rpow (exponent_ne_zero (p := p)) hp)
        (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm]
    _ = _ := hF.aestronglyMeasurable.tsum_lintegral_enorm_rpow_eval hp

/-- Coordinate norm-power integrals of an `Lᵖ` sequence-valued function are summable. -/
theorem MemLp.summable_integral_norm_rpow_eval {F : α → lp E p} (hF : MemLp F p μ)
    (hp : p ≠ ∞) : Summable (fun i ↦ ∫ t, ‖F t i‖ ^ p.toReal ∂μ) := by
  have hne : (∑' i, ENNReal.ofReal (∫ t, ‖F t i‖ ^ p.toReal ∂μ)) ≠ ∞ := by
    rw [hF.tsum_ofReal_integral_norm_rpow_eval hp]
    exact ((memLp_iff_lintegral_rpow_eNorm_lt_top (exponent_ne_zero (p := p)) hp
      hF.aestronglyMeasurable).mp hF).ne
  have hn (i : ι) : 0 ≤ ∫ t, ‖F t i‖ ^ p.toReal ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  simpa only [ENNReal.toReal_ofReal (hn _)] using ENNReal.summable_toReal hne

/-- The integral of the norm power equals the sum of coordinate norm-power integrals. -/
theorem MemLp.tsum_integral_norm_rpow_eval {F : α → lp E p} (hF : MemLp F p μ)
    (hp : p ≠ ∞) : (∑' i, ∫ t, ‖F t i‖ ^ p.toReal ∂μ) = ∫ t, ‖F t‖ ^ p.toReal ∂μ := by
  have hn (i : ι) : 0 ≤ ∫ t, ‖F t i‖ ^ p.toReal ∂μ :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (hF.integrable_norm_rpow (exponent_ne_zero (p := p)) hp).aestronglyMeasurable]
  simp only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) ENNReal.toReal_nonneg, ofReal_norm]
  rw [← hF.tsum_ofReal_integral_norm_rpow_eval hp,
    ← ENNReal.ofReal_tsum_of_nonneg hn (hF.summable_integral_norm_rpow_eval hp),
    ENNReal.toReal_ofReal (tsum_nonneg hn)]

end MeasureTheory
