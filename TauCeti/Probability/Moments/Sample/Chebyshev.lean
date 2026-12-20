/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import TauCeti.Probability.Independence.IdenticallyDistributed
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.Probability.Moments.Pi

/-!
# Chebyshev's inequality for a sample and an independent statistic

Let `U` be a finite i.i.d. sample with law `P`, let `Z` be independent of the sample, and let
`G z` be a real function on the sample space for every value `z` of `Z`. Conditionally on `Z = z`,
the sum of the centred variables `G z (U i) - ∫ G z dP` has mean zero and variance at most
`card ι * ‖G z‖²`, with the norm of `L²(P)`. So Chebyshev's inequality bounds the probability that
this sum is large by the probability that `‖G Z‖` exceeds a level `η` and a term for the values of
`Z` with `‖G Z‖ ≤ η`. This is how a function that was fitted to one part of the data is averaged
over the rest.

## Main results

* `TauCeti.measure_pi_le_abs_sum_sub_integral_le`: Chebyshev's inequality for the sum of the
  centred variables `g (u i) - ∫ g dP` under the product law, with the bound
  `card ι * ‖g‖² / ε²`.
* `TauCeti.IsIndependentIdenticallyDistributed.measure_le_abs_sum_sub_integral_le`: Chebyshev's
  inequality for a sample and an independent statistic.

## References

The proof is adapted from B. Braams, `lean-CKSD`, <https://github.com/bjbraams/lean-CKSD>,
`CKSD/Asymptotics/CrossFitting/FoldBounds.lean` (`measure_lt_abs_fold_sum_sub_integral_le`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω E 𝒵 ι : Type*} [MeasurableSpace E] {P : Measure E} [Fintype ι]

/-- **Chebyshev's inequality for an i.i.d. sum**, under the product law, with the variance bounded
by the square of the norm of `L²(P)`. The norm is infinite if `g` is not square integrable, and then
the bound is trivial. -/
theorem measure_pi_le_abs_sum_sub_integral_le [IsProbabilityMeasure P] (g : E → ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    (Measure.pi fun _ : ι ↦ P) {u | ε ≤ |∑ i, (g (u i) - ∫ y, g y ∂P)|} ≤
      Fintype.card ι * eLpNorm g 2 P ^ 2 / ENNReal.ofReal ε ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [hε.not_ge]
  by_cases hg : MemLp g 2 P
  swap
  · rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero, not_lt_top_iff] at hg
    simp [hg, ENNReal.top_div]
  have hvar : ENNReal.ofReal Var[g; P] ≤ eLpNorm g 2 P ^ 2 := by
    refine (ENNReal.ofReal_le_ofReal
      (variance_le_expectation_sq hg.aestronglyMeasurable)).trans_eq ?_
    simp only [Pi.pow_apply]
    rw [ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (.of_forall fun _ ↦ sq_nonneg _),
      eLpNorm_two_sq_eq_lintegral hg.aestronglyMeasurable]
    simp only [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have h := meas_ge_le_sum_variance_div_sq_pi (μ := fun _ : ι ↦ P) (fun _ ↦ hg) hε
  rw [Finset.sum_const (Var[g; P]), Finset.card_univ, nsmul_eq_mul,
    ENNReal.ofReal_div_of_pos (pow_pos hε 2), ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, ENNReal.ofReal_pow hε.le] at h
  simp only [← Finset.sum_sub_distrib] at h
  exact h.trans (by gcongr)

/-- **Chebyshev's inequality for a sample and an independent statistic.** Let `U` be a finite i.i.d.
sample with law `P` and let `Z` be independent of it. For a jointly measurable `G` and every level
`η`, the sum over the sample of the centred variables `G Z (U i) - ∫ G Z dP` is at least `ε` in
absolute value with probability at most `μ(‖G Z‖ > η) + card ι * η² / ε²`, where `‖·‖` is the norm
of `L²(P)`, infinite for functions that are not square integrable. -/
theorem IsIndependentIdenticallyDistributed.measure_le_abs_sum_sub_integral_le
    [MeasurableSpace Ω] [MeasurableSpace 𝒵] {μ : Measure Ω} {U : ι → Ω → E}
    (hU : IsIndependentIdenticallyDistributed μ U P)
    {Z : Ω → 𝒵} (hZ : Measurable Z) (hind : IndepFun Z (fun ω i ↦ U i ω) μ) {G : 𝒵 → E → ℝ}
    (hG : Measurable (Function.uncurry G)) {ε : ℝ} (hε : 0 < ε) (η : ℝ≥0) :
    μ {ω | ε ≤ |∑ i, (G (Z ω) (U i ω) - ∫ y, G (Z ω) y ∂P)|} ≤
      μ {ω | η < eLpNorm (G (Z ω)) 2 P} +
        Fintype.card ι * (η : ℝ≥0∞) ^ 2 / ENNReal.ofReal ε ^ 2 := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · simp [hε.not_ge]
  have := hU.iIndepFun.isProbabilityMeasure
  have := hU.isProbabilityMeasure i₀
  have hGz (z : 𝒵) : Measurable (G z) := hG.comp measurable_prodMk_left
  have hnorm : Measurable fun z ↦ eLpNorm (G z) 2 P := by
    have h : Measurable fun z ↦ ∫⁻ y, ‖G z y‖ₑ ^ 2 ∂P :=
      Measurable.lintegral_prod_right' (hG.eNorm.pow_const 2)
    convert h.pow_const ((2 : ℕ) : ℝ)⁻¹ using 2 with z
    rw [← eLpNorm_two_sq_eq_lintegral (hGz z).aestronglyMeasurable,
      ENNReal.pow_rpow_inv_natCast two_ne_zero]
  have hint : Measurable fun z ↦ ∫ y, G z y ∂P :=
    (StronglyMeasurable.integral_prod_right hG.stronglyMeasurable).measurable
  -- the part of the event where the norm is at most `η`, as an event for the pair `(Z, U)`
  set A : Set (𝒵 × (ι → E)) := {p | eLpNorm (G p.1) 2 P ≤ η ∧
    ε ≤ |∑ i, (G p.1 (p.2 i) - ∫ y, G p.1 y ∂P)|}
  have hsum : Measurable fun p : 𝒵 × (ι → E) ↦ ∑ i, (G p.1 (p.2 i) - ∫ y, G p.1 y ∂P) :=
    Finset.measurable_fun_sum _ fun i _ ↦ (hG.comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))).sub (hint.comp measurable_fst)
  have hA : MeasurableSet A :=
    (measurableSet_le (hnorm.comp measurable_fst) measurable_const).inter
      (measurableSet_le measurable_const (continuous_abs.measurable.comp hsum))
  have hUm : Measurable fun ω i ↦ U i ω := .of_eval hU.measurable
  have hprod : μ ((fun ω ↦ (Z ω, fun i ↦ U i ω)) ⁻¹' A) ≤
      Fintype.card ι * (η : ℝ≥0∞) ^ 2 / ENNReal.ofReal ε ^ 2 := by
    rw [← Measure.map_apply (hZ.prodMk hUm) hA,
      hind.map_prod_eq_prod_map_map hZ.aemeasurable hUm.aemeasurable, hU.map_pi,
      Measure.prod_apply hA]
    refine (lintegral_mono fun z ↦ ?_).trans_eq ((lintegral_const _).trans (by
      rw [measure_univ, mul_one]))
    by_cases hz : eLpNorm (G z) 2 P ≤ η
    · have hs : Prod.mk z ⁻¹' A ⊆ {u | ε ≤ |∑ i, (G z (u i) - ∫ y, G z y ∂P)|} := fun u hu ↦ hu.2
      exact (measure_mono hs).trans
        ((measure_pi_le_abs_sum_sub_integral_le (G z) hε).trans (by gcongr))
    · rw [show Prod.mk z ⁻¹' A = ∅ from Set.eq_empty_of_forall_notMem fun u hu ↦ hz hu.1,
        measure_empty]
      exact zero_le
  refine (measure_mono fun ω hω ↦ ?_).trans
    ((measure_union_le _ _).trans (add_le_add_right hprod _))
  exact (lt_or_ge (η : ℝ≥0∞) (eLpNorm (G (Z ω)) 2 P)).imp id fun h ↦ ⟨h, hω⟩

end TauCeti
