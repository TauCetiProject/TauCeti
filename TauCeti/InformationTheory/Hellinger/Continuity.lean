/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.Hellinger.Integral
import TauCeti.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Rpow.ContinuousOn
import TauCeti.MeasureTheory.Integral.Lebesgue.Rpow.NhdsLTOne

/-!
# Continuity of the Hellinger integral in the order

The Hellinger integral of σ-finite measures is continuous on the set of real orders at which it is
finite, up to the end points that belong to this set, except at the order one when the first measure
is not absolutely continuous with respect to the second, and at the order zero when the second is
not absolutely continuous with respect to the first.

As the order increases to one, the Hellinger integral tends to the total mass of the part
of the first measure absolutely continuous with respect to the second. In particular, for
probability measures this limit is one exactly when the first measure is absolutely
continuous with respect to the second. This distinction is essential when taking the
order-one limit of the Rényi divergence.

Below order one the Hellinger integral is `∫⁻ (dP/dQ) ^ α dQ`, so the limit is
`TauCeti.tendsto_lintegral_rpow_nhdsLT_one` applied to `dP/dQ`.

As the order decreases to zero, the Hellinger integral of finite measures tends to
`Q {dP/dQ > 0}`, because `(dP/dQ) ^ α` tends to the indicator function of `{dP/dQ > 0}`. This is
in general smaller than the integral of order zero, which is `Q(X)`: the convention `0 ^ 0 = 1`
makes the latter count the points where `dP/dQ = 0`. This limit is the reason why the Rényi
divergence of order zero is defined from `Q {dP/dQ > 0}`.

## Main results

* `TauCeti.continuousOn_hellingerIntegral`: continuity in the order.
* `TauCeti.tendsto_hellingerIntegral_nhdsLT_one`: the left limit at order one.
* `TauCeti.tendsto_hellingerIntegral_nhdsGT_zero`: the right limit at order zero.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, Theorem 4 and the proof of
  Theorem 5.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X]

/-- As the order increases to one, the Hellinger integral of a σ-finite measure relative to a
finite measure tends to the mass of the absolutely continuous part of the first measure relative
to the second, which may be infinite. -/
theorem tendsto_hellingerIntegral_nhdsLT_one {P Q : Measure X} [SigmaFinite P]
    [IsFiniteMeasure Q] :
    Tendsto (fun α : ℝ ↦ hellingerIntegral α P Q) (𝓝[<] 1)
      (𝓝 (∫⁻ x, P.rnDeriv Q x ∂Q)) :=
  (tendsto_lintegral_rpow_nhdsLT_one (P.measurable_rnDeriv Q).aemeasurable).congr'
    (eventually_mem_nhdsWithin.mono fun _ hα ↦
      (hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα)).symm)

/-- As the order decreases to zero, the Hellinger integral of finite measures `P` and `Q` tends to
the `Q`-mass of the set where the density `dP/dQ` is positive. -/
theorem tendsto_hellingerIntegral_nhdsGT_zero {P Q : Measure X} [IsFiniteMeasure P]
    [IsFiniteMeasure Q] :
    Tendsto (fun α : ℝ ↦ hellingerIntegral α P Q) (𝓝[>] 0) (𝓝 (Q {x | 0 < P.rnDeriv Q x})) := by
  have hm := P.measurable_rnDeriv Q
  have hlim : Tendsto (fun α : ℝ ↦ ∫⁻ x, P.rnDeriv Q x ^ α ∂Q) (𝓝[>] 0)
      (𝓝 (∫⁻ x, {x | 0 < P.rnDeriv Q x}.indicator 1 x ∂Q)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun x ↦ 1 + P.rnDeriv Q x)
      (.of_forall fun α ↦ hm.pow_const α) ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
      exact ae_of_all _ fun x ↦ (ENNReal.rpow_le_rpow le_add_self hα.1.le).trans
        (ENNReal.rpow_le_self_of_one_le le_self_add hα.2.le)
    · rw [lintegral_add_left measurable_const, lintegral_one]
      exact ENNReal.add_ne_top.mpr ⟨measure_ne_top Q univ, (P.lintegral_rnDeriv_lt_top Q).ne⟩
    · filter_upwards [P.rnDeriv_lt_top Q] with x hx
      rcases eq_or_ne (P.rnDeriv Q x) 0 with h0 | h0
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with α hα
        simp [h0, ENNReal.zero_rpow_of_pos hα]
      · have h := (ENNReal.continuous_const_rpow _ h0 hx.ne).tendsto 0
        simpa [indicator, pos_iff_ne_zero, h0] using h.mono_left nhdsWithin_le_nhds
  rw [lintegral_indicator_one (measurableSet_lt measurable_const hm)] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α hα
  exact (hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα.2)).symm

/-- Continuity of the Hellinger integral at the positive orders. The other orders reduce to these by
the skew symmetry `hellingerIntegral_one_sub`. -/
private lemma continuousOn_hellingerIntegral_of_pos {P Q : Measure X} [SigmaFinite P]
    [SigmaFinite Q] :
    ContinuousOn (fun α : ℝ ↦ hellingerIntegral α P Q)
      {α : ℝ | 0 < α ∧ (α ≠ 1 ∨ P ≪ Q) ∧ hellingerIntegral α P Q ≠ ∞} := by
  have heq : EqOn (fun α : ℝ ↦ hellingerIntegral α P Q) (fun α ↦ ∫⁻ x, P.rnDeriv Q x ^ α ∂Q)
      {α : ℝ | 0 < α ∧ (α ≠ 1 ∨ P ≪ Q) ∧ hellingerIntegral α P Q ≠ ∞} := by
    rintro α ⟨-, h, hfin⟩
    refine hellingerIntegral_eq_lintegral_rnDeriv_rpow ?_
    by_contra! hn
    exact hfin (hellingerIntegral_eq_top_of_not_absolutelyContinuous
      (hn.1.lt_of_ne' (h.resolve_right hn.2)) hn.2)
  refine ContinuousOn.congr ?_ heq
  exact (P.measurable_rnDeriv Q).aemeasurable.continuousOn_lintegral_rpow.mono
    fun α hα ↦ ⟨hα.1, (heq hα).symm.trans_ne hα.2.2⟩

/-- The Hellinger integral is a continuous function of the order on the set of real orders at which
it is finite, the order `1` being excluded unless `P ≪ Q` and the order `0` unless `Q ≪ P`. If `Q`
is finite, the left limit at `1` is the mass of the part of `P` absolutely continuous with respect
to `Q` (`TauCeti.tendsto_hellingerIntegral_nhdsLT_one`), while the value at `1` is the mass of
`P`. -/
theorem continuousOn_hellingerIntegral {P Q : Measure X} [SigmaFinite P] [SigmaFinite Q] :
    ContinuousOn (fun α : ℝ ↦ hellingerIntegral α P Q)
      {α : ℝ | (α ≠ 0 ∨ Q ≪ P) ∧ (α ≠ 1 ∨ P ≪ Q) ∧ hellingerIntegral α P Q ≠ ∞} := by
  intro α hα
  rcases lt_or_ge 0 α with hα₀ | hα₀
  · refine (continuousOn_hellingerIntegral_of_pos α ⟨hα₀, hα.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hα₀)] with β hβ hβ₀
      using ⟨hβ₀, hβ.2⟩
  · -- At the orders below `1`, use the positive orders `1 - β` for the exchanged measures.
    have hcont : ContinuousOn (fun β : ℝ ↦ hellingerIntegral β P Q)
        {β : ℝ | β < 1 ∧ (β ≠ 0 ∨ Q ≪ P) ∧ hellingerIntegral β P Q ≠ ∞} := by
      refine ((continuousOn_hellingerIntegral_of_pos (P := Q) (Q := P)).comp
        (continuousOn_const.sub continuousOn_id) fun β hβ ↦ ?_).congr
          fun β _ ↦ (hellingerIntegral_one_sub β Q P).symm
      exact ⟨sub_pos.mpr hβ.1, hβ.2.1.imp_left fun h ↦ by simpa using h,
        (hellingerIntegral_one_sub β Q P).trans_ne hβ.2.2⟩
    have hα₁ : α < 1 := hα₀.trans_lt zero_lt_one
    refine (hcont α ⟨hα₁, hα.1, hα.2.2⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hα₁)] with β hβ hβ₁
      using ⟨hβ₁, hβ.1, hβ.2.2⟩

end TauCeti
