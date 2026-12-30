/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Basic
public import TauCeti.Analysis.CompletelyMonotone.Laplace.TailFunction
public import TauCeti.Probability.Distributions.Sibuya.Basic
public import TauCeti.Probability.Renewal.Lattice.Basic
public import TauCeti.Probability.Renewal.Measure
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Multichoose
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.RingTheory.Binomial

/-!
# Renewal processes with Sibuya gaps

For the Sibuya law of parameter `α`, with generating function `1 - (1 - z) ^ α`, the renewal measure
`U = ∑ₙ F^{∗n}` has generating function `(1 - z) ^ (-α)`. Hence `U({n})` is the multiset coefficient
`Ring.multichoose α n = Γ(n + α) / (Γ(α) n!)`, and `U([0, n]) = Γ(n + 1 + α) / (Γ(1 + α) n!)`.

For `0 < α < 1` the gap tail `x ↦ F((x, ∞))` is regularly varying with index `-α`, so the gaps
have infinite mean, and the exact masses give the strong renewal asymptotic
`n U({n}) F((n, ∞)) → sin(πα) / π`. This holds for every `0 < α < 1`. For a general gap law with
such a tail the asymptotic is a theorem for `α > 1/2` and can fail for `α ≤ 1/2`.

## Main results

* `TauCeti.Probability.renewalMeasure_sibuyaMeasure_singleton`: the renewal masses on `ℕ`.
* `TauCeti.Probability.renewalMeasure_map_natCast_sibuyaMeasure_real_singleton` and
  `TauCeti.Probability.renewalMeasure_map_natCast_sibuyaMeasure_real_Iic`: the renewal masses and
  the cumulative renewal masses on `ℝ≥0`, as multiset coefficients. The same names with the suffix
  `_eq_Gamma_div` give the Gamma quotients.
* `TauCeti.Probability.isRegularlyVarying_tailFn_map_natCast_sibuyaMeasure`: regular variation of
  the gap tail.
* `TauCeti.Probability.isGreatest_isLatticeSpan_map_natCast_sibuyaMeasure`: the greatest lattice
  span is `1`.
* `TauCeti.Probability.tendsto_mul_renewalMeasure_map_natCast_sibuyaMeasure`: the strong renewal
  asymptotic.

## References

* M. Sibuya, *Generalized hypergeometric, digamma and trigamma distributions*, Annals of the
  Institute of Statistical Mathematics 31 (1979), 373–390.
* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*, Electronic
  Journal of Probability 24 (2019), for the strong renewal theorem and its failure for `α ≤ 1/2`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace TauCeti

namespace Probability

variable {α : ℝ}

/-! ### Renewal masses -/

/-- The renewal recursion for the coefficients of `(1 - z) ^ (-α)`, decomposed at the first gap. -/
private theorem sum_sibuyaWeightReal_mul_multichoose (α : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), sibuyaWeightReal α (j + 1) * _root_.Ring.multichoose α (n - j) =
      _root_.Ring.multichoose α (n + 1) := by
  have h := Ring.add_multichoose_eq (n + 1) (Commute.neg_left (Commute.refl α))
  rw [neg_add_cancel, _root_.Ring.multichoose_zero_succ,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ'] at h
  simp only [Nat.add_sub_add_right, _root_.Ring.multichoose_zero_right, one_mul, Nat.sub_zero] at h
  simp only [sibuyaWeightReal_of_ne_zero α (Nat.succ_ne_zero _), neg_mul, Finset.sum_neg_distrib]
  linarith

/-- **The renewal masses of Sibuya gaps**, on `ℕ`: `U({n})` is the coefficient of `z ^ n` in
`(1 - z) ^ (-α)`. -/
theorem renewalMeasure_sibuyaMeasure_singleton (hα : α ∈ Icc 0 1) (n : ℕ) :
    (sibuyaMeasure α).renewalMeasure {n} = ENNReal.ofReal (_root_.Ring.multichoose α n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [Measure.renewalMeasure_eq_dirac_add_conv, _root_.add_apply,
    Measure.conv_apply_singleton_nat]
  rcases n with _ | n
  · simp
  have hterm : ∀ j ∈ Finset.range (n + 1),
      sibuyaMeasure α {j + 1} * (sibuyaMeasure α).renewalMeasure {n + 1 - (j + 1)} =
        ENNReal.ofReal (sibuyaWeightReal α (j + 1) * _root_.Ring.multichoose α (n - j)) := by
    intro j _
    rw [Nat.add_sub_add_right, ih (n - j) (by omega), sibuyaMeasure_singleton,
      ENNReal.ofReal_mul (sibuyaWeightReal_nonneg hα _)]
  rw [Finset.sum_range_succ', Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
    mul_nonneg (sibuyaWeightReal_nonneg hα _) (Real.multichoose_nonneg hα.1 _),
    sum_sibuyaWeightReal_mul_multichoose]
  simp

/-- The renewal measure of Sibuya gaps on `ℝ≥0` is the image of the one on `ℕ`. -/
private theorem renewalMeasure_map_natCast_sibuyaMeasure (α : ℝ) :
    ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0)).renewalMeasure =
      (sibuyaMeasure α).renewalMeasure.map (Nat.cast : ℕ → ℝ≥0) :=
  (Measure.map_renewalMeasure (sibuyaMeasure α) (Nat.castAddMonoidHom ℝ≥0)
    (measurable_of_countable _)).symm

/-- The renewal masses of Sibuya gaps at the integers, as multiset coefficients. -/
theorem renewalMeasure_map_natCast_sibuyaMeasure_real_singleton (hα : α ∈ Icc 0 1) (n : ℕ) :
    ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0)).renewalMeasure.real {(n : ℝ≥0)} =
      _root_.Ring.multichoose α n := by
  have hpre : (Nat.cast : ℕ → ℝ≥0) ⁻¹' {(n : ℝ≥0)} = {n} := by
    ext k
    simp
  rw [renewalMeasure_map_natCast_sibuyaMeasure,
    map_measureReal_apply (measurable_of_countable _) (measurableSet_singleton _), hpre,
    measureReal_def, renewalMeasure_sibuyaMeasure_singleton hα,
    ENNReal.toReal_ofReal (Real.multichoose_nonneg hα.1 n)]

/-- The cumulative renewal masses of Sibuya gaps, as multiset coefficients. -/
theorem renewalMeasure_map_natCast_sibuyaMeasure_real_Iic (hα : α ∈ Icc 0 1) (n : ℕ) :
    ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0)).renewalMeasure.real (Iic (n : ℝ≥0)) =
      _root_.Ring.multichoose (α + 1) n := by
  have hpre : (Nat.cast : ℕ → ℝ≥0) ⁻¹' Iic (n : ℝ≥0) = (Finset.range (n + 1) : Set ℕ) := by
    ext k
    simp
  rw [renewalMeasure_map_natCast_sibuyaMeasure,
    map_measureReal_apply (measurable_of_countable _) measurableSet_Iic, hpre, measureReal_def,
    ← sum_measure_singleton]
  simp only [renewalMeasure_sibuyaMeasure_singleton hα]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ Real.multichoose_nonneg hα.1 k,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun k _ ↦ Real.multichoose_nonneg hα.1 k),
    Ring.add_multichoose_eq n (Commute.one_right α),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

/-- For `0 < α ≤ 1`, the renewal masses of Sibuya gaps are `U({n}) = Γ(n + α) / (Γ(α) n!)`. -/
theorem renewalMeasure_map_natCast_sibuyaMeasure_real_singleton_eq_Gamma_div (hα : α ∈ Ioc 0 1)
    (n : ℕ) :
    ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0)).renewalMeasure.real {(n : ℝ≥0)} =
      Real.Gamma (n + α) / (Real.Gamma α * n.factorial) := by
  rw [renewalMeasure_map_natCast_sibuyaMeasure_real_singleton ⟨hα.1.le, hα.2⟩,
    Real.multichoose_eq_Gamma_div (Real.ne_neg_natCast_of_pos hα.1), add_comm α]

/-- The cumulative renewal masses of Sibuya gaps are `U([0, n]) = Γ(n + 1 + α) / (Γ(1 + α) n!)`. -/
theorem renewalMeasure_map_natCast_sibuyaMeasure_real_Iic_eq_Gamma_div (hα : α ∈ Icc 0 1) (n : ℕ) :
    ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0)).renewalMeasure.real (Iic (n : ℝ≥0)) =
      Real.Gamma (n + 1 + α) / (Real.Gamma (1 + α) * n.factorial) := by
  rw [renewalMeasure_map_natCast_sibuyaMeasure_real_Iic hα, Real.multichoose_eq_Gamma_div
    (Real.ne_neg_natCast_of_pos (add_pos_of_nonneg_of_pos hα.1 one_pos)), add_comm α 1,
    add_right_comm, add_comm 1 (n : ℝ)]

/-! ### The gap tail -/

/-- The tail function of the Sibuya law at `x ≥ 0`. -/
theorem tailFn_map_natCast_sibuyaMeasure (hα : α ∈ Ioc 0 1) {x : ℝ} (hx : 0 ≤ x) :
    tailFn ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0)) x =
      _root_.Ring.multichoose (1 - α) ⌊x⌋₊ := by
  rw [tailFn_map_natCast _ hx, sibuyaMeasure_real_Ioi hα]

/-- The tail of the Sibuya law is asymptotic to `x ^ (-α) / Γ(1 - α)`. For `α = 1` it vanishes from
`1` on, and the limit is `0` since Mathlib sets `Γ(0) = 0`. -/
theorem tendsto_tailFn_map_natCast_sibuyaMeasure_div_rpow (hα : α ∈ Ioc 0 1) :
    Tendsto (fun x ↦ tailFn ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0)) x / x ^ (-α)) atTop
      (𝓝 (Real.Gamma (1 - α))⁻¹) := by
  have h := Real.tendsto_multichoose_div_natCast_rpow (1 - α)
  rw [sub_sub_cancel_left] at h
  refine (((isRegularlyVarying_rpow (-α)).tendsto_comp_natFloor_div_iff
    ⟨0, by fun_prop⟩).2 h).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  rw [tailFn_map_natCast_sibuyaMeasure hα hx]

/-- For `0 < α < 1`, the tail of the Sibuya law is regularly varying with index `-α`. -/
theorem isRegularlyVarying_tailFn_map_natCast_sibuyaMeasure (hα : α ∈ Ioo 0 1) :
    IsRegularlyVarying (-α) (tailFn ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0))) :=
  (isRegularlyVarying_rpow (-α)).of_tendsto_div
    (tendsto_tailFn_map_natCast_sibuyaMeasure_div_rpow ⟨hα.1, hα.2.le⟩)
    (inv_pos.2 (Real.Gamma_pos_of_pos (sub_pos.2 hα.2)))

/-- For `0 < α`, the greatest lattice span of the Sibuya law is `1`. -/
theorem isGreatest_isLatticeSpan_map_natCast_sibuyaMeasure (hα : 0 < α) :
    IsGreatest {b | ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0)).IsLatticeSpan b} 1 := by
  have hcast : Measurable (Nat.cast : ℕ → ℝ≥0) := measurable_of_countable _
  refine Measure.IsLatticeSpan.isGreatest_of_measure_singleton_pos ⟨one_pos, ?_⟩ ?_
  · exact (ae_map_iff hcast.aemeasurable
      (countable_range fun n : ℕ ↦ (n : ℝ≥0) * 1).measurableSet).2
      (ae_of_all _ fun k ↦ ⟨k, mul_one _⟩)
  · rw [Measure.map_apply hcast (measurableSet_singleton 1)]
    refine lt_of_lt_of_le ?_ (measure_mono (singleton_subset_iff.2 (by simp : 1 ∈ _)))
    simpa using hα

/-! ### The strong renewal asymptotic -/

/-- **The strong renewal asymptotic for Sibuya gaps.** For every `0 < α ≤ 1`, the renewal masses and
the gap tail satisfy `n U({n}) F((n, ∞)) → sin(πα) / π`. For `α = 1` both sides vanish. -/
theorem tendsto_mul_renewalMeasure_map_natCast_sibuyaMeasure (hα : α ∈ Ioc 0 1) :
    Tendsto (fun n : ℕ ↦
      n * ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0)).renewalMeasure.real {(n : ℝ≥0)} *
        tailFn ((sibuyaMeasure α).map (Nat.cast : ℕ → ℝ≥0)) n) atTop
      (𝓝 (Real.sin (Real.pi * α) / Real.pi)) := by
  have h := (Real.tendsto_multichoose_div_natCast_rpow α).mul
    ((tendsto_tailFn_map_natCast_sibuyaMeasure_div_rpow hα).comp tendsto_natCast_atTop_atTop)
  have hconst : (Real.Gamma α)⁻¹ * (Real.Gamma (1 - α))⁻¹ =
      Real.sin (Real.pi * α) / Real.pi := by
    rw [← mul_inv, Real.Gamma_mul_Gamma_one_sub, inv_div]
  rw [hconst] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpow : (n : ℝ) ^ (α - 1) * (n : ℝ) ^ (-α) = (n : ℝ)⁻¹ := by
    rw [← Real.rpow_add hn', ← Real.rpow_neg_one]
    ring_nf
  rw [renewalMeasure_map_natCast_sibuyaMeasure_real_singleton ⟨hα.1.le, hα.2⟩, Function.comp_apply,
    div_mul_div_comm, hpow, div_inv_eq_mul]
  ring

end Probability

end TauCeti
