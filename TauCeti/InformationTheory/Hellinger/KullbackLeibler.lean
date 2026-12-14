/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import TauCeti.InformationTheory.Hellinger.Integral
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.RenyiEntropy
import TauCeti.Topology.Algebra.Order.Field

/-!
# The Hellinger integral and Kullback–Leibler divergence near order one

Write `H α` for the Hellinger integral of order `α` of probability measures `P` and `Q`. As `α`
increases to one, the difference quotient `(H α - 1) / (α - 1)` tends to the Kullback–Leibler
divergence of `P` and `Q`, including when that divergence is infinite.

Below order one, `H α = ∫⁻ (dP/dQ) ^ α dQ`, so with `N = (1 - α)⁻¹` the difference quotient is
`N` times the sum of the Rényi entropy of `P` relative to `Q` at dimension `N` and the mass of
`P`. Its limit as `N` tends to infinity is
`TauCeti.tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy`.

## References

* T. van Erven and P. Harremoës, *Rényi divergence and Kullback–Leibler divergence*,
  IEEE Trans. Inform. Theory 60 (2014), arXiv:1206.2459, proof of Theorem 5.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti

variable {X : Type*} [MeasurableSpace X] {P Q : Measure X}

/-- As the order increases to one, the difference quotient at one of the Hellinger integral of
probability measures tends to their Kullback–Leibler divergence, which may be infinite. -/
theorem tendsto_hellingerIntegral_sub_one_div_nhdsLT_one
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    Tendsto (fun α : ℝ ↦ ((((hellingerIntegral α P Q).toReal - 1) / (α - 1) : ℝ) : EReal))
      (𝓝[<] 1) (𝓝 (InformationTheory.klDiv P Q : EReal)) := by
  have h := tendsto_mul_renyiEntropy_add_measureReal_univ_nhds_boltzmannEntropy
    (m := Q) (μ := P) (A := univ) (by simp) (by finiteness)
  rw [← klDiv_eq_boltzmannEntropy_of_measure_univ_eq (by simp)] at h
  have hN : Tendsto (fun α : ℝ ↦ (1 - α)⁻¹) (𝓝[<] 1) atTop := by
    simpa using (tendsto_inv_pow_sub_nhdsLT_iff (a := (1 : ℝ)) (k := 1)).2 one_ne_zero
  refine (h.comp hN).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with α hα
  have hN1 : 1 < (1 - α)⁻¹ := (one_lt_inv₀ (sub_pos.2 hα.2)).2 (sub_lt_self _ hα.1)
  have hfinite := (hellingerIntegral_lt_top (P := P) (Q := Q) hα.1.le hα.2.le).ne
  rw [Function.comp_apply, renyiEntropy_eq_neg_lintegral_rpow hN1, inv_inv, sub_sub_cancel,
    ← hellingerIntegral_eq_lintegral_rnDeriv_rpow (.inl hα.2), ← EReal.coe_ennreal_toReal hfinite,
    probReal_univ]
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.2 hα.2.ne
  have hα1' : 1 - α ≠ 0 := sub_ne_zero.2 hα.2.ne'
  norm_cast
  field_simp
  ring

end TauCeti
