/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Meromorphic.LaurentSeries
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Convergence of the Laurent expansion of a meromorphic germ

The formal expansion `meromorphicGerms.laurentSeries` of a germ at `0 : ℂ` converges on a
punctured neighbourhood to any representative (`eventually_hasSum_laurentSeries`). Its sum
therefore represents the germ (`coe_eq_laurentSeries_tsum`).

## References

* Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10 (2026), §4.4,
  Theorem 4.4.2 (existence and uniqueness of the Laurent series).
-/

public noncomputable section

open Filter Topology

namespace TauCeti.meromorphicGerms

/-- The Laurent expansion converges to any representative of its meromorphic germ near zero,
away from the puncture. -/
theorem eventually_hasSum_laurentSeries {φ : meromorphicGerms ℂ 0} {f : ℂ → ℂ}
    (hφ : (φ : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) = f) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ),
      HasSum (fun n : ℤ => (laurentSeries 0 φ).coeff n * q ^ n) (f q) := by
  obtain ⟨N, h, hh, he⟩ := exists_eq_inv_pow_mul φ
  obtain ⟨R, hR, hball⟩ := hh.exists_ball_analyticOnNhd
  have heq := Germ.coe_eq.mp (hφ.symm.trans he)
  have hballmem : Metric.ball (0 : ℂ) R ∈ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hR)
  filter_upwards [heq, hballmem,
    self_mem_nhdsWithin] with q hq hqR hq0
  have hqne : q ≠ 0 := by simpa using hq0
  rw [hq, sub_zero]
  have hvanish : ∀ j < -(N : ℤ), (laurentSeries 0 φ).coeff j * q ^ j = 0 := by
    intro j hj
    rw [laurentSeries_eq hh he, HahnSeries.coeff_single_mul, one_mul,
      PowerSeries.coeff_coe]
    have hjN : j - -(N : ℤ) < 0 := by omega
    rw [ite_eq_left hjN, zero_mul]
  apply (TauCeti.hasSum_int_iff_natCast_sub hvanish).mpr
  apply (TauCeti.hasSum_mul_zpow_natCast_sub_iff hqne (N : ℤ)).mpr
  have hsum := Complex.hasSum_taylorSeries_on_ball hball.differentiableOn hqR
  have htarget : ((q ^ N)⁻¹ * h q) * q ^ (N : ℤ) = h q := by
    rw [zpow_natCast]
    field_simp
  rw [htarget]
  convert hsum using 1
  funext n
  rw [laurentSeries_eq hh he, HahnSeries.coeff_single_mul, one_mul]
  have hn : (n : ℤ) - N - -(N : ℤ) = n := by omega
  rw [hn, LaurentSeries.coeff_coe_powerSeries,
    hh.coeff_taylorSeries_eq_iteratedDeriv_div]
  simp only [sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

/-- The sum of a meromorphic germ's Laurent expansion represents the original punctured germ. -/
theorem coe_eq_laurentSeries_tsum (φ : meromorphicGerms ℂ 0) :
    (φ : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) =
      (fun q : ℂ => ∑' n : ℤ, (laurentSeries 0 φ).coeff n * q ^ n) := by
  obtain ⟨f, hf, rfl⟩ := exists_mk φ
  rw [coe_mk, Germ.coe_eq]
  exact (eventually_hasSum_laurentSeries (coe_mk f hf)).mono fun q hq => hq.tsum_eq.symm

end TauCeti.meromorphicGerms
