/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Meromorphic.LaurentSeries
import TauCeti.Analysis.Complex.Laurent.MeromorphicGerm
import TauCeti.Analysis.Complex.Laurent.Expansion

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
  have hf : MeromorphicAt f 0 := coe_mem_meromorphicGerms.1 (hφ ▸ φ.property)
  obtain ⟨R, hR, hanalytic⟩ := Metric.mem_nhdsWithin_iff.mp hf.eventually_analyticAt
  have hd : DifferentiableOn ℂ f
      (Metric.eball 0 (ENNReal.ofReal R) \ Metric.closedBall 0 0) := by
    intro q hq
    apply (hanalytic ?_).differentiableAt.differentiableWithinAt
    simpa only [Metric.eball_ofReal, Metric.closedBall_zero, Set.mem_sdiff, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_singleton_iff] using hq
  obtain ⟨ρ, hcoeff, hρ, hρR⟩ :=
    ((eventually_coeff_laurentSeries_eq_circleLaurentCoeff hφ).and
      (Ioo_mem_nhdsGT hR)).exists
  have hseries := hd.hasLaurentSeriesOnAnnulus le_rfl hρ
    ((ENNReal.ofReal_lt_ofReal_iff hR).mpr hρR)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hR),
    self_mem_nhdsWithin] with q hqR hq0
  have hq : q ∈ Metric.eball 0 (ENNReal.ofReal R) \ Metric.closedBall 0 0 := by
    simpa only [Metric.eball_ofReal, Metric.closedBall_zero, Set.mem_sdiff,
      Set.mem_compl_iff, Set.mem_singleton_iff] using And.intro hqR hq0
  simpa only [← hcoeff, sub_zero, smul_eq_mul, mul_comm] using hseries.hasSum hq

/-- The sum of a meromorphic germ's Laurent expansion represents the original punctured germ. -/
theorem coe_eq_laurentSeries_tsum (φ : meromorphicGerms ℂ 0) :
    (φ : Filter.Germ (𝓝[≠] (0 : ℂ)) ℂ) =
      (fun q : ℂ => ∑' n : ℤ, (laurentSeries 0 φ).coeff n * q ^ n) := by
  obtain ⟨f, hf, rfl⟩ := exists_mk φ
  rw [coe_mk, Germ.coe_eq]
  exact (eventually_hasSum_laurentSeries (coe_mk f hf)).mono fun q hq => hq.tsum_eq.symm

end TauCeti.meromorphicGerms
