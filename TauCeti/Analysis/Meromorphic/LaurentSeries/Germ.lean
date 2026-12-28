/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.Analysis.Meromorphic.LaurentSeries
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Convergence of the Laurent expansion of a meromorphic germ

Over a nontrivially normed field, the formal expansion `meromorphicGerms.laurentSeries` of a
meromorphic germ at any centre converges on a punctured neighbourhood to any representative
(`eventually_hasSum_laurentSeries`). Its sum represents the germ (`coe_eq_laurentSeries_tsum`).
Multiplying by an inverse coordinate power shifts the indices of a convergent Taylor series.

## References

* Jiří Lebl, *Guide to Cultivating Complex Analysis*, version 1.10 (2026), §4.4,
  Theorem 4.4.2 (the classical complex Laurent expansion).
-/

public noncomputable section

open Filter Function HahnSeries Topology

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {a : 𝕜}

/-- The Laurent expansion converges to any representative of its meromorphic germ near its
centre, away from the puncture. -/
theorem eventually_hasSum_laurentSeries {φ : meromorphicGerms 𝕜 a} {f : 𝕜 → 𝕜}
    (hφ : (φ : Filter.Germ (𝓝[≠] a) 𝕜) = f) :
    ∀ᶠ z in 𝓝[≠] a,
      HasSum (fun n : ℤ => (laurentSeries a φ).coeff n * (z - a) ^ n) (f z) := by
  obtain ⟨N, g, ⟨s, hs⟩, hg⟩ := exists_eq_inv_pow_mul φ
  have hfg : f =ᶠ[𝓝[≠] a] fun z ↦ ((z - a) ^ N)⁻¹ * g z :=
    Germ.coe_eq.1 (hφ.symm.trans hg)
  filter_upwards [nhdsWithin_le_nhds hs.eventually_hasSum_sub, hfg, self_mem_nhdsWithin]
    with z hz hf (hza : z ≠ a)
  rw [hf, laurentSeries_eq hs.analyticAt hg]
  have hzero (j : ℤ) (hj : j < -(N : ℤ)) :
      (single (-(N : ℤ)) 1 * ofPowerSeries ℤ 𝕜 (taylorSeries g a)).coeff j * (z - a) ^ j = 0 := by
    rw [coeff_single_mul, one_mul, PowerSeries.coeff_coe,
      ite_eq_left (show j - -(N : ℤ) < 0 by omega), zero_mul]
  apply (hasSum_int_iff_natCast_sub hzero).mpr
  simp only [coeff_single_mul, one_mul, sub_neg_eq_add, sub_add_cancel,
    ofPowerSeries_apply_coeff]
  apply (hasSum_mul_zpow_natCast_sub_iff (sub_ne_zero.mpr hza) (N : ℤ)).mpr
  rw [zpow_natCast, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero N (sub_ne_zero.mpr hza)), one_mul]
  refine hz.congr_fun ?_
  intro n
  rw [hs.coeff_taylorSeries, FormalMultilinearSeries.apply_eq_prod_smul_coeff]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact mul_comm _ _

/-- The sum of a meromorphic germ's Laurent expansion represents the original punctured germ. -/
theorem coe_eq_laurentSeries_tsum (φ : meromorphicGerms 𝕜 a) :
    (φ : Filter.Germ (𝓝[≠] a) 𝕜) =
      (fun z : 𝕜 => ∑' n : ℤ, (laurentSeries a φ).coeff n * (z - a) ^ n) := by
  obtain ⟨f, hf, rfl⟩ := exists_mk φ
  rw [coe_mk, Germ.coe_eq]
  exact (eventually_hasSum_laurentSeries (coe_mk f hf)).mono fun z hz => hz.tsum_eq.symm

end TauCeti.meromorphicGerms
