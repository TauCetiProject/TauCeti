/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/

module

public import TauCeti.Analysis.Meromorphic.LaurentSeries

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
  let shift : ℕ → ℤ := fun n ↦ (n : ℤ) - N
  have hinj : Injective shift := fun m n h ↦ by
    dsimp [shift] at h
    omega
  refine (hinj.hasSum_iff (fun k hk ↦ ?_)).mp ?_
  · rw [coeff_single_mul, one_mul, ofPowerSeries_apply,
      embDomain_notin_image_support, zero_mul]
    rintro ⟨n, -, hn⟩
    -- The coefficient can be nonzero only at a shifted natural index.
    have hindex : (n : ℤ) = k - -(N : ℤ) := hn
    exact hk ⟨n, by dsimp [shift]; omega⟩
  · refine (hz.mul_left ((z - a) ^ N)⁻¹).congr_fun ?_
    intro n
    have hindex : shift n - -(N : ℤ) = (n : ℤ) := by simp [shift]
    simp only [Function.comp_apply, coeff_single_mul, one_mul, hindex,
      ofPowerSeries_apply_coeff, hs.coeff_taylorSeries,
      FormalMultilinearSeries.apply_eq_prod_smul_coeff, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    rw [zpow_natCast_sub_natCast₀ (sub_ne_zero.mpr hza), div_eq_mul_inv]
    ac_rfl

/-- The sum of a meromorphic germ's Laurent expansion represents the original punctured germ. -/
theorem coe_eq_laurentSeries_tsum (φ : meromorphicGerms 𝕜 a) :
    (φ : Filter.Germ (𝓝[≠] a) 𝕜) =
      (fun z : 𝕜 => ∑' n : ℤ, (laurentSeries a φ).coeff n * (z - a) ^ n) := by
  obtain ⟨f, hf, rfl⟩ := exists_mk φ
  rw [coe_mk, Germ.coe_eq]
  exact (eventually_hasSum_laurentSeries (coe_mk f hf)).mono fun z hz => hz.tsum_eq.symm

end TauCeti.meromorphicGerms
