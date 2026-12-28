/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CompletelyMonotone.Laplace.Tauberian
import TauCeti.Analysis.CompletelyMonotone.Laplace.Discrete
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.SpecialFunctions.Exp.Limits

/-!
# The Hardy–Littlewood–Karamata theorem for power series

Let `a n ≥ 0` be coefficients whose power series `∑ a n x ^ n` converges for `0 < x < 1`. The
Hardy–Littlewood–Karamata theorem says that the growth of the power series as `x ↑ 1` and the
growth of the partial sums `a 0 + ⋯ + a n` as `n → ∞` determine each other on the scale of
regularly varying functions. If `G` is measurable on a tail and regularly varying with index
`ρ > -1`, then for every real `c`,
`∑ a n x ^ n / G (1 / (1 - x)) → c` as `x ↑ 1` iff
`(a 0 + ⋯ + a n) / G n → c / Γ(1 + ρ)` as `n → ∞`.

We use the two directions of `TauCeti.IsRegularlyVarying.tendsto_laplaceTransform_inv_div_iff`,
namely `TauCeti.IsRegularlyVarying.tendsto_massFunction_div` and
`TauCeti.IsRegularlyVarying.tendsto_laplaceTransform_inv_div`, for the measure
`∑ a n δ_n` on `ℝ≥0`, whose Laplace transform at `t > 0` is the power series at `e^{-t}`
and whose mass function at `y ≥ 0` is the partial sum up to `⌊y⌋₊`. Measurability of `G` enters
through the uniform convergence theorem,
which lets `G` be compared at `1 / (1 - e^{-1/y})` and at `y`, and at `⌊y⌋₊` and at `y`.

## Main results

* `TauCeti.IsRegularlyVarying.tendsto_tsum_mul_pow_div`: the Abelian implication for any index.
* `TauCeti.IsRegularlyVarying.tendsto_tsum_mul_pow_div_iff`: the theorem for a regularly varying
  normalisation `G` of index `ρ > -1`, measurable on a tail.
* `TauCeti.tendsto_tsum_mul_pow_div_iff`: the theorem for the normalisation `x ^ ρ L x` with
  `L` slowly varying and measurable on a tail.

## References

* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009,
  Theorem VI.13, p. 435.
* J. Korevaar, *Tauberian Theory: A Century of Developments*, Grundlehren der mathematischen
  Wissenschaften 329, Springer, 2004, Theorem I.7.4, p. 16, and Theorem IV.8.1, p. 193.
-/

public section

open Asymptotics Filter Real Set Topology

namespace TauCeti

variable {a : ℕ → ℝ}

variable {ρ : ℝ} {G : ℝ → ℝ} {d : ℝ}

/-- Transfer the normalized power series limit to the Laplace transform. -/
private theorem IsRegularlyVarying.tendsto_tsum_mul_pow_div_iff_laplaceTransform
    (hGm : ∃ b : ℝ, Measurable fun t : Ici b ↦ G t) (hG : IsRegularlyVarying ρ G)
    (ha : ∀ n, 0 ≤ a n) :
    Tendsto (fun x ↦ (∑' n, a n * x ^ n) / G (1 - x)⁻¹) (𝓝[<] 1) (𝓝 d) ↔
      Tendsto (fun y ↦ laplaceTransform (powerSeriesMeasure a) y⁻¹ / G y) atTop (𝓝 d) := by
  have hequiv : (fun y ↦ G (1 - exp (-y⁻¹))⁻¹) ~[atTop] G := isEquivalent_of_tendsto_one <| by
    simpa [Pi.div_def] using hG.tendsto_comp_div_of_tendsto_div hGm one_pos tendsto_id
      tendsto_inv_one_sub_exp_neg_inv_div_atTop
  rw [← map_exp_neg_inv_atTop, tendsto_map'_iff]
  simp only [laplaceTransform_powerSeriesMeasure ha]
  exact (IsEquivalent.refl.div hequiv).tendsto_nhds_iff

/-- Transfer the normalized partial sum limit to the mass function. -/
private theorem IsRegularlyVarying.tendsto_massFunction_powerSeriesMeasure_div_iff
    (hGm : ∃ b : ℝ, Measurable fun t : Ici b ↦ G t) (hG : IsRegularlyVarying ρ G)
    (ha : ∀ n, 0 ≤ a n) :
    Tendsto (fun y ↦ massFunction (powerSeriesMeasure a) y / G y) atTop (𝓝 d) ↔
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a k) / G n) atTop (𝓝 d) := by
  rw [← hG.tendsto_comp_natFloor_div_iff hGm]
  refine tendsto_congr' ?_
  filter_upwards [eventually_ge_atTop 0] with y hy
  rw [massFunction_powerSeriesMeasure ha hy]

/-- **Abelian theorem for power series.** For nonnegative coefficients and a regularly varying
normalisation measurable on a tail, convergence of the normalized partial sums gives the
power series limit with the factor `Γ(1 + ρ)`. -/
theorem IsRegularlyVarying.tendsto_tsum_mul_pow_div
    (hGm : ∃ b : ℝ, Measurable fun t : Ici b ↦ G t) (hG : IsRegularlyVarying ρ G)
    (ha : ∀ n, 0 ≤ a n)
    (h : Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a k) / G n) atTop (𝓝 d)) :
    Tendsto (fun x ↦ (∑' n, a n * x ^ n) / G (1 - x)⁻¹) (𝓝[<] 1) (𝓝 (d * Gamma (1 + ρ))) :=
  (hG.tendsto_tsum_mul_pow_div_iff_laplaceTransform hGm ha).2 <|
    hG.tendsto_laplaceTransform_inv_div <|
      (hG.tendsto_massFunction_powerSeriesMeasure_div_iff hGm ha).2 h

/-- **The Hardy–Littlewood–Karamata theorem.** Let `a n ≥ 0` with `∑ a n x ^ n` convergent for
`0 < x < 1`, and let `G` be measurable on a tail and regularly varying with index `ρ > -1`.
Then, for every real `c`, `∑ a n x ^ n / G (1 / (1 - x)) → c` as `x ↑ 1` iff
`(a 0 + ⋯ + a n) / G n → c / Γ(1 + ρ)` as `n → ∞`. -/
theorem IsRegularlyVarying.tendsto_tsum_mul_pow_div_iff
    (hGm : ∃ b : ℝ, Measurable fun t : Ici b ↦ G t) (hG : IsRegularlyVarying ρ G)
    (hρ : -1 < ρ) (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n ↦ a n * x ^ n) (c : ℝ) :
    Tendsto (fun x ↦ (∑' n, a n * x ^ n) / G (1 - x)⁻¹) (𝓝[<] 1) (𝓝 c) ↔
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a k) / G n) atTop
        (𝓝 (c / Gamma (1 + ρ))) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · apply (hG.tendsto_massFunction_powerSeriesMeasure_div_iff hGm ha).1
    refine hG.tendsto_massFunction_div ?_
      ((hG.tendsto_tsum_mul_pow_div_iff_laplaceTransform hGm ha).1 h)
    intro t ht
    exact (integrable_exp_neg_mul_powerSeriesMeasure_iff ha t).2
      (hsum _ ⟨exp_pos _, Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht)⟩)
  · simpa only [div_mul_cancel₀ c (Gamma_pos_of_pos (by linarith : 0 < 1 + ρ)).ne'] using
      hG.tendsto_tsum_mul_pow_div hGm ha h

/-- **The Hardy–Littlewood–Karamata theorem for power series.** Let `a n ≥ 0` with `∑ a n x ^ n`
convergent for `0 < x < 1`, let `ρ > -1`, and let `L` be measurable on a tail and slowly varying.
Then, for every real `c`, `∑ a n x ^ n / ((1 - x) ^ (-ρ) L (1 / (1 - x))) → c` as `x ↑ 1` iff
`(a 0 + ⋯ + a n) / (n ^ ρ L n) → c / Γ(1 + ρ)` as `n → ∞`. -/
theorem tendsto_tsum_mul_pow_div_iff (ha : ∀ n, 0 ≤ a n)
    (hsum : ∀ x ∈ Ioo (0 : ℝ) 1, Summable fun n ↦ a n * x ^ n) {ρ : ℝ} (hρ : -1 < ρ)
    {L : ℝ → ℝ} (hLm : ∃ b : ℝ, Measurable fun t : Ici b ↦ L t)
    (hL : IsRegularlyVarying 0 L) (c : ℝ) :
    Tendsto (fun x ↦ (∑' n, a n * x ^ n) / ((1 - x) ^ (-ρ) * L (1 - x)⁻¹)) (𝓝[<] 1) (𝓝 c) ↔
      Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), a k) / ((n : ℝ) ^ ρ * L n)) atTop
        (𝓝 (c / Gamma (1 + ρ))) := by
  have hG : IsRegularlyVarying ρ fun x ↦ x ^ ρ * L x := by
    simpa using (isRegularlyVarying_rpow ρ).mul hL
  obtain ⟨b, hb⟩ := hLm
  have hm : Measurable (fun t : Ici b ↦ (t : ℝ) ^ ρ * L t) :=
    (show Measurable (fun t : Ici b ↦ (t : ℝ) ^ ρ) by fun_prop).mul hb
  rw [← hG.tendsto_tsum_mul_pow_div_iff ⟨b, hm⟩ hρ ha hsum c]
  refine tendsto_congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  rw [inv_rpow (sub_pos.2 hx.2).le, rpow_neg (sub_pos.2 hx.2).le]

end TauCeti
