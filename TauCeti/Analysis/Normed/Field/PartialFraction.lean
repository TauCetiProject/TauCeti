/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.FunctionSeries
import TauCeti.Analysis.Normed.Group.NearbyNorm

/-!
# Partial-fraction sums: continuity and locally uniform convergence

A finite sum of partial fractions `∑_{k ∈ s} (z - β_k)⁻¹ • b_k`, with coefficients in a normed
space over a normed field, is continuous at every point that is none of its poles
(`Finset.continuousAt_sum_sub_inv_smul`). At distance at least `δ > 0` from the poles its norm is at
most the sum of the norms of the coefficients divided by `δ` (`TauCeti.norm_sum_div_sub_le`).

A partial-fraction series whose poles come in pairs `± a i` can be summed pairwise. Over any
normed field, the paired term `1 / (z - a) + 1 / (z + a) = 2 z / (z² - a²)` is `O(‖a‖⁻²)`
uniformly for `z` in a bounded set (`TauCeti.norm_one_div_sub_add_one_div_add_le`). So for any
family of poles `a i` in a complete normed field that are nonzero for all but finitely many `i`
and satisfy `∑ ‖a i‖⁻² < ∞`, the paired series converges uniformly on bounded sets and hence
locally uniformly on the whole field, even with coefficients of norm at most one. The series
of squared reciprocals `∑ 1 / (z - a i)²` also converges locally uniformly under these pole
assumptions. In both series the terms at the poles take their totalized values. The pairing is
essential for the first powers: for `a n = n + 1` the one-sided series `∑ 1 / (z - a n)` diverges.

## Main results

* `Finset.continuousAt_sum_sub_inv_smul`: continuity of a finite partial-fraction sum away from
  its poles.
* `TauCeti.norm_sum_div_sub_le`: a finite sum `∑ i ∈ Z, a i / (s - x i)` whose poles with nonzero
  coefficient are at distance at least `δ > 0` from `s` has norm at most `(∑ i ∈ Z, ‖a i‖) / δ`.
* `TauCeti.norm_one_div_sub_add_one_div_add_le`: the bound `4 R / ‖a‖²` on the paired term.
* `TauCeti.hasSumUniformlyOn_of_norm_le_inv_sq`: an inverse-square majorant test for uniform
  convergence on bounded sets.
* `TauCeti.hasSumUniformlyOn_mul_one_div_sub_add_one_div_add`: uniform convergence on bounded sets
  of weighted paired series with cofinitely nonzero, inverse-square summable poles.
* `TauCeti.hasSumLocallyUniformly_mul_one_div_sub_add_one_div_add`: the locally uniform version.
* `TauCeti.hasSumLocallyUniformly_one_div_sub_add_one_div_add`: the unweighted paired series
  converges locally uniformly.
* `TauCeti.hasSumLocallyUniformly_one_div_sub_sq`: locally uniform convergence of the series
  of squared reciprocals.
-/

public section

open Filter

namespace TauCeti

variable {𝕜 : Type*} [NormedField 𝕜]

/-- If each pole `x i` with nonzero coefficient `a i`, `i ∈ Z`, is at distance at least `δ > 0`
from `s`, the norm of the partial-fraction sum `∑ i ∈ Z, a i / (s - x i)` is at most
`(∑ i ∈ Z, ‖a i‖) / δ`. -/
theorem norm_sum_div_sub_le {ι : Type*} (a x : ι → 𝕜) {s : 𝕜} {Z : Finset ι} {δ : ℝ}
    (hδ : 0 < δ) (hsep : ∀ i ∈ Z, a i ≠ 0 → δ ≤ ‖s - x i‖) :
    ‖∑ i ∈ Z, a i / (s - x i)‖ ≤ (∑ i ∈ Z, ‖a i‖) / δ := by
  rw [Finset.sum_div]
  refine norm_sum_le_of_le _ fun i hi ↦ ?_
  by_cases ha : a i = 0
  · simp [ha]
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hδ (hsep i hi ha)

/-- The paired term `1 / (z - a) + 1 / (z + a)` is bounded by `4 R / ‖a‖²` when `‖z‖ ≤ R` and
`2 R ≤ ‖a‖`. -/
theorem norm_one_div_sub_add_one_div_add_le {z a : 𝕜} {R : ℝ} (hz : ‖z‖ ≤ R)
    (ha : 2 * R ≤ ‖a‖) : ‖1 / (z - a) + 1 / (z + a)‖ ≤ 4 * R / ‖a‖ ^ 2 := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  rcases eq_or_ne a 0 with rfl | ha₀
  · obtain rfl : z = 0 := norm_le_zero_iff.mp (hz.trans (by rw [norm_zero] at ha; linarith))
    simp
  have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha₀
  have hza : ‖z‖ < ‖a‖ := by linarith
  have h₁ : z - a ≠ 0 := fun h ↦ hza.ne (by rw [sub_eq_zero.mp h])
  have h₂ : z + a ≠ 0 := fun h ↦ hza.ne (by rw [eq_neg_of_add_eq_zero_left h, norm_neg])
  have heq : 1 / (z - a) + 1 / (z + a) = 2 * z / ((z - a) * (z + a)) := by
    field_simp
    ring
  have hlow : 3 / 4 * ‖a‖ ^ 2 ≤ ‖(z - a) * (z + a)‖ := by
    have h := norm_sub_norm_le (a ^ 2) (z ^ 2)
    rw [norm_pow, norm_pow, norm_sub_rev, show z ^ 2 - a ^ 2 = (z - a) * (z + a) by ring] at h
    nlinarith [mul_self_le_mul_self (norm_nonneg z) (hz.trans (by linarith : R ≤ ‖a‖ / 2))]
  have h2 : ‖(2 : 𝕜)‖ ≤ 2 := by
    simpa [one_add_one_eq_two] using norm_add_le (1 : 𝕜) 1
  rw [heq, norm_div, norm_mul,
    div_le_div_iff₀ (norm_pos_iff.mpr (mul_ne_zero h₁ h₂)) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ 4 * R),
    mul_le_mul_of_nonneg_right hz (sq_nonneg ‖a‖),
    mul_le_mul_of_nonneg_right h2 (mul_nonneg (norm_nonneg z) (sq_nonneg ‖a‖))]

/-- A series converges uniformly on bounded sets if `‖f i z‖ ≤ C R / ‖a i‖²` whenever
`‖z‖ ≤ R` and `2 * R ≤ ‖a i‖`, and the `a i` are cofinitely nonzero and inverse-square
summable. -/
theorem hasSumUniformlyOn_of_norm_le_inv_sq {E F ι : Type*} [NormedAddGroup E]
    [NormedAddCommGroup F] [CompleteSpace F] {a : ι → E} {f : ι → E → F}
    (ha : ∀ᶠ i in cofinite, a i ≠ 0) (hs : Summable fun i ↦ (‖a i‖ ^ 2)⁻¹)
    (C : ℝ → ℝ) (hbound : ∀ (R : ℝ) (i : ι) (z : E), ‖z‖ ≤ R → 2 * R ≤ ‖a i‖ →
      ‖f i z‖ ≤ C R * (‖a i‖ ^ 2)⁻¹) {s : Set E} (hbdd : Bornology.IsBounded s) :
    HasSumUniformlyOn f (fun z ↦ ∑' i, f i z) s := by
  rw [hasSumUniformlyOn_iff_tendstoUniformlyOn]
  obtain ⟨R, hR₀, hR⟩ := hbdd.exists_pos_norm_le
  refine tendstoUniformlyOn_tsum_of_cofinite_eventually (hs.mul_left (C R)) ?_
  filter_upwards [ha, hs.tendsto_cofinite_zero.eventually
    (ge_mem_nhds (by positivity : (0 : ℝ) < ((2 * R) ^ 2)⁻¹))] with i hi₀ hi z hz
  have hi' : 2 * R ≤ ‖a i‖ := by
    rwa [inv_le_inv₀ (pow_pos (norm_pos_iff.mpr hi₀) 2) (by positivity),
      sq_le_sq₀ (by positivity) (norm_nonneg _)] at hi
  exact hbound R i z (hR z hz) hi'

variable [CompleteSpace 𝕜] {ι : Type*} {a : ι → 𝕜}

/-- **Uniform convergence of paired partial-fraction series on bounded sets.** If the poles
`a i` are cofinitely nonzero and inverse-square summable and the coefficients `c i` have norm
at most one, the weighted paired series converges uniformly on every bounded set, using the
totalized values at the poles. -/
theorem hasSumUniformlyOn_mul_one_div_sub_add_one_div_add (ha : ∀ᶠ i in cofinite, a i ≠ 0)
    (hs : Summable fun i ↦ (‖a i‖ ^ 2)⁻¹) {c : ι → 𝕜} (hc : ∀ i, ‖c i‖ ≤ 1)
    {s : Set 𝕜} (hs_bdd : Bornology.IsBounded s) :
    HasSumUniformlyOn (fun i z ↦ c i * (1 / (z - a i) + 1 / (z + a i)))
      (fun z ↦ ∑' i, c i * (1 / (z - a i) + 1 / (z + a i))) s := by
  refine hasSumUniformlyOn_of_norm_le_inv_sq ha hs (fun R ↦ 4 * R) (fun R i z hz hi ↦ ?_) hs_bdd
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hc i)).trans
    (by simpa only [div_eq_mul_inv] using norm_one_div_sub_add_one_div_add_le hz hi)

/-- **Locally uniform convergence of paired partial-fraction series.** If the poles `a i` are
cofinitely nonzero and inverse-square summable and the coefficients `c i` have norm at most one,
the weighted paired series converges locally uniformly, using the totalized values at the poles. -/
theorem hasSumLocallyUniformly_mul_one_div_sub_add_one_div_add (ha : ∀ᶠ i in cofinite, a i ≠ 0)
    (hs : Summable fun i ↦ (‖a i‖ ^ 2)⁻¹) {c : ι → 𝕜} (hc : ∀ i, ‖c i‖ ≤ 1) :
    HasSumLocallyUniformly (fun i z ↦ c i * (1 / (z - a i) + 1 / (z + a i)))
      (fun z ↦ ∑' i, c i * (1 / (z - a i) + 1 / (z + a i))) :=
  hasSumLocallyUniformly_of_of_forall_exists_nhds fun x ↦ ⟨Metric.ball x 1,
    Metric.ball_mem_nhds x one_pos,
    hasSumUniformlyOn_mul_one_div_sub_add_one_div_add ha hs hc Metric.isBounded_ball⟩

/-- Paired partial fractions with cofinitely nonzero, inverse-square summable poles converge
locally uniformly on the whole field, using the totalized values at the poles. -/
theorem hasSumLocallyUniformly_one_div_sub_add_one_div_add (ha : ∀ᶠ i in cofinite, a i ≠ 0)
    (hs : Summable fun i ↦ (‖a i‖ ^ 2)⁻¹) :
    HasSumLocallyUniformly (fun i z ↦ 1 / (z - a i) + 1 / (z + a i))
      (fun z ↦ ∑' i, (1 / (z - a i) + 1 / (z + a i))) := by
  simpa only [one_mul] using
    hasSumLocallyUniformly_mul_one_div_sub_add_one_div_add ha hs (c := fun _ ↦ 1) (fun _ ↦ by simp)

/-- Squared reciprocals of cofinitely nonzero, inverse-square summable poles converge locally
uniformly on the whole field, using the totalized values at the poles. -/
theorem hasSumLocallyUniformly_one_div_sub_sq (ha : ∀ᶠ i in cofinite, a i ≠ 0)
    (hs : Summable fun i ↦ (‖a i‖ ^ 2)⁻¹) :
    HasSumLocallyUniformly (fun i z ↦ 1 / (z - a i) ^ 2)
      (fun z ↦ ∑' i, 1 / (z - a i) ^ 2) := by
  apply hasSumLocallyUniformly_of_of_forall_exists_nhds
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
    hasSumUniformlyOn_of_norm_le_inv_sq ha hs (fun _ ↦ 4) (fun R i z hz hi ↦ ?_)
      Metric.isBounded_ball⟩
  have hnear : ‖(z - a i) - (-a i)‖ ≤ ‖-a i‖ / 2 := by
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg]
    linarith
  simpa only [one_div, norm_inv, norm_pow, norm_neg] using
    inv_norm_sq_le_four_mul_inv_norm_sq_of_norm_sub_le_half hnear

end TauCeti

namespace Finset

variable {𝕜 E ι : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A finite sum of partial fractions `(z - β_k)⁻¹ • b_k` is continuous at every point that is none
of its poles `β_k`. -/
theorem continuousAt_sum_sub_inv_smul (s : Finset ι) (β : ι → 𝕜) (b : ι → E) {z₀ : 𝕜}
    (h : ∀ k ∈ s, β k ≠ z₀) :
    ContinuousAt (fun z ↦ ∑ k ∈ s, (z - β k)⁻¹ • b k) z₀ :=
  tendsto_finsetSum _ fun k hk ↦ ContinuousAt.tendsto <|
    ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr (h k hk).symm)).smul
      continuousAt_const

end Finset
