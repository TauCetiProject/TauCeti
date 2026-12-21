/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.CentralLimit
public import TauCeti.Analysis.Normed.Module.RademacherSum.OptimalConstant.Basic
import TauCeti.Probability.Distributions.Gaussian.LpSpan

/-!
# Asymptotics of the optimal Rademacher moment constants

Let `κ(q, p) = bestSignConstant q p` be the least universal multiplier comparing the `q`-th
moment of finite real Rademacher sums with their `p`-th moment. For `1 < p ≤ q` it is at most the
hypercontractive constant `√((q - 1) / (p - 1))`. This file shows that this upper bound is
asymptotically sharp: `κ(q, p) √((p - 1) / (q - 1)) → 1` as `p → ∞`, uniformly in `q ≥ p`.

The lower bound comes from a single standard real Gaussian `g`. Rademacher sums converge to
Gaussian sums by the central limit theorem, so every finite Gaussian sum, and in particular `g`,
obeys the comparison with constant `κ(q, p)`. Hence `‖g‖_q / ‖g‖_p ≤ κ(q, p)`. By Stirling's
formula `‖g‖_r / √(r - 1)` has a positive limit as `r → ∞`, so the ratio
`(‖g‖_q / √(q - 1)) / (‖g‖_p / √(p - 1))` tends to one.

## Main results

* `TauCeti.eLpNorm_gaussianSumCLM_le_bestSignConstant_mul`: finite Gaussian sums satisfy the
  moment comparison with the optimal sign constant.
* `TauCeti.eLpNorm_id_gaussianReal_le_bestSignConstant_mul`,
  `TauCeti.toReal_eLpNorm_id_gaussianReal_div_le_bestSignConstant`: the same for a single centered
  real Gaussian, which bounds `κ(q, p)` from below by a ratio of Gaussian moment norms.
* `TauCeti.tendsto_bestSignConstant_mul_sqrt`: `κ(q, p) √((p - 1) / (q - 1)) → 1` as `p → ∞`
  with `q ≥ p`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.2, 6.2.5–6.2.6 and 6.2.10, pp. 23–26.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open TauCeti.Probability (toReal_eLpNorm_id_gaussianReal_pos
  tendsto_toReal_eLpNorm_id_gaussianReal_div_sqrt_atTop)
open scoped ENNReal NNReal Topology

namespace TauCeti

/-- Finite Gaussian sums satisfy the moment comparison with the optimal real-sign constant: for a
finite family `x` in a real normed space and `0 < p`, `G_q(x) ≤ bestSignConstant q p * G_p(x)`,
where `G_r(x)` is the `r`-th moment norm of `∑ i, gᵢ x i` with independent standard real
Gaussians `gᵢ`. For `q ≤ 0` the left side is the zero-exponent seminorm `0`. -/
theorem eLpNorm_gaussianSumCLM_le_bestSignConstant_mul {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p q : ℝ} (hp : 0 < p) (x : ι → E) :
    eLpNorm (gaussianSumCLM x) (.ofReal q) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      bestSignConstant q p *
        eLpNorm (gaussianSumCLM x) (.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
  rcases le_or_gt q 0 with hq | hq
  · rw [ENNReal.ofReal_of_nonpos hq,
      eLpNorm_exponent_zero (gaussianSumCLM x).continuous.aestronglyMeasurable]
    exact zero_le
  simpa using eLpNorm_gaussianSumCLM_le_mul_of_rademacherMoment_le hp
    (fun _ y ↦ rademacherMoment_le_bestSignConstant_mul hp hq y) x

/-- A centered real Gaussian `X` of variance `v` satisfies the moment comparison with the optimal
real-sign constant: `‖X‖_q ≤ bestSignConstant q p * ‖X‖_p` for `0 < p`. -/
theorem eLpNorm_id_gaussianReal_le_bestSignConstant_mul (v : ℝ≥0) {p q : ℝ} (hp : 0 < p) :
    eLpNorm id (.ofReal q) (gaussianReal 0 v) ≤
      bestSignConstant q p * eLpNorm id (.ofReal p) (gaussianReal 0 v) := by
  -- The Gaussian sum of the single vector `√v` is `g ↦ √v * g ()`, which has law `N(0, v)`.
  have heval : MeasurePreserving (fun g : EuclideanSpace ℝ Unit ↦ g ())
      (stdGaussian (EuclideanSpace ℝ Unit)) (gaussianReal 0 1) := by
    simpa using measurePreserving_eval_multivariateGaussian (μ := 0)
      (S := (1 : Matrix Unit Unit ℝ)) Matrix.PosSemidef.one (i := ())
  have hmul : MeasurePreserving (fun t : ℝ ↦ √(v : ℝ) * t) (gaussianReal 0 1)
      (gaussianReal 0 v) := by
    refine ⟨measurable_const_mul _, ?_⟩
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)
  have hsum : (gaussianSumCLM fun _ : Unit ↦ √(v : ℝ)) =
      (fun t : ℝ ↦ √(v : ℝ) * t) ∘ fun g : EuclideanSpace ℝ Unit ↦ g () := by
    funext g
    simp [mul_comm]
  have hnorm (r : ℝ≥0∞) : eLpNorm (gaussianSumCLM fun _ : Unit ↦ √(v : ℝ)) r
      (stdGaussian (EuclideanSpace ℝ Unit)) = eLpNorm id r (gaussianReal 0 v) := by
    rw [hsum]
    exact eLpNorm_comp_measurePreserving (g := id) aestronglyMeasurable_id (hmul.comp heval)
  simpa only [hnorm] using
    eLpNorm_gaussianSumCLM_le_bestSignConstant_mul hp fun _ : Unit ↦ √(v : ℝ)

/-- The ratio of two moment norms of a centered real Gaussian `X ∼ N(0, v)` is a lower bound for
the optimal sign constant: `‖X‖_q / ‖X‖_p ≤ bestSignConstant q p`. When the denominator vanishes,
that is for `p ≤ 0` or `v = 0`, the left side is `0`. -/
theorem toReal_eLpNorm_id_gaussianReal_div_le_bestSignConstant (v : ℝ≥0) (p q : ℝ) :
    (eLpNorm id (.ofReal q) (gaussianReal 0 v)).toReal /
        (eLpNorm id (.ofReal p) (gaussianReal 0 v)).toReal ≤ bestSignConstant q p := by
  rcases (ENNReal.toReal_nonneg (a := eLpNorm id (.ofReal p) (gaussianReal 0 v))).eq_or_lt with
    h0 | hpos
  · rw [← h0, div_zero]
    exact NNReal.coe_nonneg _
  -- A nonzero denominator forces `0 < p`.
  have hp : 0 < p := by
    by_contra! hp
    rw [ENNReal.ofReal_of_nonpos hp, eLpNorm_exponent_zero aestronglyMeasurable_id] at hpos
    simp at hpos
  have hfin : (bestSignConstant q p : ℝ≥0∞) * eLpNorm id (.ofReal p) (gaussianReal 0 v) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (Probability.eLpNorm_id_gaussianReal_lt_top 0 v ENNReal.ofReal_ne_top).ne
  rw [div_le_iff₀ hpos]
  simpa [ENNReal.toReal_mul] using
    ENNReal.toReal_mono hfin (eLpNorm_id_gaussianReal_le_bestSignConstant_mul v hp)

/-- **Asymptotic sharpness of the hypercontractive sign constant.** As `p → ∞` with `q ≥ p`,
`bestSignConstant q p * √((p - 1) / (q - 1)) → 1`. The filter
`comap Prod.fst atTop ⊓ 𝓟 {pq | pq.1 ≤ pq.2}` makes the convergence uniform in `q ≥ p`.

Together with `bestSignConstant_le_sqrt`, this says that the optimal constant is
`√((q - 1) / (p - 1)) (1 + o(1))` for large `p`. -/
theorem tendsto_bestSignConstant_mul_sqrt :
    Tendsto (fun pq : ℝ × ℝ ↦ (bestSignConstant pq.2 pq.1 : ℝ) * √((pq.1 - 1) / (pq.2 - 1)))
      (comap Prod.fst atTop ⊓ 𝓟 {pq | pq.1 ≤ pq.2}) (𝓝 1) := by
  set F := comap Prod.fst atTop ⊓ 𝓟 {pq : ℝ × ℝ | pq.1 ≤ pq.2}
  have h₁ : Tendsto Prod.fst F atTop := tendsto_comap.mono_left inf_le_left
  have hle : ∀ᶠ pq in F, pq.1 ≤ pq.2 := mem_inf_of_right (mem_principal_self _)
  have h₂ : Tendsto Prod.snd F atTop := tendsto_atTop_mono' F hle h₁
  -- `c r = ‖g‖_r` for a standard real Gaussian `g`, and `c r / √(r - 1) → √(1 / e)`.
  set c : ℝ → ℝ := fun r ↦ (eLpNorm id (.ofReal r) (gaussianReal 0 1)).toReal with hc_def
  have hc : Tendsto (fun r ↦ c r / √(r - 1)) atTop (𝓝 √(1 / Real.exp 1)) := by
    have h := (tendsto_toReal_eLpNorm_id_gaussianReal_div_sqrt_atTop 1).div
      (tendsto_const_nhds.sub (tendsto_inv_atTop_zero (𝕜 := ℝ))).sqrt
      (by norm_num : √((1 : ℝ) - 0) ≠ 0)
    rw [sub_zero, Real.sqrt_one, div_one, NNReal.coe_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with r hr
    have : √r ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    rw [Pi.div_apply, show 1 - r⁻¹ = (r - 1) / r by field_simp, Real.sqrt_div' _ (by linarith),
      hc_def]
    field_simp
  have hpos : ∀ᶠ pq in F, 1 < pq.1 := h₁.eventually (eventually_gt_atTop 1)
  -- Lower bound: `(c q / √(q - 1)) / (c p / √(p - 1)) ≤ κ(q, p) √((p - 1) / (q - 1))`.
  have hlow := (hc.comp h₂).div (hc.comp h₁) (by positivity)
  rw [div_self (by positivity)] at hlow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hpos, hle] with ⟨p, q⟩ hp hpq
    dsimp only at hp hpq ⊢
    have hcp : 0 < c p :=
      toReal_eLpNorm_id_gaussianReal_pos 0 one_ne_zero (ENNReal.ofReal_pos.2 (by linarith)).ne'
        ENNReal.ofReal_ne_top
    have hsplit : c q / √(q - 1) / (c p / √(p - 1)) = c q / c p * √((p - 1) / (q - 1)) := by
      have : √(q - 1) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      rw [Real.sqrt_div' _ (by linarith)]
      field_simp
    simp only [Pi.div_apply, Function.comp_apply]
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right
      (toReal_eLpNorm_id_gaussianReal_div_le_bestSignConstant 1 p q) (Real.sqrt_nonneg _)
  -- Upper bound: `κ(q, p) ≤ √((q - 1) / (p - 1))`.
  · filter_upwards [hpos, hle] with ⟨p, q⟩ hp hpq
    dsimp only at hp hpq ⊢
    calc (bestSignConstant q p : ℝ) * √((p - 1) / (q - 1))
        ≤ √((q - 1) / (p - 1)) * √((p - 1) / (q - 1)) :=
          mul_le_mul_of_nonneg_right (bestSignConstant_le_sqrt hp hpq) (Real.sqrt_nonneg _)
      _ = 1 := by
          rw [← Real.sqrt_mul (div_nonneg (by linarith) (by linarith))]
          have : p - 1 ≠ 0 := by linarith
          have : q - 1 ≠ 0 := by linarith
          rw [div_mul_div_comm, mul_comm (q - 1), div_self (by positivity), Real.sqrt_one]

end TauCeti
