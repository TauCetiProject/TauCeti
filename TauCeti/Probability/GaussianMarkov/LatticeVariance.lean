/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Basic

/-!
# The marginal variance of the lattice Matern approximation

On the lattice `ℤ^d` the precision operator `a - ∑_k (shift_k + shift_k⁻¹)`, `a > 2d`, has the
symbol `a - 2 ∑_k cos ω_k` on the frequency cube `[-π, π]^d`. The stationary Gaussian field whose
precision is its power `ν + d/2` has the marginal variance
`(2π)^{-d} ∫_{[-π, π]^d} (a - 2 ∑_k cos ω_k)^{-(ν + d/2)} dω`. As `a ↓ 2d` this variance blows up
like that of the Matern field `(κ² - Δ)^{(ν + d/2)/2} u = W` with `κ² = a - 2d`: multiplied by
`(a - 2d)^ν` it converges to the Matern variance `Γ(ν) / ((4π)^{d/2} Γ(ν + d/2))`, for `ν > 0`.
For `d = 2` the limit is `1/(4πν)`.

The proof substitutes `ω = (a - 2d)^{1/2} η`: the rescaled symbol
`1 + (a - 2d)⁻¹ ∑_k (2 - 2 cos ω_k)` converges to `1 + ∑_k η_k²` and is at least
`1 + (4/π²) ∑_k η_k²` on the rescaled cube (Jordan's inequality), so dominated convergence reduces
the limit to the integral of the Japanese bracket, `TauCeti.integral_rpow_neg_one_add_sum_sq`.

## Main results

* `TauCeti.Probability.tendsto_latticeMaternVariance_pi`: the limit in every dimension `d`, for
  the frequency cube indexed by a finite type `ι` with `d = card ι`.
* `TauCeti.Probability.tendsto_latticeMaternVariance`: the planar case
  `(a - 4)^ν (2π)^{-2} ∫_{[-π, π]²} (a - 2 cos ω₀ - 2 cos ω₁)^{-(ν+1)} dω → 1/(4πν)` as `a ↓ 4`.

## References

* F. Lindgren, H. Rue and J. Lindstrom, An explicit link between Gaussian fields and Gaussian
  Markov random fields: the stochastic partial differential equation approach, *J. R. Stat. Soc.
  Ser. B* 73 (2011), 423–498, p. 428.
-/

public section

noncomputable section

open MeasureTheory Filter Topology Set
open Real (cos sqrt)
open scoped Real

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The rescaled lattice integrand at scale `ε` and point `η`: `(1 + ε⁻¹ ∑_k (2 - 2 cos √ε η_k))`
raised to `-p` where `√ε η` lies in the frequency cube, and `0` elsewhere. -/
private def rescaled (p ε : ℝ) (η : ι → ℝ) : ℝ :=
  {η : ι → ℝ | sqrt ε • η ∈ Set.pi univ fun _ ↦ Icc (-π) π}.indicator
    (fun η ↦ (1 + ∑ k, (2 - 2 * cos (sqrt ε * η k)) / ε) ^ (-p)) η

/-- The rescaled symbol `1 + ε⁻¹ ∑_k (2 - 2 cos √ε η_k)` is at least `1`. -/
private theorem one_le_one_add_sum_two_sub_two_cos_div (ε : ℝ) (η : ι → ℝ) :
    1 ≤ 1 + ∑ k, (2 - 2 * cos (sqrt ε * η k)) / ε := by
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦ ?_)
  rcases le_or_gt 0 ε with hε | hε
  · exact div_nonneg (by linarith [Real.cos_le_one (sqrt ε * η k)]) hε
  · -- for `ε < 0` the square root is `0`, so every term is `0`
    simp [Real.sqrt_eq_zero'.2 hε.le]

/-- The substitution `ω = √ε η`, `ε = a - 2d`, in the lattice integral. -/
private theorem rpow_mul_setIntegral_eq_integral_rescaled {ν a : ℝ}
    (ha : 2 * (Fintype.card ι : ℝ) < a) :
    (a - 2 * Fintype.card ι) ^ ν * ∫ ω in Set.pi univ fun _ : ι ↦ Icc (-π) π,
        (a - 2 * ∑ k, cos (ω k)) ^ (-(ν + (Fintype.card ι : ℝ) / 2)) =
      ∫ η : ι → ℝ, rescaled (ν + (Fintype.card ι : ℝ) / 2) (a - 2 * (Fintype.card ι : ℝ)) η := by
  set d : ℝ := (Fintype.card ι : ℝ)
  set ε := a - 2 * d
  have hε : 0 < ε := sub_pos.2 ha
  set C := Set.pi univ fun _ : ι ↦ Icc (-π) π
  set f : (ι → ℝ) → ℝ := fun ω ↦ (a - 2 * ∑ k, cos (ω k)) ^ (-(ν + d / 2))
  have hpow : sqrt ε ^ Fintype.card ι = ε ^ (d / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hε.le, one_div_mul_eq_div]
  -- the change of variables `ω = √ε η` contributes the Jacobian `√ε ^ d = ε ^ (d / 2)`
  have hJ : 0 < ε ^ (d / 2) := Real.rpow_pos_of_pos hε _
  have hsub : ∫ ω in C, f ω = ε ^ (d / 2) * ∫ η, C.indicator f (sqrt ε • η) := by
    rw [Measure.integral_comp_smul, Module.finrank_fintype_fun_eq_card, hpow,
      integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
    rw [abs_of_pos (inv_pos.2 hJ), smul_eq_mul, mul_inv_cancel_left₀ hJ.ne']
  -- the powers of `ε` cancel: `ε ^ ν * ε ^ (d / 2) * ε ^ (-(ν + d / 2)) = 1`
  have hcancel : ε ^ ν * ε ^ (d / 2) * ε ^ (-(ν + d / 2)) = 1 := by
    rw [← Real.rpow_add hε, ← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
  rw [hsub, ← mul_assoc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  dsimp only
  by_cases hη : sqrt ε • η ∈ C
  · -- `a - 2 ∑ cos = ε (1 + ε⁻¹ ∑ (2 - 2 cos))`
    have hsym : a - 2 * ∑ k, cos ((sqrt ε • η) k) =
        ε * (1 + ∑ k, (2 - 2 * cos (sqrt ε * η k)) / ε) := by
      simp only [Pi.smul_apply, smul_eq_mul, ← Finset.sum_div, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp
      ring
    rw [indicator_of_mem hη, rescaled, indicator_of_mem (s := {η : ι → ℝ | sqrt ε • η ∈ C}) hη]
    simp only [f]
    rw [hsym, Real.mul_rpow hε.le
      (zero_le_one.trans (one_le_one_add_sum_two_sub_two_cos_div ε η)), ← mul_assoc, hcancel,
      one_mul]
  · rw [indicator_of_notMem hη, rescaled,
      indicator_of_notMem (s := {η : ι → ℝ | sqrt ε • η ∈ C}) hη, mul_zero]

/-- Jordan's inequality bounds the rescaled integrand by a multiple of the Japanese bracket. -/
private theorem rescaled_le {p ε : ℝ} (hp : 0 ≤ p) (hε : 0 < ε) (η : ι → ℝ) :
    rescaled p ε η ≤ (π ^ 2 / 4) ^ p * (1 + ∑ k, η k ^ 2) ^ (-p) := by
  have hc : 0 < 4 / π ^ 2 := by positivity
  have hc1 : 4 / π ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [Real.two_le_pi]
  refine indicator_apply_le' (fun hη ↦ ?_) fun _ ↦ by positivity
  · -- on the rescaled cube, `2 - 2 cos (√ε η_k) ≥ (4 / π²) ε η_k²`
    have hk (k : ι) : 4 / π ^ 2 * η k ^ 2 ≤ (2 - 2 * cos (sqrt ε * η k)) / ε := by
      -- membership in the rescaled cube, read coordinatewise
      have h := hη k (mem_univ k)
      simp only [Pi.smul_apply, smul_eq_mul, mem_Icc] at h
      have hmem : |sqrt ε * η k| ≤ π := abs_le.2 h
      have hcos := Real.cos_le_one_sub_mul_cos_sq hmem
      rw [mul_pow, Real.sq_sqrt hε.le] at hcos
      rw [le_div_iff₀ hε]
      calc 4 / π ^ 2 * η k ^ 2 * ε = 2 * (2 / π ^ 2 * (ε * η k ^ 2)) := by ring
        _ ≤ 2 - 2 * cos (sqrt ε * η k) := by linarith
    have hlow : 4 / π ^ 2 * (1 + ∑ k, η k ^ 2) ≤
        1 + ∑ k, (2 - 2 * cos (sqrt ε * η k)) / ε := by
      have := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hk k
      rw [← Finset.mul_sum] at this
      rw [mul_add, mul_one]
      linarith
    calc (1 + ∑ k, (2 - 2 * cos (sqrt ε * η k)) / ε) ^ (-p)
        ≤ (4 / π ^ 2 * (1 + ∑ k, η k ^ 2)) ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlow (neg_nonpos.2 hp)
      _ = (π ^ 2 / 4) ^ p * (1 + ∑ k, η k ^ 2) ^ (-p) := by
          rw [Real.mul_rpow hc.le (by positivity), Real.rpow_neg hc.le, ← Real.inv_rpow hc.le,
            inv_div]

/-- The rescaled integrand is nonnegative. -/
private theorem rescaled_nonneg (p ε : ℝ) (η : ι → ℝ) : 0 ≤ rescaled p ε η :=
  indicator_nonneg (fun η _ ↦ Real.rpow_nonneg
    (zero_le_one.trans (one_le_one_add_sum_two_sub_two_cos_div ε η)) _) η

/-- Pointwise, the rescaled integrand converges to the Japanese bracket as `ε ↓ 0`. -/
private theorem tendsto_rescaled (p : ℝ) (η : ι → ℝ) :
    Tendsto (fun ε ↦ rescaled p ε η) (𝓝[>] 0) (𝓝 ((1 + ∑ k, η k ^ 2) ^ (-p))) := by
  -- `(2 - 2 cos (√ε t)) / ε → t²`, squeezed between `t² - ε t⁴ / 12` and `t²`
  have hcos (t : ℝ) : Tendsto (fun ε ↦ (2 - 2 * cos (sqrt ε * t)) / ε) (𝓝[>] 0) (𝓝 (t ^ 2)) := by
    have hlow : Tendsto (fun ε : ℝ ↦ t ^ 2 - ε * t ^ 4 / 12) (𝓝[>] 0) (𝓝 (t ^ 2)) :=
      tendsto_nhdsWithin_of_tendsto_nhds <|
        (show Continuous fun ε : ℝ ↦ t ^ 2 - ε * t ^ 4 / 12 by fun_prop).tendsto' 0 _ (by simp)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) <;>
      have hu : (sqrt ε * t) ^ 2 = ε * t ^ 2 := by rw [mul_pow, Real.sq_sqrt hε.le]
    · have h := Real.cos_le_one_sub_sq_div_two_add_pow_four (sqrt ε * t)
      rw [show (sqrt ε * t) ^ 4 = ((sqrt ε * t) ^ 2) ^ 2 by ring, hu] at h
      rw [le_div_iff₀ hε]
      nlinarith
    · have h := Real.one_sub_sq_div_two_le_cos (x := sqrt ε * t)
      rw [hu] at h
      rw [div_le_iff₀ hε]
      nlinarith
  have hsmul : Tendsto (fun ε ↦ sqrt ε • η) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))).smul_const η
    simpa using h
  have hcube : Set.pi univ (fun _ : ι ↦ Icc (-π) π) ∈ 𝓝 (0 : ι → ℝ) :=
    set_pi_mem_nhds finite_univ fun _ _ ↦ Icc_mem_nhds (neg_lt_zero.2 Real.pi_pos) Real.pi_pos
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (1 + ∑ k, (2 - 2 * cos (sqrt ε * η k)) / ε) ^ (-p) = rescaled p ε η := by
    filter_upwards [hsmul hcube] with ε hε
    rw [rescaled, indicator_of_mem (s := {η : ι → ℝ | sqrt ε • η ∈ _}) hε]
  refine Tendsto.congr' hev (Tendsto.rpow_const ?_ (Or.inl (by positivity)))
  exact tendsto_const_nhds.add (tendsto_finsetSum _ fun k _ ↦ hcos (η k))

/-- **Marginal variance of the lattice Matern approximation in dimension `d`.** For `ν > 0` and
the frequency cube `[-π, π]^ι` with `d = card ι`,
`(a - 2d)^ν (2π)^{-d} ∫_{[-π, π]^ι} (a - 2 ∑_k cos ω_k)^{-(ν + d/2)} dω` converges to the Matern
variance `Γ(ν) / ((4π)^{d/2} Γ(ν + d/2))` as `a ↓ 2d`. -/
theorem tendsto_latticeMaternVariance_pi {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun a : ℝ ↦ (a - 2 * Fintype.card ι) ^ ν *
        ((2 * π) ^ (-(Fintype.card ι : ℝ)) * ∫ ω in Set.pi univ fun _ : ι ↦ Icc (-π) π,
          (a - 2 * ∑ k, cos (ω k)) ^ (-(ν + (Fintype.card ι : ℝ) / 2))))
      (𝓝[>] (2 * Fintype.card ι))
      (𝓝 (Real.Gamma ν / ((4 * π) ^ ((Fintype.card ι : ℝ) / 2) *
        Real.Gamma (ν + (Fintype.card ι : ℝ) / 2)))) := by
  set d : ℝ := (Fintype.card ι : ℝ)
  set p := ν + d / 2
  have hp : 0 ≤ p := by positivity
  have hd : (Fintype.card ι : ℝ) < 2 * p := by simp only [p, d]; linarith
  -- dominated convergence for the rescaled integrand
  have hlim : Tendsto (fun ε ↦ ∫ η : ι → ℝ, rescaled p ε η) (𝓝[>] 0)
      (𝓝 (∫ η : ι → ℝ, (1 + ∑ k, η k ^ 2) ^ (-p))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun η ↦ (π ^ 2 / 4) ^ p * (1 + ∑ k, η k ^ 2) ^ (-p)) ?_ ?_ ?_
      (.of_forall (tendsto_rescaled p))
    · filter_upwards with ε
      refine (Measurable.indicator (by fun_prop) ?_).aestronglyMeasurable
      exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine .of_forall fun η ↦ ?_
      rw [Real.norm_of_nonneg (rescaled_nonneg p ε η)]
      exact rescaled_le hp hε η
    · have h := integrable_rpow_neg_one_add_sum_sq (ι := ι) (r := 2 * p) hd
      rw [show -(2 * p) / 2 = -p by ring] at h
      exact h.const_mul _
  have hsub : Tendsto (fun a : ℝ ↦ a - 2 * d) (𝓝[>] (2 * d)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact ((continuous_sub_right (2 * d)).tendsto' (2 * d) 0 (sub_self _)).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a (ha : 2 * d < a)
      exact sub_pos.2 ha
  have hval : (2 * π) ^ (-d) * ∫ η : ι → ℝ, (1 + ∑ k, η k ^ 2) ^ (-p) =
      Real.Gamma ν / ((4 * π) ^ (d / 2) * Real.Gamma (ν + d / 2)) := by
    have hint := integral_rpow_neg_one_add_sum_sq (ι := ι) hd
    rw [show -(2 * p) / 2 = -p by ring, show (2 * p - Fintype.card ι) / 2 = ν by
      simp only [p, d]; ring, show 2 * p / 2 = p by ring] at hint
    -- `(4π) ^ (d / 2) = 2 ^ d π ^ (d / 2)` and `(2π) ^ d = 2 ^ d π ^ (d / 2) π ^ (d / 2)`
    have h4 : (4 * π) ^ (d / 2) = 2 ^ d * π ^ (d / 2) := by
      rw [Real.mul_rpow (by norm_num) Real.pi_pos.le, show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num), mul_div_cancel₀ d two_ne_zero]
    have h2 : (2 * π) ^ d = 2 ^ d * (π ^ (d / 2) * π ^ (d / 2)) := by
      rw [Real.mul_rpow (by norm_num) Real.pi_pos.le, ← Real.rpow_add Real.pi_pos, add_halves]
    rw [hint, Real.rpow_neg (by positivity), h4, h2]
    have hP : 0 < π ^ (d / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    have hG : 0 < Real.Gamma (ν + d / 2) := Real.Gamma_pos_of_pos (by positivity)
    generalize π ^ (d / 2) = P at *
    generalize Real.Gamma (ν + d / 2) = G at *
    field_simp
  rw [← hval]
  refine ((hlim.comp hsub).const_mul ((2 * π) ^ (-d))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 2 * d < a)
  rw [Function.comp_apply, ← rpow_mul_setIntegral_eq_integral_rescaled ha]
  ring

/-- **Marginal variance of the lattice Matern approximation** on `ℤ²`: for `ν > 0`,
`(a - 4)^ν (2π)^{-2} ∫_{[-π, π]²} (a - 2 cos ω₀ - 2 cos ω₁)^{-(ν+1)} dω → 1/(4πν)` as `a ↓ 4`. -/
theorem tendsto_latticeMaternVariance {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun a : ℝ ↦ (a - 4) ^ ν * ((2 * π) ^ (-2 : ℝ) *
        ∫ ω in Set.pi univ fun _ : Fin 2 ↦ Icc (-π) π,
          (a - 2 * cos (ω 0) - 2 * cos (ω 1)) ^ (-(ν + 1))))
      (𝓝[>] 4) (𝓝 (1 / (4 * π * ν))) := by
  have h := tendsto_latticeMaternVariance_pi (ι := Fin 2) hν
  simp only [Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two,
    show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one, show (2 : ℝ) * 2 = 4 by norm_num,
    Real.Gamma_add_one hν.ne'] at h
  have hΓ : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  rw [show Real.Gamma ν / (4 * π * (ν * Real.Gamma ν)) = 1 / (4 * π * ν) by
    field_simp] at h
  refine h.congr' (.of_forall fun a ↦ ?_)
  simp only [mul_add, sub_add_eq_sub_sub]

end TauCeti.Probability
