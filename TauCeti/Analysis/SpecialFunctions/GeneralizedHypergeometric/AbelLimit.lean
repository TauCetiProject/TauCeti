/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.AbelLimit
public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence

/-!
# Abel summation of the generalized hypergeometric series on the unit circle

For parameter multisets `𝐚`, `𝐛` with `|𝐚| = |𝐛| + 1` and `γ = Σ 𝐛 − Σ 𝐚`, the regularized
hypergeometric series `∑ₙ regularizedHGFunCoeff 𝐚 𝐛 n zⁿ` converges on the unit circle at every
`z ≠ 1` if `Re γ > −1`, and also at `z = 1` if `Re γ > 0`. This file identifies the sums with the
principal branch `𝐅(𝐚; 𝐛; ·)`, which is defined on the cut plane `ℂ \ [1, ∞)`: at `z ≠ 1` the
sum is `𝐅(𝐚; 𝐛; z)`, and the sum at `z = 1` is the limit of `𝐅(𝐚; 𝐛; w)` as `w → 1` in the unit
disk. At the point `1` itself `𝐅` has the junk value `0`.

## Main results

* `Complex.tendsto_regularizedGeneralizedHypergeometric_mul_nhdsWithin_stolzSet`: Abel's theorem.
  If the series converges to `s` at a point `z` of the closed unit disk, then `𝐅(𝐚; 𝐛; z w) → s`
  as `w → 1` in a Stolz set.
* `Complex.tendsto_partialSum_of_neg_one_lt_re`: for `Re γ > −1`, the series converges to
  `𝐅(𝐚; 𝐛; z)` at every `z ≠ 1` of the closed unit disk.
* `Complex.tendsto_regularizedGeneralizedHypergeometric_nhdsWithin_ball_one`,
  `Complex.tendsto_regularizedGeneralizedHypergeometric_one`: for `Re γ > 0`, `𝐅(𝐚; 𝐛; w)` tends
  to the sum of the series at `1` as `w → 1` in the open unit disk, and as `w → 1−`.

## References

* NIST Digital Library of Mathematical Functions, 16.2.2 and §16.2(iii),
  <https://dlmf.nist.gov/16.2>.
* G. E. Andrews, R. Askey and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  Theorem 2.1.2.
-/

public section

open Filter Set
open scoped Topology

namespace Complex

variable {a b : Multiset ℂ}

/-- **Abel's theorem for the generalized hypergeometric series**: if the series
`∑ₙ regularizedHGFunCoeff a b n zⁿ` converges to `s` at a point `z` of the closed unit disk, then
`𝐅(a; b; z w)` tends to `s` as `w → 1` within a Stolz set. For `‖z‖ = 1` the points `z w` run
through a Stolz set at `z`. -/
theorem tendsto_regularizedGeneralizedHypergeometric_mul_nhdsWithin_stolzSet {z s : ℂ}
    (hz : ‖z‖ ≤ 1)
    (hs : Tendsto (fun N => ∑ n ∈ Finset.range N, regularizedHGFunCoeff a b n * z ^ n) atTop
      (𝓝 s)) (M : ℝ) :
    Tendsto (fun w => regularizedGeneralizedHypergeometric a b (z * w)) (𝓝[stolzSet M] 1)
      (𝓝 s) := by
  refine (tendsto_tsum_powerSeries_nhdsWithin_stolzSet hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hzw : ‖z * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg w) hz).trans_lt hw.1
  rw [(regularizedGeneralizedHypergeometric_eventuallyEq hzw).eq_of_nhds,
    regularizedHGFun_eq_tsum]
  simp only [mul_pow, mul_assoc]

/-- **Summation on the unit circle**: for `|a| = |b| + 1` and `Re (Σ b − Σ a) > −1`, the
generalized hypergeometric series converges to the principal branch `𝐅(a; b; z)` at every point
`z ≠ 1` of the closed unit disk. -/
theorem tendsto_partialSum_of_neg_one_lt_re (h : a.card = b.card + 1)
    (hγ : -1 < (b.sum - a.sum).re) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz₁ : z ≠ 1) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, regularizedHGFunCoeff a b n * z ^ n) atTop
      (𝓝 (regularizedGeneralizedHypergeometric a b z)) := by
  obtain ⟨s, hs⟩ := exists_tendsto_partialSum_of_neg_one_lt_re h hγ hz hz₁
  have : (𝓝[stolzSet 2] (1 : ℂ)).NeBot :=
    NeBot.mono inferInstance (nhdsWithin_lt_le_nhdsWithin_stolzSet one_lt_two)
  have hmem : z ∈ hgDomain a b :=
    mem_hgDomain.2 fun _ => mem_slitPlane_iff.2 (.inl (re_one_sub_pos hz hz₁))
  have hcont : Tendsto (fun w => regularizedGeneralizedHypergeometric a b (z * w))
      (𝓝[stolzSet 2] 1) (𝓝 (regularizedGeneralizedHypergeometric a b z)) :=
    (analyticOnNhd_regularizedGeneralizedHypergeometric h.le z hmem).continuousAt.tendsto.comp
      (((continuous_const_mul z).tendsto' 1 z (mul_one z)).mono_left nhdsWithin_le_nhds)
  rwa [tendsto_nhds_unique hcont
    (tendsto_regularizedGeneralizedHypergeometric_mul_nhdsWithin_stolzSet hz hs 2)]

/-- **The limit at `1` within the unit disk**: `𝐅(a; b; w)` tends to the value
`regularizedHGFun a b 1` of the series as `w → 1` in the open unit disk, provided that
`Re (Σ b − Σ a) > 0` in the case `|a| = |b| + 1`. For `|a| ≥ |b| + 2`, unless the series
terminates, both sides are the junk value `0` of a divergent sum. -/
theorem tendsto_regularizedGeneralizedHypergeometric_nhdsWithin_ball_one
    (hγ : a.card = b.card + 1 → 0 < (b.sum - a.sum).re) :
    Tendsto (regularizedGeneralizedHypergeometric a b) (𝓝[Metric.ball 0 1] 1)
      (𝓝 (regularizedHGFun a b 1)) := by
  have hball : regularizedHGFun a b =ᶠ[𝓝[Metric.ball 0 1] 1]
      regularizedGeneralizedHypergeometric a b := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact (regularizedGeneralizedHypergeometric_eventuallyEq
      (mem_ball_zero_iff.1 hw)).eq_of_nhds.symm
  refine Tendsto.congr' hball ?_
  by_cases h : a.card = b.card + 1
  · exact (continuousOn_regularizedHGFun_closedBall h (hγ h) 1 (by simp)).mono
      Metric.ball_subset_closedBall
  by_cases hr : (regularizedHGFunSeries a b).radius = ⊤
  · -- the series converges everywhere, to an entire function
    exact ((regularizedHGFunSeries a b).analyticOnNhd 1 (by simp [hr])).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds
  · -- the series diverges off `0`, so both sides are `0`
    have hcard : b.card + 1 < a.card := by
      have := mt radius_regularizedHGFunSeries_eq_top hr
      omega
    have ha : ∀ x ∈ a, ∀ k : ℕ, x ≠ -k := fun x hx k hk =>
      hr (radius_regularizedHGFunSeries_eq_top_of_finite hx hk)
    rw [regularizedHGFun_eq_zero_of_card_add_one_lt hcard ha one_ne_zero]
    refine (tendsto_const_nhds.congr' ?_).mono_left nhdsWithin_le_nhds
    filter_upwards [isOpen_ne.mem_nhds one_ne_zero] with w hw
    exact (regularizedHGFun_eq_zero_of_card_add_one_lt hcard ha hw).symm

/-- **Abel's theorem at `z = 1`**: `𝐅(a; b; x)` tends to the value `regularizedHGFun a b 1` of the
series as `x → 1−` along the reals, provided that `Re (Σ b − Σ a) > 0` in the case
`|a| = |b| + 1`. -/
theorem tendsto_regularizedGeneralizedHypergeometric_one
    (hγ : a.card = b.card + 1 → 0 < (b.sum - a.sum).re) :
    Tendsto (fun x : ℝ => regularizedGeneralizedHypergeometric a b x) (𝓝[<] 1)
      (𝓝 (regularizedHGFun a b 1)) :=
  (tendsto_regularizedGeneralizedHypergeometric_nhdsWithin_ball_one hγ).comp <|
    tendsto_map.mono_right <| (nhdsWithin_lt_le_nhdsWithin_stolzSet one_lt_two).trans <|
      nhdsWithin_mono 1 fun _ hw => mem_ball_zero_iff.2 hw.1

end Complex
