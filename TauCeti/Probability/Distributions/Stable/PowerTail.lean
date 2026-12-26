/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.Tails
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.PowerTail
import TauCeti.Probability.Distributions.Stable.Asymptotics
import TauCeti.Probability.Distributions.Stable.Mean
import TauCeti.Probability.Distributions.Stable.NormalAttraction
import TauCeti.Probability.IdentDistrib.Basic

/-!
# Stable limit theorems for summands with power-law tails

Let `X 0, X 1, …` be independent identically distributed real random variables, and let
`Sₙ = X 0 + ⋯ + X (n - 1)`. Suppose that the tails are asymptotic to powers of index `α ∈ (0, 2)`:
as `x → ∞`,

`x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)`

with `s ≥ 0` and `|β| ≤ 1`, where `C_α = Γ(α) sin (π α / 2) / π` is `stableTailConstant α`. These
are the tails of a stable law of index `α`, skewness `β` and scale `s`. This file proves that
`(Sₙ - bₙ) / n ^ (1 / α)` converges in distribution to such a law, with explicit centering
constants:

* for `α < 1` there is no centering, `bₙ = 0`, and the limit is
  `stableMeasure α β s (β s tan (π α / 2))`;
* for `α > 1` the centering is `bₙ = n E[X 0]`, and the limit is the same law;
* for symmetric summands and every `α ∈ (0, 2)`, including `α = 1`, there is no centering, and the
  limit is `stableMeasure α 0 s 0`.

The location `β s tan (π α / 2)` is the one for which the stable law is strictly stable: in Nolan's
`S₁` parametrization its location is zero. For `s = 0` the tails are `o(x ^ (-α))`, the limit is the
point mass at `0`, and the statements are weak laws of large numbers. Laws of index `α = 1` that are
not symmetric are not covered here, since they need a different centering: see
`ProbabilityTheory.iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails_one` in
`TauCeti.Probability.Distributions.Stable.TailAttraction`. That file also treats every index in
`(0, 2)` with a centering through truncated means.

By `TauCeti.isLittleO_charFun_sub_of_tendsto_tails_of_lt_one` and its companions, the characteristic
function of `X 0` agrees up to `o(|t| ^ α)` at the origin with that of a stable law with the same
tail constants. The theorems follow by normal attraction,
`ProbabilityTheory.iIndepFun.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure`.

## Main results

* `ProbabilityTheory.iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails_of_lt_one`: the
  case `α < 1`.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails_of_one_lt`: the
  case `1 < α < 2`.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tail_of_symmetric`:
  symmetric summands, `0 < α < 2`.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Chapter II, §6.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, 1954, §35.
-/

public section

open MeasureTheory Filter Real Set TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace ProbabilityTheory

variable {α β : ℝ} {s : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- A limit of `x ^ α P(Y > x)` as `x → ∞`, in terms of the law of `Y`. -/
private theorem tendsto_rpow_mul_map_real_Ioi {Y : Ω → ℝ} (hY : AEMeasurable Y P) {l : Filter ℝ}
    (h : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < Y ω}) atTop l) :
    Tendsto (fun x : ℝ ↦ x ^ α * (P.map Y).real (Ioi x)) atTop l := by
  simpa only [map_measureReal_apply_of_aemeasurable hY measurableSet_Ioi, preimage, mem_Ioi] using h

/-- A limit of `x ^ α P(Y < -x)` as `x → ∞`, in terms of the law of `Y`. -/
private theorem tendsto_rpow_mul_map_real_Iio_neg {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    {l : Filter ℝ} (h : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | Y ω < -x}) atTop l) :
    Tendsto (fun x : ℝ ↦ x ^ α * (P.map Y).real (Iio (-x))) atTop l := by
  simpa only [map_measureReal_apply_of_aemeasurable hY measurableSet_Iio, preimage, mem_Iio] using h

variable [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}

/-- **Stable limit theorem for power-law tails of index `0 < α < 1`.** Let `X 0, X 1, …` be
independent identically distributed real random variables with
`x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` as `x → ∞`, where
`C_α = stableTailConstant α`. Then `(X 0 + ⋯ + X (n - 1)) / n ^ (1 / α)` converges in distribution
to the stable law `stableMeasure α β s (β s tan (π α / 2))`. That this is a probability measure
means that `0 < α` and `|β| ≤ 1`. -/
theorem iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails_of_lt_one
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hα : α < 1)
    [IsProbabilityMeasure (stableMeasure α β s (β * s * tan (π * α / 2)))]
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ^ α⁻¹) atTop id
      (fun _ ↦ P) (stableMeasure α β s (β * s * tan (π * α / 2))) := by
  obtain ⟨hα0, hβ⟩ := isProbabilityMeasure_stableMeasure_iff.1 ‹_›
  have hα2 : α ∈ Ioo 0 2 := ⟨hα0.1, by linarith⟩
  have hX := (hident 0).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff hX).2 ‹_›
  have hS : stableS1Location α β s (β * s * tan (π * α / 2)) = 0 := by
    rw [stableS1Location_of_ne_one hα.ne, sub_self]
  have h := hindep.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure_of_ne_one
    (m := β * s * tan (π * α / 2)) hident hα.ne
    (isLittleO_charFun_sub_of_tendsto_tails_of_lt_one hα
      (tendsto_rpow_mul_map_real_Ioi hX hright) (tendsto_rpow_mul_map_real_Iio_neg hX hleft)
      (tendsto_rpow_mul_stableMeasure_real_Ioi hα2 hβ)
      (tendsto_rpow_mul_stableMeasure_real_Iio_neg hα2 hβ))
  simpa only [hS, mul_zero, sub_zero] using h

/-- **Stable limit theorem for power-law tails of index `1 < α < 2`.** Let `X 0, X 1, …` be
independent identically distributed real random variables with
`x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` as `x → ∞`, where
`C_α = stableTailConstant α`. Then `(X 0 + ⋯ + X (n - 1) - n E[X 0]) / n ^ (1 / α)` converges in
distribution to the stable law `stableMeasure α β s (β s tan (π α / 2))`, whose mean is `0`. That
this is a probability measure means that `|β| ≤ 1`. The hypotheses make `X 0` integrable. -/
theorem iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails_of_one_lt
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hα1 : 1 < α)
    (hα : α < 2) [IsProbabilityMeasure (stableMeasure α β s (β * s * tan (π * α / 2)))]
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      (∑ i ∈ Finset.range n, X i ω - n * P[X 0]) / (n : ℝ) ^ α⁻¹) atTop id (fun _ ↦ P)
      (stableMeasure α β s (β * s * tan (π * α / 2))) := by
  obtain ⟨hα0, hβ⟩ := isProbabilityMeasure_stableMeasure_iff.1 ‹_›
  have hα2 : α ∈ Ioo 0 2 := ⟨hα0.1, hα⟩
  have hX := (hident 0).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff hX).2 ‹_›
  -- Compare `X 0` with the stable law of the same mean.
  set m := β * s * tan (π * α / 2) + P[X 0] with hm
  have hS : stableS1Location α β s m = P[X 0] := by
    rw [stableS1Location_of_ne_one hα1.ne', hm, add_sub_cancel_left]
  have := isProbabilityMeasure_stableMeasure hα0 hβ s m
  have h := hindep.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure_of_ne_one
    (m := m) hident hα1.ne' (isLittleO_charFun_sub_of_tendsto_tails_of_one_lt hα1 hα
      (tendsto_rpow_mul_map_real_Ioi hX hright) (tendsto_rpow_mul_map_real_Iio_neg hX hleft)
      (tendsto_rpow_mul_stableMeasure_real_Ioi hα2 hβ)
      (tendsto_rpow_mul_stableMeasure_real_Iio_neg hα2 hβ)
      (by rw [integral_id_stableMeasure ⟨hα1, hα.le⟩ hβ, hS,
        integral_map (f := fun x ↦ x) hX aestronglyMeasurable_id]))
  rwa [hS] at h

/-- **Stable limit theorem for symmetric laws with power-law tails of index `0 < α < 2`.** Let
`X 0, X 1, …` be independent identically distributed real random variables such that `X 0` and
`-X 0` have the same law and `x ^ α P(X 0 > x) → C_α s ^ α` as `x → ∞`, where
`C_α = stableTailConstant α`. Then `(X 0 + ⋯ + X (n - 1)) / n ^ (1 / α)` converges in distribution
to the symmetric stable law `stableMeasure α 0 s 0`. That this is a probability measure means that
`0 < α ≤ 2`. For `α = 1` it is the Cauchy law of location `0` and scale `s`. -/
theorem iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tail_of_symmetric
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hα : α < 2)
    [IsProbabilityMeasure (stableMeasure α 0 s 0)]
    (hsymm : IdentDistrib (fun ω ↦ -X 0 ω) (X 0) P P)
    (htail : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ) ^ α⁻¹) atTop id
      (fun _ ↦ P) (stableMeasure α 0 s 0) := by
  obtain ⟨hα0, hβ⟩ := isProbabilityMeasure_stableMeasure_iff.1 ‹_›
  have hX := (hident 0).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff hX).2 ‹_›
  have := hsymm.isNegInvariant_map
  simpa only [stableCentering_zero_skew_zero_location, sub_zero] using
    hindep.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure (β := 0) (m := 0) hident
      (isLittleO_charFun_sub_of_tendsto_tail_of_isNegInvariant hα
        (tendsto_rpow_mul_map_real_Ioi hX htail)
        (by simpa using tendsto_rpow_mul_stableMeasure_real_Ioi (s := s) (m := 0) ⟨hα0.1, hα⟩ hβ))

end ProbabilityTheory
