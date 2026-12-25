/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.Distributions.Stable.Sum
import TauCeti.Probability.Distributions.Stable.Smooth

/-!
# The local limit theorem for stable summands

Let `X 0, X 1, …` be independent real random variables with the stable law
`ν = stableMeasure α β s m` of positive scale, and let `Sₙ = X 0 + ⋯ + X (n - 1)`. With the
centering constants `b n = stableCentering α β s m n`, the normalized sum
`(Sₙ - b n) / n ^ (1 / α)` has the law `ν` itself for every `n ≥ 1`. So a local limit theorem for
`Sₙ` compares the mass of a short interval with the density `g` of `ν`, and it holds with an
explicit error: for `n ≥ 1`, every real `x` and every `h ≥ 0`,

`|n ^ (1 / α) P(x ≤ Sₙ ≤ x + h) - h g((x - b n) / n ^ (1 / α))| ≤ C h² / n ^ (1 / α)`,
`C = Γ(2 / α) / (2 π α s²)`.

This is Stone's local limit theorem for these summands, for every index `α ∈ (0, 2]` and every
skewness `β ∈ [-1, 1]`. The centering is `b n = (n - n ^ (1 / α)) μ` for `α ≠ 1`, where `μ` is
`stableS1Location α β s m`, and `b n = (2 / π) β s n log n` for `α = 1`. For general nonlattice
summands in the domain of attraction of `ν`, Stone's theorem gives the same limit with
`n ^ (1 / α)` and `b n` replaced by norming and centering constants for which the normalized sums
converge in distribution to `ν`; it gives no rate.

The constant `C` is half the Lipschitz constant of `g` given by
`TauCeti.Probability.lipschitzWith_stablePDFReal`. The scale has to be positive: at scale zero the
`X i` are almost surely constant and `Sₙ` has an atom of mass one, while the density is zero by
convention.

## Main results

* `ProbabilityTheory.iIndepFun.abs_mul_measureReal_sum_mem_Icc_sub_stablePDFReal_le`: the explicit
  bound, for the sum over any nonempty finite set of indices.
* `ProbabilityTheory.iIndepFun.localLimit_Icc_stableMeasure`: the resulting limit, uniform in the
  real `x` and in `h ∈ [0, H]`.

## References

* C. Stone, *A local limit theorem for nonlattice multi-dimensional distribution functions*,
  Ann. Math. Statist. 36 (1965), 546–551.
* J. P. Nolan, *Univariate Stable Distributions: Models for Heavy Tailed Data*, Springer, 2020,
  chapter 1.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Real Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {α β : ℝ} {s : ℝ≥0} {m : ℝ}

/-- **Interval probabilities of sums of stable variables.** Let the `X i` be independent with the
law `stableMeasure α β s m` of positive scale and density `g`, let `t` be a nonempty finite set of
`n` indices, and let `b = stableCentering α β s m n`. Then for every real `x` and every `h ≥ 0`,
`n ^ (1 / α) P(x ≤ ∑ i ∈ t, X i ≤ x + h)` differs from `h g((x - b) / n ^ (1 / α))` by at most
`Γ(2 / α) / (2 π α s²) h² / n ^ (1 / α)`. -/
theorem _root_.ProbabilityTheory.iIndepFun.abs_mul_measureReal_sum_mem_Icc_sub_stablePDFReal_le
    {ι : Type*} {X : ι → Ω → ℝ} (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (stableMeasure α β s m) P) (hs : 0 < s) {t : Finset ι}
    (ht : t.Nonempty) (x : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    |(t.card : ℝ) ^ α⁻¹ * P.real {ω | ∑ i ∈ t, X i ω ∈ Icc x (x + h)} -
        h * stablePDFReal α β s m
          ((x - stableCentering α β s m t.card) / (t.card : ℝ) ^ α⁻¹)| ≤
      Real.Gamma (2 / α) / (2 * π * α * s ^ 2) * h ^ 2 / (t.card : ℝ) ^ α⁻¹ := by
  obtain ⟨i, -⟩ := id ht
  have hν : IsProbabilityMeasure (stableMeasure α β s m) :=
    (hlaw i).isProbabilityMeasure_iff.1 hindep.isProbabilityMeasure
  have hα := (isProbabilityMeasure_stableMeasure_iff.1 hν).1
  have ha : 0 < (t.card : ℝ) ^ α⁻¹ := Real.rpow_pos_of_pos (Nat.cast_pos.2 ht.card_pos) _
  have hZ := hindep.hasLaw_finset_sum_sub_div_stableMeasure hlaw ht
  set a := (t.card : ℝ) ^ α⁻¹
  set b := stableCentering α β s m t.card
  have hmass : P.real {ω | ∑ i ∈ t, X i ω ∈ Icc x (x + h)} =
      (stableMeasure α β s m).real (Icc ((x - b) / a) ((x + h - b) / a)) := by
    rw [← hZ.map_eq, map_measureReal_apply_of_aemeasurable hZ.aemeasurable measurableSet_Icc]
    congr 1 with ω
    simp [div_le_div_iff_of_pos_right ha]
  have hle : (x - b) / a ≤ (x + h - b) / a := by gcongr; linarith
  have hlen : (x + h - b) / a - (x - b) / a = h / a := by ring
  have hbound := abs_stableMeasure_real_Icc_sub_mul_stablePDFReal_le hα.1.le β hs m hle
  rw [hlen] at hbound
  have hscale : a * (stableMeasure α β s m).real (Icc ((x - b) / a) ((x + h - b) / a)) -
      h * stablePDFReal α β s m ((x - b) / a) =
        a * ((stableMeasure α β s m).real (Icc ((x - b) / a) ((x + h - b) / a)) -
          h / a * stablePDFReal α β s m ((x - b) / a)) := by
    field_simp
  rw [hmass, hscale, abs_mul, abs_of_pos ha]
  calc _ ≤ a * (Real.Gamma (2 / α) / (2 * π * α * s ^ 2) * (h / a) ^ 2) := by gcongr
    _ = Real.Gamma (2 / α) / (2 * π * α * s ^ 2) * h ^ 2 / a := by field_simp

/-- **The local limit theorem for stable summands.** Let `X 0, X 1, …` be independent with the law
`stableMeasure α β s m` of positive scale and density `g`, let `Sₙ = X 0 + ⋯ + X (n - 1)`, and let
`b n = stableCentering α β s m n`. Then
`n ^ (1 / α) P(x ≤ Sₙ ≤ x + h) - h g((x - b n) / n ^ (1 / α)) → 0`, uniformly in the real `x` and
in `h ∈ [0, H]`. -/
theorem _root_.ProbabilityTheory.iIndepFun.localLimit_Icc_stableMeasure {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (stableMeasure α β s m) P) (hs : 0 < s)
    (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |(n : ℝ) ^ α⁻¹ * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * stablePDFReal α β s m ((x - stableCentering α β s m n) / (n : ℝ) ^ α⁻¹)| ≤ ε := by
  intro ε hε
  have hν : IsProbabilityMeasure (stableMeasure α β s m) :=
    (hlaw 0).isProbabilityMeasure_iff.1 hindep.isProbabilityMeasure
  have hα := (isProbabilityMeasure_stableMeasure_iff.1 hν).1
  have hC : 0 ≤ Real.Gamma (2 / α) / (2 * π * α * s ^ 2) := by
    have := hα.1
    positivity
  have hlim : Tendsto (fun n : ℕ ↦
      Real.Gamma (2 / α) / (2 * π * α * s ^ 2) * H ^ 2 / (n : ℝ) ^ α⁻¹) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop (inv_pos.2 hα.1)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (ge_mem_nhds hε), eventually_gt_atTop 0] with n hn hn0 x h hh
  have hbound := hindep.abs_mul_measureReal_sum_mem_Icc_sub_stablePDFReal_le hlaw hs
    (Finset.nonempty_range_iff.2 hn0.ne') x hh.1
  rw [Finset.card_range] at hbound
  refine (hbound.trans ?_).trans hn
  have := hh.1
  gcongr
  exact hh.2

end TauCeti.Probability
