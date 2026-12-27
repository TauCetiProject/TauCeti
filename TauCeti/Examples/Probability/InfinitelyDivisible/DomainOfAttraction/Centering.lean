/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Centering
public import TauCeti.Probability.LocalLimit.Stable.FirstHit
public import TauCeti.Probability.LocalLimit.Stable.Lattice
public import TauCeti.Probability.LocalLimit.Stable.Nonlattice
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.Sum
import TauCeti.Probability.Distributions.Stable.Support
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Tails
import TauCeti.Probability.LocalLimit.Lattice.Basic

/-!
# No centering below index one: examples

Let `S n` be the sums of independent identically distributed summands for which `(S n - b n) / a n`
converges in distribution to a stable law `S₀(α, β, s, m)` with `α < 1` and `s > 0`. By
`ProbabilityTheory.iIndepFun.tendstoInDistribution_sum_range_div_of_lt_one`, `S n / a n` converges
in distribution to `S₀(α, β, s, β s tan(π α / 2))`. The examples are the following.

* The lattice and the nonlattice local limit theorems hold for `S n / a n`, without centering.
* For a left-continuous walk, `n a n P(τ k = n) → 0`, where `τ k` is the first time at which the
  walk started at `k` is at `0`. For walks with `α > 1` and centered steps the limit is positive for
  `k ≥ 1`, along the `n` at which the walk can be at `0`.
* For independent summands with law `S₀(1, 1, 1, 0)`, of index `α = 1`, we can take `a n = n` and
  `b n = (2 / π) n log n`, and `b n / a n` tends to infinity.
* For the constant summands `1`, `a n = 1` and `b n = n`, the limit is a point mass and `b n / a n`
  tends to infinity.
-/

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.Centering

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {a b : ℕ → ℝ} {α β m : ℝ} {s : ℝ≥0}

/-- **The lattice local limit theorem without centering.** For integer summands whose law has
maximal span `d` on `c + dℤ`, `a n / d · P(S n = k) - g(k / a n) → 0` uniformly over the integers
`k` in `n c + dℤ`, where `g` is the density of the stable law with `S₁` location `0`. -/
example {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hα : α < 1) (hs : s ≠ 0) [IsProbabilityMeasure (stableMeasure α β s m)]
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) (stableMeasure α β s m)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |a n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        stablePDFReal α β s (β * s * Real.tan (Real.pi * α / 2)) (k / a n)| ≤ ε := by
  obtain ⟨hα', hβ⟩ := isProbabilityMeasure_stableMeasure_iff.1
    ‹IsProbabilityMeasure (stableMeasure α β s m)›
  have := isProbabilityMeasure_stableMeasure hα' hβ s (β * s * Real.tan (Real.pi * α / 2))
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have h := (hindep.comp _ fun _ ↦ hcast).tendstoInDistribution_sum_range_div_of_lt_one
    (fun i ↦ (hident i).comp hcast) ha hα hs hconv
  simpa [stablePDFReal_def] using hindep.localLimit_stable_lattice (b := 0) hident hspan ha
    (not_isDegenerate_stableMeasure (pos_iff_ne_zero.2 hs) _) (by simpa using h)

/-- **Stone's local limit theorem without centering.** For summands with a nonlattice law,
`a n · P(S n ∈ [x, x + h]) - h g(x / a n) → 0` uniformly in `x` and in `h ∈ [0, H]`, where `g` is
the density of the stable law with `S₁` location `0`. -/
example {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlattice : ¬ (P.map (X 0)).IsLatticeLaw) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hα : α < 1) (hs : s ≠ 0) [IsProbabilityMeasure (stableMeasure α β s m)]
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n)
      atTop id (fun _ ↦ P) (stableMeasure α β s m)) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |a n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * stablePDFReal α β s (β * s * Real.tan (Real.pi * α / 2)) (x / a n)| ≤ ε := by
  obtain ⟨hα', hβ⟩ := isProbabilityMeasure_stableMeasure_iff.1
    ‹IsProbabilityMeasure (stableMeasure α β s m)›
  have := isProbabilityMeasure_stableMeasure hα' hβ s (β * s * Real.tan (Real.pi * α / 2))
  have h := hindep.tendstoInDistribution_sum_range_div_of_lt_one hident ha hα hs hconv
  simpa [stablePDFReal_def] using hindep.localLimit_stable_nonlattice (b := 0) hident hlattice ha
    (not_isDegenerate_stableMeasure (pos_iff_ne_zero.2 hs) _) (by simpa using h) H

/-- **First passage of a left-continuous walk below index one.** Let the walk have integer steps
`X i ≥ -1` whose law lies in the domain of attraction of a stable law with index `α < 1`. Then
`n a n P(τ k = n) → 0`, where `τ k` is the first time at which the walk started at `k` is at `0`. If
the law of the steps has maximal span `d`, then the limit, along the `n` at which the walk can be at
`0`, is `d k` times the density of the stable law at its `S₁` location. This density vanishes
because that point is the left end of the support when the skewness is `1`. -/
example {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hstep : ∀ᵐ ω ∂P, -1 ≤ X 0 ω) (ha : ∀ᶠ n in atTop, 0 < a n)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : IsStableLawWithIndex α ν) (hα : α < 1)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) ν) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ n * a n *
        P.real {ω | (∀ j < n, 0 < (k : ℤ) + ∑ i ∈ Finset.range j, X i ω) ∧
          (k : ℤ) + ∑ i ∈ Finset.range n, X i ω = 0})
      atTop (𝓝 0) := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_of_countable _
  have hindep' := hindep.comp _ fun _ ↦ hcast
  have hident' (i : ℕ) := (hident i).comp hcast
  -- The limit law has skewness `1`, since the steps are bounded below.
  obtain ⟨α', hα', s, hs, m, rfl⟩ := hindep'.exists_eq_stableMeasure_one_skew_of_ae_le hident' ha
    hν.not_isDegenerate hconv (c := -1) (hstep.mono fun ω hω ↦ by
      simpa using (Int.cast_le (R := ℝ)).2 hω)
  obtain rfl := hν.index_unique (isStableLawWithIndex_stableMeasure hα' (by simp) hs m)
  obtain ⟨c, d, hspan⟩ := hconv.exists_hasMaximalSpan hident hν.not_isDegenerate
  have h := hindep.tendsto_mul_measureReal_firstHit_of_tendstoInDistribution hident hstep hspan ha
    hν.not_isDegenerate hconv
    (hindep'.tendsto_centering_div_norming_of_lt_one hident' ha hα hs.ne' hconv) k
  have h0 : stablePDFReal α 1 s m (stableS1Location α 1 s m) = 0 :=
    ((stablePDFReal_nonneg _ _ _ _ _).eq_of_not_lt fun h ↦ lt_irrefl _
      ((stablePDFReal_one_pos_iff_of_lt_one ⟨hα'.1, hα⟩ hs m _).1 h)).symm
  rw [← stablePDFReal_def, neg_neg, h0, mul_zero, tendsto_inf_principal_nhds_iff_of_forall_eq] at h
  · exact h
  -- The walk cannot be at `0` at the other times `n`.
  intro n hn
  have hn' : ¬ (d : ℤ) ∣ -k - n * c := fun hdvd ↦ hn (by
    simpa [sub_eq_add_neg, add_comm] using hdvd.neg_right)
  have hzero := measureReal_sum_eq_zero_of_not_dvd hident (ae_iff.1 hspan.ae_dvd_sub) hn'
  exact mul_eq_zero_of_right _
    (measureReal_mono_null (fun ω hω ↦ eq_neg_of_add_eq_zero_right hω.2) hzero)

/-- **Index one needs centering.** For independent summands with law `S₀(1, 1, 1, 0)`, the sums
`(S n - (2 / π) n log n) / n` converge in distribution to `S₀(1, 1, 1, 0)`, and the ratio of the
centering and norming constants tends to infinity. -/
example {X : ℕ → Ω → ℝ} [IsProbabilityMeasure (stableMeasure 1 1 1 0)] (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (stableMeasure 1 1 1 0) P) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      (∑ i ∈ Finset.range n, X i ω - 2 / Real.pi * (n * Real.log n)) / n) atTop id (fun _ ↦ P)
      (stableMeasure 1 1 1 0) ∧
    Tendsto (fun n : ℕ ↦ 2 / Real.pi * (n * Real.log n) / n) atTop atTop := by
  constructor
  · refine (tendstoInDistribution_const (l := atTop) (ι := ℕ)
      (μ' := stableMeasure 1 1 1 0) aemeasurable_id).congr_map (fun n ↦ ?_) aemeasurable_id ?_ rfl
    · have := fun i ↦ (hlaw i).aemeasurable
      fun_prop
    · filter_upwards [eventually_gt_atTop 0] with n hn
      simpa [stableCentering_one] using (hindep.hasLaw_finset_sum_sub_div_stableMeasure hlaw
        (Finset.nonempty_range_iff.2 hn.ne')).map_eq.symm
  · refine ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity : 0 < 2 / Real.pi)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Function.comp_apply]
    field_simp

/-- **A point mass as the limit.** The assumption that the scale is nonzero is needed: for the
constant summands `1`, `a n = 1` and `b n = n`, the limit law is the point mass at `0`, which is
`S₀(1 / 2, 0, 0, 0)`, and `b n / a n = n` does not converge. -/
example [IsProbabilityMeasure (stableMeasure 2⁻¹ 0 0 0)] :
    TendstoInDistribution (fun (n : ℕ) (_ : Ω) ↦ (∑ _i ∈ Finset.range n, (1 : ℝ) - n) / 1) atTop id
      (fun _ ↦ P) (stableMeasure 2⁻¹ 0 0 0) ∧
    Tendsto (fun n : ℕ ↦ (n : ℝ) / 1) atTop atTop := by
  refine ⟨?_, by simpa using tendsto_natCast_atTop_atTop⟩
  refine (tendstoInDistribution_const (l := atTop) (ι := ℕ)
    (μ' := stableMeasure 2⁻¹ 0 0 0) aemeasurable_id).congr_map (fun n ↦ by fun_prop)
    aemeasurable_id (.of_forall fun n ↦ ?_) rfl
  simp [stableMeasure_zero_scale (α := 2⁻¹) (β := 0) (by norm_num) (by norm_num)]

end TauCeti.Examples.Centering
