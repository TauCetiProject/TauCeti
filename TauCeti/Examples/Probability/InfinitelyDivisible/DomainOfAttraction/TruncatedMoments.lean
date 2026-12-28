/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.Sum
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.TruncatedMoments
import TauCeti.Probability.LocalLimit.Stable.Lattice
import TauCeti.Probability.LocalLimit.Stable.Nonlattice

/-!
# Centering at truncated means: examples

* The lattice and the nonlattice local limit theorems in a stable domain of attraction, with norming
  constants `a n > 0` for large `n`, hold with the truncated means as centering constants, for every
  index `0 < α ≤ 2`.
* Symmetric summands need no centering, for every index.
* For stable summands `S₀(1, β, s, m)` of index one, the truncated means grow like
  `(2 / π) β s log n`, and the constant term is explicit. Therefore `S n / n` does not converge in
  distribution when `β ≠ 0` and `s ≠ 0`: at index one a centering is needed.
* Truncated-mean centering can fail for a point-mass limit: for the constant summands `X i = 1`,
  with `a n = 1 / 2` and `b n = n`, the conclusion about truncated means fails.
-/

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal Topology

namespace TauCeti.Examples.DomainOfAttractionTruncatedMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {a b : ℕ → ℝ}
  {ν : Measure ℝ} [IsProbabilityMeasure ν] {T : LevyTriplet}

/-- **The lattice local limit theorem centred at truncated means.** Let the integer summands be
independent and identically distributed, with a law of maximal span `d` on `c + dℤ`. If `a n > 0`
for large `n` and `(S n - b n) / a n` converges in distribution to a law `ν` that is not a point
mass, then `a n / d P(S n = k) - g((k - n E[X 0; |X 0| ≤ |a n|]) / a n) → 0` uniformly over the
integers `k` in `n c + dℤ`, where `g` is the density of `ν` translated by minus its drift. The index
of `ν` can be any `0 < α ≤ 2`. -/
example {X : ℕ → Ω → ℤ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    {c : ℤ} {d : ℕ} (hspan : (P.map (X 0)).HasMaximalSpan c d) (ha : ∀ᶠ n in atTop, 0 < a n)
    (hν : ¬ IsDegenerate ν) (hT : HasLevyTriplet ν T)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, (X i ω : ℝ) - b n) / a n)
      atTop id (fun _ ↦ P) ν) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℤ, (d : ℤ) ∣ k - n * c →
      |a n / d * P.real {ω | ∑ i ∈ Finset.range n, X i ω = k} -
        (ν.map fun x ↦ x - T.drift).charFunDensity
          ((k - n * ∫ ω, Real.truncate |a n| (X 0 ω) ∂P) / a n)| ≤ ε := by
  have hindep' : iIndepFun (fun i ω ↦ (X i ω : ℝ)) P := hindep.comp _ fun _ ↦ .of_discrete
  have hident' (i : ℕ) : IdentDistrib (fun ω ↦ (X i ω : ℝ)) (fun ω ↦ (X 0 ω : ℝ)) P P :=
    (hident i).comp .of_discrete
  obtain ⟨α, -, hνα, -⟩ :=
    hindep'.exists_eq_stableMeasure_of_tendstoInDistribution hident' ha hν hconv
  refine hindep.localLimit_stable_lattice hident hspan ha ?_ ?_
  · simpa [sub_eq_add_neg] using (hνα.map_mul_add one_ne_zero (-T.drift)).not_isDegenerate
  · exact hindep'.tendstoInDistribution_sum_range_sub_mul_integral_truncate_div hident'
      hνα.isStableLaw hT hconv

variable {X : ℕ → Ω → ℝ}

/-- **Stone's local limit theorem centred at truncated means.** Let the summands be independent and
identically distributed, with a nonlattice law. If `a n > 0` for large `n` and `(S n - b n) / a n`
converges in distribution to a law `ν` that is not a point mass, then
`a n P(S n ∈ [x, x + h]) - h g((x - n E[X 0; |X 0| ≤ |a n|]) / a n) → 0` uniformly in `x` and in
`h ∈ [0, H]`, where `g` is the density of `ν` translated by minus its drift. The index of `ν` can be
any `0 < α ≤ 2`. -/
example (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hlattice : ¬ (P.map (X 0)).IsLatticeLaw) (ha : ∀ᶠ n in atTop, 0 < a n) (hν : ¬ IsDegenerate ν)
    (hT : HasLevyTriplet ν T)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (H : ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, ∀ h ∈ Icc 0 H,
      |a n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} -
        h * (ν.map fun x ↦ x - T.drift).charFunDensity
          ((x - n * ∫ ω, Real.truncate |a n| (X 0 ω) ∂P) / a n)| ≤ ε := by
  obtain ⟨α, -, hνα, -⟩ :=
    hindep.exists_eq_stableMeasure_of_tendstoInDistribution hident ha hν hconv
  refine hindep.localLimit_stable_nonlattice hident hlattice ha ?_ ?_ H
  · simpa [sub_eq_add_neg] using (hνα.map_mul_add one_ne_zero (-T.drift)).not_isDegenerate
  · exact hindep.tendstoInDistribution_sum_range_sub_mul_integral_truncate_div hident
      hνα.isStableLaw hT hconv

/-- **Symmetric summands need no centering**, for every index: if the summands are independent and
identically distributed, `X 0` and `-X 0` have the same law, and `(S n - b n) / a n` converges in
distribution to a stable law, then `S n / a n` converges to this law translated to have drift
`0`. -/
example (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hsymm : IdentDistrib (X 0) (fun ω ↦ -X 0 ω) P P) (hν : IsStableLaw ν)
    (hT : HasLevyTriplet ν T)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω) / a n) atTop id (fun _ ↦ P)
      (ν.map fun x ↦ x - T.drift) := by
  have h0 (c : ℝ) : ∫ ω, Real.truncate c (X 0 ω) ∂P = 0 := by
    have h := (hsymm.comp (Real.measurable_truncate c)).integral_eq
    simp only [Function.comp_def, Real.truncate_neg, integral_neg] at h
    linarith
  simpa only [h0, mul_zero, sub_zero] using
    hindep.tendstoInDistribution_sum_range_sub_mul_integral_truncate_div hident hν hT hconv

/-- **Truncated means at index one, and why a centering is needed.** Let the `X i` be independent
with the stable law `S₀(1, β, s, m)`, `s ≠ 0`. Then
`E[X 0; |X 0| ≤ n] - (2 / π) β s log n → m + (2 / π) β s (γ - 1 - log s)`, where `γ` is Euler's
constant. If `β ≠ 0`, the truncated means are therefore unbounded and `S n / n` does not converge in
distribution, although `(S n - (2 / π) β s n log n) / n` has the law of `X 0` for `n ≥ 1`. -/
example {β m : ℝ} {s : ℝ≥0} (hs : s ≠ 0) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (stableMeasure 1 β s m) P) :
    Tendsto (fun n : ℕ ↦ ∫ ω, Real.truncate n (X 0 ω) ∂P - 2 / Real.pi * β * s * Real.log n) atTop
      (𝓝 (m + 2 / Real.pi * β * s * (Real.eulerMascheroniConstant - 1 - Real.log s))) ∧
    (β ≠ 0 → ¬ ∃ (ν' : Measure ℝ) (_ : IsProbabilityMeasure ν'), TendstoInDistribution
      (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop id (fun _ ↦ P) ν') := by
  have := (hlaw 0).isProbabilityMeasure_iff.1 inferInstance
  obtain ⟨h1, hβ⟩ := isProbabilityMeasure_stableMeasure_iff.1 this
  have hX (i : ℕ) := (hlaw i).aemeasurable
  have hident (i : ℕ) := (hlaw i).identDistrib (hlaw 0)
  have hν := (isStableLawWithIndex_stableMeasure h1 hβ (pos_iff_ne_zero.2 hs) m).isStableLaw
  have hconv : TendstoInDistribution (fun (n : ℕ) ω ↦
      (∑ i ∈ Finset.range n, X i ω - 2 / Real.pi * β * s * (n * Real.log n)) / n) atTop id
      (fun _ ↦ P) (stableMeasure 1 β s m) := by
    rw [tendstoInDistribution_iff_tendsto_charFun (fun _ ↦ by fun_prop) aemeasurable_id]
    refine fun t ↦ tendsto_const_nhds.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    have h := hindep.hasLaw_finset_sum_sub_div_stableMeasure hlaw (Finset.nonempty_range_iff.2 hn)
    simp only [Finset.card_range, stableCentering_one, inv_one, Real.rpow_one] at h
    beta_reduce
    rw [Measure.map_id, h.map_eq]
  have hmean := hindep.tendsto_natCast_mul_integral_truncate_sub_div hident hν
    (hasLevyTriplet_stableMeasure ⟨one_pos, one_lt_two⟩ hβ hs m) hconv
  rw [mapAffine_stableLevyTriplet_one_drift hβ hs] at hmean
  replace hmean := hmean.congr' (f₂ := fun n : ℕ ↦
    ∫ ω, Real.truncate n (X 0 ω) ∂P - 2 / Real.pi * β * s * Real.log n)
      ((eventually_ne_atTop 0).mono fun n hn ↦ by rw [Nat.abs_cast]; field_simp)
  refine ⟨hmean, fun hβ0 h ↦ ?_⟩
  -- If `S n / n` converged, the truncated means would converge, and then so would `log n`.
  obtain ⟨c, hc⟩ := (hindep.exists_tendstoInDistribution_iff_exists_tendsto_integral_truncate
    (b' := 0) hident hν hconv).1 (by simpa using h)
  simp only [Pi.zero_apply, sub_zero, Nat.abs_cast] at hc
  have hK : 2 / Real.pi * β * s ≠ 0 := by positivity
  refine not_tendsto_nhds_of_tendsto_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) _
    (((hc.sub hmean).div_const (2 / Real.pi * β * s)).congr'
      ((eventually_ne_atTop 0).mono fun n hn ↦ ?_))
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [mul_div_cancel_left₀ _ hn', sub_sub_cancel, mul_div_cancel_left₀ _ hK, Function.comp_apply]

/-- **Truncated-mean centering can fail for a point-mass limit.** For `X i = 1`,
`a n = 1 / 2` and `b n = n` the normalized sums vanish, so they converge to the point mass at `0`,
but `(n E[X 0; |X 0| ≤ |a n|] - b n) / a n = -2 n` does not converge. -/
example : TendstoInDistribution
      (fun (n : ℕ) (_ : Ω) ↦ (∑ _i ∈ Finset.range n, (1 : ℝ) - n) / (1 / 2)) atTop id (fun _ ↦ P)
      (Measure.dirac 0) ∧
    ¬ ∃ c, Tendsto (fun n : ℕ ↦ (n * ∫ _ : Ω, Real.truncate |1 / 2| 1 ∂P - n) / (1 / 2)) atTop
      (𝓝 c) := by
  constructor
  · refine (TendstoInDistribution.const_const (c := (0 : ℝ))).congr (fun n ↦ ?_) ?_
    · exact .of_forall fun _ ↦ by simp
    · simp [Filter.EventuallyEq, ae_dirac_eq]
  · rintro ⟨c, hc⟩
    refine not_tendsto_nhds_of_tendsto_atBot
      (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)) c
      (hc.congr fun n ↦ ?_)
    rw [Real.truncate_of_lt_abs (by norm_num), integral_zero]
    ring

end TauCeti.Examples.DomainOfAttractionTruncatedMoments
