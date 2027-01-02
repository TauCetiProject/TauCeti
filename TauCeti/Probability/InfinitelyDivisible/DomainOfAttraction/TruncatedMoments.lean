/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.TruncatedMoment
public import TauCeti.Probability.InfinitelyDivisible.Convergence
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
public import TauCeti.Probability.InfinitelyDivisible.Stable
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.SecondMoment
import TauCeti.Probability.InfinitelyDivisible.TruncatedMoments

/-!
# Truncated moments and centering in a stable domain of attraction

Let `X 0, X 1, …` be independent identically distributed real random variables with sums `S n`, and
suppose that `(S n - b n) / a n` converges in distribution to a stable law `ν`, of any index
`0 < α ≤ 2`. Write `E[X; |X| ≤ c]` for the mean of `X 1{|X| ≤ c}`, which is `Real.truncate c X`.
This file shows that, for any choice of `b n`,

* `(n E[X 0; |X 0| ≤ |a n|] - b n) / a n` converges to the drift of `ν`;
* `n Var(X 0 1{|X 0| ≤ |a n|}) / a n ^ 2` converges to the truncated second moment of `ν`.

The first limit gives centering constants for every index: `b n` can be replaced by the truncated
means `n E[X 0; |X 0| ≤ |a n|]`, and the limit law is then `ν` translated to have drift `0`. This
includes the index `α = 1`, for which the `X i` need not have a mean and `S n / a n` need not
converge. It also determines all centering constants `b' n` that are possible with the norming
constants `a n`: those for which `(n E[X 0; |X 0| ≤ |a n|] - b' n) / a n` converges.

The drift and the truncated second moment of `ν` are those of its Lévy–Khintchine triplet `T`,
`TauCeti.LevyTriplet.drift` and `TauCeti.LevyTriplet.truncVar`. For `α = 2` they are the mean and
the variance of the normal law `ν`. For `α = 1` the drift is computed in
`TauCeti.Probability.mapAffine_stableLevyTriplet_one_drift`.

## Proof

`(S n - b n) / a n` is a sum of `n` independent variables with the law of
`Y n = (X 0 - b n / n) / a n`, and `Y n + δ n = X 0 / a n` with `δ n = b n / (n a n)`. If `δ n → 0`
and the Lévy measure of `ν` does not charge `{|x| = 1}`, the limit theorems for rows, truncated
after a small shift, apply. Truncating `Y n + δ n` at `1` is truncating `X 0` at `|a n|`, so the
signs of the `a n` play no role. This gives the general theorems, which do not require `ν` to be
stable and allow point masses. The one on variances needs no condition on `δ n`: either `X 0` is
constant and the variances vanish, or `δ n → 0`
(`ProbabilityTheory.iIndepFun.tendsto_centering_div_natCast_mul_norming_of_map`).

For a stable law `ν` both conditions hold: `δ n → 0` for every limit that is not a point mass
(`ProbabilityTheory.iIndepFun.tendsto_centering_div_natCast_mul_norming`), and the Lévy measure of a
stable law has no atoms. If `a n > 0` for large `n`, then a limit `ν` that is not a point mass is
automatically stable
(`ProbabilityTheory.iIndepFun.exists_eq_stableMeasure_of_tendstoInDistribution`).

## Main results

* `ProbabilityTheory.iIndepFun.tendsto_natCast_mul_integral_truncate_sub_div`,
  `ProbabilityTheory.iIndepFun.tendsto_natCast_mul_variance_truncate_div_sq`: the two limits above.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_sum_range_sub_mul_integral_truncate_div`:
  `(S n - n E[X 0; |X 0| ≤ |a n|]) / a n` converges in distribution to `ν` translated by minus its
  drift.
* `ProbabilityTheory.iIndepFun.exists_tendstoInDistribution_iff_exists_tendsto_integral_truncate`:
  `(S n - b' n) / a n` converges in distribution to some law exactly when
  `(n E[X 0; |X 0| ≤ |a n|] - b' n) / a n` converges in `ℝ`.

Each has a version for a limit `ν` with a triplet whose Lévy measure does not charge `{|x| = 1}`,
with the suffix `_of_levyMeasure` for the second and `_of_tendsto_centering` for the others, which
also assume that `b n / (n a n) → 0`.

`TauCeti.IsInDomainOfAttraction.isRegularlyVarying_truncSecondMoment` gives a necessary
condition on the common law of the summands. Write `L₀` for its truncated second moment.

For a stable limit of index `α`, a finite second moment forces `α = 2` and
`L₀` converges to a positive constant. Otherwise the truncated variance theorem gives
`n Var(X 1{|X| ≤ a n}) / (a n)² → c`, the positive truncated variance of the limit triplet.
The squared truncated mean is `o(L₀ (a n))`, so `n L₀ (a n) / (a n)² → c`. The normings have
index `1 / α`, hence `L₀ (a n)` has index `2 / α - 1`. Monotonicity transfers this to index
`2 - α` for `L₀` (`TauCeti.IsRegularlyVarying.of_monotone_of_natCeil_comp`).

## References

* A. Klenke, *Probability Theory: A Comprehensive Course*, 3rd ed., Universitext, Springer,
  2020, Theorem 16.28, p. 387.

* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, Addison-Wesley, 1954, §25 and §35.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Springer, 2021, Theorem 7.7, p. 152.
* R. Durrett, *Probability: Theory and Examples*, 5th ed., Cambridge University Press, 2019,
  Theorem 3.8.2, for the centering at truncated means.
-/

public section

open MeasureTheory Filter Set TauCeti Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  {a b : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {T : LevyTriplet}

/-- Truncating the centred row `(x - b / n) / a` at level `1`, after a shift by `b / (n a)`, is
truncating `x` at level `|a|`. -/
private theorem truncate_one_sub_div_add {n : ℕ} (a b x : ℝ) :
    truncate 1 ((x - b / n) / a + b / (n * a)) = truncate |a| x / a := by
  rw [show (x - b / n) / a + b / (n * a) = a⁻¹ * x by rw [← div_div]; ring, truncate_mul, abs_inv,
    one_div, inv_inv, inv_mul_eq_div]

section General

/-! ### Limits whose Lévy measure does not charge `{|x| = 1}` -/

/-- **Centering constants and truncated means, for a general limit.** Let `X 0, X 1, …` be
independent identically distributed real random variables with sums `S n`. Suppose that
`(S n - b n) / a n` converges in distribution to a law `ν` with triplet `T`, whose Lévy measure does
not charge `{|x| = 1}`, and that `b n / (n a n) → 0`. Then `(n E[X 0; |X 0| ≤ |a n|] - b n) / a n`
converges to the drift of `T`, where `E[X; |X| ≤ c]` is the mean of `X 1{|X| ≤ c}`. The limit can be
a point mass at `c`, and its drift is then `c`. The condition on `b n` cannot be dropped: for
`X i = 1`, `a n = 1 / 2` and `b n = n` the limit is the point mass at `0`, and
`(n E[X 0; |X 0| ≤ |a n|] - b n) / a n = -2 n`. -/
theorem tendsto_natCast_mul_integral_truncate_sub_div_of_tendsto_centering
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hT : HasLevyTriplet ν T)
    (h1 : T.levyMeasure {x | |x| = 1} = 0)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hb : Tendsto (fun n ↦ b n / (n * a n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (n * ∫ ω, truncate |a n| (X 0 ω) ∂P - b n) / a n) atTop (𝓝 T.drift) := by
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have h := ((hindep.tendstoInDistribution_sum_range_sub_div_iff_iid hident).1
    hconv).tendsto_natCast_mul_integral_truncate_add_sub_of_iid tendsto_id hT h1 hb
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop)),
    integral_map hX (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [truncate_one_sub_div_add, integral_div]
  field_simp

/-- **Truncated variances of the summands, for a general limit.** Let `X 0, X 1, …` be independent
identically distributed real random variables with sums `S n`. If `(S n - b n) / a n` converges in
distribution to a law with triplet `T = (b, σ², Π)`, and `Π` does not charge `{|x| = 1}`, then
`n / a n ^ 2` times the variance of `X 0 1{|X 0| ≤ |a n|}` converges to the truncated second moment
`σ² + ∫_{|x| ≤ 1} x² dΠ(x)` of `T`. The limit law can be a point mass, and the limit is then `0`.
There is no condition on `b n`, and the signs of the `a n` play no role. -/
theorem tendsto_natCast_mul_variance_truncate_div_sq_of_levyMeasure (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hT : HasLevyTriplet ν T)
    (h1 : T.levyMeasure {x | |x| = 1} = 0)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n ↦ n * Var[fun ω ↦ truncate |a n| (X 0 ω); P] / a n ^ 2) atTop
      (𝓝 T.truncVar) := by
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hrows := (hindep.tendstoInDistribution_sum_range_sub_div_iff_iid hident).1 hconv
  by_cases hX0 : IsDegenerate (P.map (X 0))
  · -- For constant summands all the variances vanish, also without the shift.
    obtain ⟨c, hc⟩ := isDegenerate_iff.1 hX0
    have h := hrows.tendsto_natCast_mul_variance_truncate_add_of_iid tendsto_id hT h1
      tendsto_const_nhds
    refine h.congr fun n ↦ ?_
    rw [← Function.comp_def (truncate |a n|), ← variance_map (by fun_prop) hX, hc,
      Measure.map_dirac' (by fun_prop)]
    simp
  have h := hrows.tendsto_natCast_mul_variance_truncate_add_of_iid tendsto_id hT h1
    (hindep.tendsto_centering_div_natCast_mul_norming_of_map hident hX0 hconv)
  refine h.congr fun n ↦ ?_
  rw [variance_map (by fun_prop) (by fun_prop), variance_map (by fun_prop) hX]
  simp only [Function.comp_def, truncate_one_sub_div_add]
  simp only [div_eq_mul_inv, variance_mul_const, inv_pow, mul_assoc]

/-- **Centering at the truncated means, for a general limit.** Let `X 0, X 1, …` be independent
identically distributed real random variables with sums `S n`. Suppose that `(S n - b n) / a n`
converges in distribution to a law `ν` with triplet `T`, whose Lévy measure does not charge
`{|x| = 1}`, and that `b n / (n a n) → 0`. Then `(S n - n E[X 0; |X 0| ≤ |a n|]) / a n` converges in
distribution to `ν` translated by minus the drift of `T`. -/
theorem tendstoInDistribution_sum_range_sub_mul_integral_truncate_div_of_tendsto_centering
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hT : HasLevyTriplet ν T)
    (h1 : T.levyMeasure {x | |x| = 1} = 0)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hb : Tendsto (fun n ↦ b n / (n * a n)) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - n * ∫ ω, truncate |a n| (X 0 ω) ∂P) / a n) atTop id
      (fun _ ↦ P) (ν.map fun x ↦ x - T.drift) := by
  have h := hconv.sub_div_of_tendsto_sub_div
    (b' := fun n : ℕ ↦ n * ∫ ω, truncate |a n| (X 0 ω) ∂P) <| by
      simpa only [← neg_div, neg_sub] using
        (hindep.tendsto_natCast_mul_integral_truncate_sub_div_of_tendsto_centering hident hT h1
          hconv hb).neg
  exact h.congr_map h.forall_aemeasurable aemeasurable_id (.of_forall fun _ ↦ rfl)
    (by simp [sub_eq_add_neg])

/-- **The possible centering constants, for a general limit.** Let `X 0, X 1, …` be independent
identically distributed real random variables with sums `S n`. Suppose that `(S n - b n) / a n`
converges in distribution to a law with triplet `T`, whose Lévy measure does not charge
`{|x| = 1}`, and that `b n / (n a n) → 0`. For other centering constants `b' n` and the same `a n`,
`(S n - b' n) / a n` converges in distribution to a probability law exactly when
`(n E[X 0; |X 0| ≤ |a n|] - b' n) / a n` converges in `ℝ`. -/
theorem exists_tendstoInDistribution_iff_exists_tendsto_integral_truncate_of_tendsto_centering
    {b' : ℕ → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hT : HasLevyTriplet ν T) (h1 : T.levyMeasure {x | |x| = 1} = 0)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hb : Tendsto (fun n ↦ b n / (n * a n)) atTop (𝓝 0)) :
    (∃ (ν' : Measure ℝ) (_ : IsProbabilityMeasure ν'), TendstoInDistribution
        (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b' n) / a n) atTop id (fun _ ↦ P) ν') ↔
      ∃ c, Tendsto (fun n ↦ (n * ∫ ω, truncate |a n| (X 0 ω) ∂P - b' n) / a n) atTop (𝓝 c) := by
  have hmean := hindep.tendsto_natCast_mul_integral_truncate_sub_div_of_tendsto_centering hident hT
    h1 hconv hb
  constructor
  · rintro ⟨ν', _, hconv'⟩
    obtain ⟨d, hd, -⟩ := hconv.exists_tendsto_sub_div_and_map_eq hconv'
    exact ⟨T.drift + d, (hmean.add hd).congr fun n ↦ by ring⟩
  · rintro ⟨c, hc⟩
    have h := hconv.sub_div_of_tendsto_sub_div (b' := b') (c := c - T.drift)
      ((hc.sub hmean).congr fun n ↦ by ring)
    exact ⟨ν.map fun x ↦ x + (c - T.drift), inferInstance, h.congr_map h.forall_aemeasurable
      aemeasurable_id (.of_forall fun _ ↦ rfl) (by simp)⟩

end General

/-! ### Stable limits -/

/-- **Centering constants and truncated means.** Let `X 0, X 1, …` be independent identically
distributed real random variables with sums `S n`. If `(S n - b n) / a n` converges in distribution
to a stable law `ν` with triplet `T`, then `(n E[X 0; |X 0| ≤ |a n|] - b n) / a n` converges to the
drift of `T`, where `E[X; |X| ≤ c]` is the mean of `X 1{|X| ≤ c}`. Every index is allowed, index
one included, and the signs of the `a n` play no role. This can fail when the limit is a point mass:
for `X i = 1`, `a n = 1 / 2` and `b n = n` the limit is the point mass at `0`, and
`(n E[X 0; |X 0| ≤ |a n|] - b n) / a n = -2 n`. -/
theorem tendsto_natCast_mul_integral_truncate_sub_div (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLaw ν) (hT : HasLevyTriplet ν T)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n ↦ (n * ∫ ω, truncate |a n| (X 0 ω) ∂P - b n) / a n) atTop (𝓝 T.drift) :=
  hindep.tendsto_natCast_mul_integral_truncate_sub_div_of_tendsto_centering
    hident hT (hν.levyMeasure_setOf_abs_eq hT 1) hconv
    (hindep.tendsto_centering_div_natCast_mul_norming hident hν.not_isDegenerate hconv)

/-- **Truncated variances of the summands.** Let `X 0, X 1, …` be independent identically
distributed real random variables with sums `S n`. If `(S n - b n) / a n` converges in distribution
to a stable law `ν` with triplet `T = (b, σ², Π)`, then `n / a n ^ 2` times the variance of
`X 0 1{|X 0| ≤ |a n|}` converges to the truncated second moment `σ² + ∫_{|x| ≤ 1} x² dΠ(x)` of `T`.
When `ν` is normal, `Π = 0` and the limit is the variance of `ν`. The signs of the `a n` play no
role. -/
theorem tendsto_natCast_mul_variance_truncate_div_sq (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLaw ν) (hT : HasLevyTriplet ν T)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n ↦ n * Var[fun ω ↦ truncate |a n| (X 0 ω); P] / a n ^ 2) atTop
      (𝓝 T.truncVar) :=
  hindep.tendsto_natCast_mul_variance_truncate_div_sq_of_levyMeasure hident hT
    (hν.levyMeasure_setOf_abs_eq hT 1) hconv

/-- **Centering at the truncated means.** Let `X 0, X 1, …` be independent identically distributed
real random variables with sums `S n`. If `(S n - b n) / a n` converges in distribution to a stable
law `ν` with triplet `T`, for some centering constants `b n`, then
`(S n - n E[X 0; |X 0| ≤ |a n|]) / a n` converges in distribution, with the same norming constants,
to `ν` translated by minus the drift of `T`. Every index is allowed, index one included. -/
theorem tendstoInDistribution_sum_range_sub_mul_integral_truncate_div (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLaw ν) (hT : HasLevyTriplet ν T)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    TendstoInDistribution
      (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - n * ∫ ω, truncate |a n| (X 0 ω) ∂P) / a n) atTop id
      (fun _ ↦ P) (ν.map fun x ↦ x - T.drift) :=
  hindep.tendstoInDistribution_sum_range_sub_mul_integral_truncate_div_of_tendsto_centering
    hident hT (hν.levyMeasure_setOf_abs_eq hT 1) hconv
    (hindep.tendsto_centering_div_natCast_mul_norming hident hν.not_isDegenerate hconv)

/-- **The possible centering constants.** Let `X 0, X 1, …` be independent identically distributed
real random variables with sums `S n`, and suppose that `(S n - b n) / a n` converges in
distribution to a stable law. For other centering constants `b' n` and the same `a n`,
`(S n - b' n) / a n` converges in distribution to a probability law exactly when
`(n E[X 0; |X 0| ≤ |a n|] - b' n) / a n` converges in `ℝ`. For `b' n = 0` this decides
whether the sums need centering at all. -/
theorem exists_tendstoInDistribution_iff_exists_tendsto_integral_truncate {b' : ℕ → ℝ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLaw ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    (∃ (ν' : Measure ℝ) (_ : IsProbabilityMeasure ν'), TendstoInDistribution
        (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b' n) / a n) atTop id (fun _ ↦ P) ν') ↔
      ∃ c, Tendsto (fun n ↦ (n * ∫ ω, truncate |a n| (X 0 ω) ∂P - b' n) / a n) atTop (𝓝 c) := by
  obtain ⟨T, hT⟩ := hν.isInfinitelyDivisible.exists_hasLevyTriplet
  exact
    hindep.exists_tendstoInDistribution_iff_exists_tendsto_integral_truncate_of_tendsto_centering
    hident hT (hν.levyMeasure_setOf_abs_eq hT 1) hconv
    (hindep.tendsto_centering_div_natCast_mul_norming hident hν.not_isDegenerate hconv)

end ProbabilityTheory.iIndepFun

namespace TauCeti

open ProbabilityTheory

/-- For a finite measure with infinite second moment and `a n → ∞`, the square of the truncated mean
at `a n` may be omitted from the limit of `n (L₀ (a n) - (∫_{[-a n, a n]} y dμ)²) / (a n)²`, where
`L₀` is the truncated second moment. -/
private theorem tendsto_natCast_mul_truncSecondMoment_div_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {v : ℝ}
    (hv : Tendsto (fun n : ℕ ↦ n * (truncSecondMoment μ (a n) - (∫ y, truncate (a n) y ∂μ) ^ 2) /
      a n ^ 2) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ ↦ n * truncSecondMoment μ (a n) / a n ^ 2) atTop (𝓝 v) := by
  have hone := ((tendsto_sq_integral_truncate_div h2).comp ha).const_sub 1
  rw [sub_zero] at hone
  have h := hv.div hone one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [ha.eventually ((tendsto_truncSecondMoment_atTop h2).eventually_gt_atTop 0),
    hone.eventually_ne one_ne_zero] with n hn hne
  simp only [Function.comp_apply] at hne
  simp only [Pi.div_apply, Function.comp_apply]
  rw [← mul_div_cancel₀ (_ - _) hn.ne', sub_div, div_self hn.ne', ← mul_assoc, mul_div_right_comm,
    mul_div_cancel_right₀ _ hne]

/-- **Necessity.** The truncated second moment of a law attracted to a stable law of index
`α` is regularly varying with index `2 - α`. -/
theorem IsInDomainOfAttraction.isRegularlyVarying_truncSecondMoment {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α : ℝ} (h : IsInDomainOfAttraction μ ν)
    (hν : IsStableLawWithIndex α ν) : IsRegularlyVarying (2 - α) (truncSecondMoment μ) := by
  obtain ⟨a, b, ha, hconv⟩ := isInDomainOfAttraction_iff.1 h
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hconv' := (hiid.iIndepFun.tendstoInDistribution_pi_sum_sub_div_iff hiid.hasLaw).1 hconv
  have hident i := hiid.identDistrib i 0
  by_cases h2 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ = ∞
  · have harv := hiid.iIndepFun.isRegularlyVarying_norming hident (.of_forall ha) hν hconv'
    have hα := hν.index_pos
    have hatop := harv.tendsto_atTop_of_natCeil (inv_pos.2 hα)
    obtain ⟨T, hT⟩ := hν.isStableLaw.isInfinitelyDivisible.exists_hasLevyTriplet
    have ht : 0 < T.truncVar := by
      apply hT.truncVar_pos
      obtain ⟨_, _, _, _, _, hs, _, rfl⟩ := hν.isStableLaw.exists_eq_stableMeasure
      exact Probability.stableMeasure_singleton hs
    have hvar := hiid.iIndepFun.tendsto_natCast_mul_variance_truncate_div_sq hident
      hν.isStableLaw hT hconv'
    have hlim := tendsto_natCast_mul_truncSecondMoment_div_sq h2 hatop (hvar.congr fun n ↦ by
      have := (((hiid.hasLaw 0).identDistrib .id).comp (measurable_truncate |a n|)).variance_eq
      rw [Function.comp_def, Function.comp_id] at this
      rw [this, abs_of_pos (ha n), variance_truncate])
    have hrv := (harv.rpow 2).mul (isRegularlyVarying_natCeil_rpow (-1))
    rw [show 2 - α = (α⁻¹ * 2 + -1) / α⁻¹ by field_simp; ring]
    refine harv.of_monotone_of_natCeil_comp (inv_pos.2 hα) monotone_truncSecondMoment ?_
    refine hrv.of_tendsto_div ((hlim.comp tendsto_nat_ceil_atTop).congr fun x ↦ ?_) ht
    simp only [Function.comp_apply, rpow_two, rpow_neg_one]
    field_simp
  · have h0 : ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂μ ≠ 0 := fun h0 ↦
      hconv'.not_isDegenerate_map hident hν.not_isDegenerate (isDegenerate_iff.2 ⟨0, by
        rw [hiid.map_eq 0]
        exact lintegral_ofReal_sub_sq_eq_zero_iff.1 (by simpa using h0)⟩)
    have hmem : MemLp id 2 μ := aemeasurable_id.memLp_two_iff_lintegral_ofReal_sq_ne_top.2 h2
    rw [h.index_eq_two_of_memLp_two hmem hν, sub_self]
    exact (isRegularlyVarying_const one_pos).of_tendsto_div
      (by simpa using tendsto_truncSecondMoment_of_lintegral_ne_top h2) (ENNReal.toReal_pos h0 h2)

end TauCeti
