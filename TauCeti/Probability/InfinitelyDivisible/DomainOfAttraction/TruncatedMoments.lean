/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.Convergence
public import TauCeti.Probability.InfinitelyDivisible.Stable
public import TauCeti.MeasureTheory.Integral.TruncatedMoment
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Function.LpSeminorm.Truncation
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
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
* `ProbabilityTheory.iIndepFun.tendsto_natCast_mul_integral_comp_sub_div`:
  `n E[f ((X 0 - b n / n) / a n)] → ∫ f` against `T.levyMeasure` for centered sums and bounded
  continuous `f` vanishing near `0`; the uncentered case is
  `ProbabilityTheory.iIndepFun.tendsto_natCast_mul_integral_comp_div` (`S n / B n`).
* `ProbabilityTheory.iIndepFun.tendsto_natCast_mul_integral_truncate_const_mul_sub_div` and
  `..._truncate_const_mul_div_sq`: the two scaled truncated moments, at levels `c * |a n|` and
  `c * |B n|`.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_sum_range_sub_mul_integral_truncate_div`:
  `(S n - n E[X 0; |X 0| ≤ |a n|]) / a n` converges in distribution to `ν` translated by minus its
  drift.
* `ProbabilityTheory.iIndepFun.exists_tendstoInDistribution_iff_exists_tendsto_integral_truncate`:
  `(S n - b' n) / a n` converges in distribution to some law exactly when
  `(n E[X 0; |X 0| ≤ |a n|] - b' n) / a n` converges in `ℝ`.

The truncated-mean, variance and scaled limits also have general versions. The variance and scaled
second-moment versions have suffix `_of_levyMeasure` and assume that the Lévy measure does not
charge `{|x| = 1}`, respectively `{|x| = c}`. The truncated-mean, scaled first-moment, centering
and existence versions have suffix `_of_tendsto_centering` and also assume `b n / (n a n) → 0`;
their Lévy measure does not charge `{|x| = 1}`, respectively `{|x| = c}` for the scaled
first-moment version. Results stated with `B n` concern uncentered sums `S n / B n`.

## References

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

/-- **Scaled truncated first moments, for a general limit.** Let `X 0, X 1, …` be independent
identically distributed real random variables with sums `S n`, norming constants `a n` and
centering constants `b n`. If `(S n - b n) / a n` converges in distribution to a law with triplet
`T`, `c > 0`, `T.levyMeasure {x | |x| = c} = 0`, and `b n / (n a n) → 0`, then
`(n E[X 0; |X 0| ≤ c |a n|] - b n) / a n` tends to `c` times the drift of `T.mapAffine (c⁻¹) 0`. -/
theorem tendsto_natCast_mul_integral_truncate_const_mul_sub_div_of_tendsto_centering
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {T : LevyTriplet} (hT : HasLevyTriplet ν T) {a b : ℕ → ℝ}
    (hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ : ℕ => P) ν) (hb : Tendsto (fun n ↦ b n / (n * a n)) atTop (𝓝 0))
    {c : ℝ} (hc : 0 < c) (hc1 : T.levyMeasure {x | |x| = c} = 0) :
    Tendsto (fun n : ℕ => (n * ∫ ω, Real.truncate (c * |a n|) (X 0 ω) ∂P - b n) / a n) atTop
      (𝓝 (c * (T.mapAffine (ne_of_gt (inv_pos.mpr hc)) 0).drift)) := by
  let νc : Measure ℝ := ν.map fun x : ℝ => c⁻¹ * x
  let Tc : LevyTriplet := T.mapAffine (ne_of_gt (inv_pos.mpr hc)) 0
  have hTc : HasLevyTriplet νc Tc := by
    simpa only [νc, Tc, add_zero] using hT.map_mul_add (a := c⁻¹) (by positivity) 0
  have hconv_c : TendstoInDistribution
      (fun n ω => (∑ i ∈ Finset.range n, X i ω - b n) / (c * a n)) atTop id
      (fun _ : ℕ => P) νc := by
    have h := hconv.smul_of_tendsto (tendsto_const_nhds (x := c⁻¹))
    have hkey (n : ℕ) (ω : Ω) : c⁻¹ • ((∑ i ∈ Finset.range n, X i ω - b n) / a n) =
        (∑ i ∈ Finset.range n, X i ω - b n) / (c * a n) := by
      rw [smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have hY : ∀ n, AEMeasurable
        (fun ω => (∑ i ∈ Finset.range n, X i ω - b n) / (c * a n)) P := fun n =>
      (h.forall_aemeasurable n).congr (Eventually.of_forall fun ω => hkey n ω)
    refine h.congr_map hY aemeasurable_id ?_ ?_
    · filter_upwards with n
      apply Measure.map_congr
      filter_upwards with ω
      exact hkey n ω
    · simp only [id_eq, νc, smul_eq_mul, Measure.map_id]
  have hc1' : Tc.levyMeasure {x | |x| = 1} = 0 := by
    rw [LevyTriplet.mapAffine_levyMeasure_setOf_abs_eq _ (ne_of_gt (inv_pos.mpr hc)) 0 1,
      show (1 : ℝ) / |c⁻¹| = c by rw [abs_of_pos (inv_pos.mpr hc), one_div, inv_inv]]
    exact hc1
  have hbc : Tendsto (fun n : ℕ => b n / (n * (c * a n))) atTop (𝓝 0) := by
    have h := hb.div_const c
    rw [zero_div] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    rw [div_div]; congr 1; ring
  have hlim := hindep.tendsto_natCast_mul_integral_truncate_sub_div_of_tendsto_centering
    (a := fun n => c * a n) (b := b) hident hTc hc1' hconv_c hbc
  have h2 := hlim.const_mul c
  refine h2.congr' ?_
  filter_upwards with n
  rw [abs_mul, abs_of_pos hc, ← mul_div_assoc, mul_div_mul_left _ _ hc.ne']
private theorem scaled_sq_integral_eq_variance_decomp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : MemLp Y 2 P)
    {B c : ℝ} (hB : B ≠ 0) (hc : c ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    c ^ 2 * (n * Var[Y; P] / (c * B) ^ 2 + ((n * ∫ ω, Y ω ∂P) / (c * B)) ^ 2 / n) =
      n * ∫ ω, (Y ω / B) ^ 2 ∂P := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hvar_eq : Var[Y; P] = (∫ ω, (Y ω) ^ 2 ∂P) - (∫ ω, Y ω ∂P) ^ 2 := by
    rw [variance_eq_sub hY, Pi.pow_def]
  have hint_sq : ∫ ω, (Y ω / B) ^ 2 ∂P = (∫ ω, (Y ω) ^ 2 ∂P) / B ^ 2 := by
    have hfun : (fun ω => (Y ω / B) ^ 2) = fun ω => (Y ω) ^ 2 * (B ^ 2)⁻¹ := by
      funext ω; rw [div_eq_mul_inv, mul_pow, inv_pow]
    rw [hfun, integral_mul_const, div_eq_mul_inv]
  rw [hvar_eq, hint_sq]; field_simp [hB, hc, hnR]; ring

/-- **Scaled truncated second moments, for a general limit.** Let `X 0, X 1, …` be independent
identically distributed real random variables with sums `S n` and norming constants `B n`. If the
uncentered sums `S n / B n` converge in distribution to a law with triplet `T`, `c > 0`, and
`T.levyMeasure {x | |x| = c} = 0`,
then `n E[(truncate (c * |B n|) (X 0) / B n) ^ 2]` tends to
`T.gaussVar + truncSecondMoment T.levyMeasure c`, the truncated second moment being
`∫_{[-c, c]} r ^ 2 dΠ` for `Π = T.levyMeasure`. -/
theorem tendsto_natCast_mul_integral_truncate_const_mul_div_sq_of_levyMeasure
    {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {T : LevyTriplet} (hT : HasLevyTriplet ν T) {B : ℕ → ℝ}
    (hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
      (fun _ : ℕ => P) ν) {c : ℝ} (hc : 0 < c) (hc1 : T.levyMeasure {x | |x| = c} = 0) :
    Tendsto (fun n : ℕ => n * ∫ ω, (Real.truncate (c * |B n|) (X 0 ω) / B n) ^ 2 ∂P) atTop
      (𝓝 ((T.gaussVar : ℝ) + truncSecondMoment T.levyMeasure c)) := by
  -- Stage 1: rescale the limit and its Lévy triplet by `c⁻¹`.
  let νc : Measure ℝ := ν.map fun x : ℝ => c⁻¹ * x
  let Tc : LevyTriplet := T.mapAffine (ne_of_gt (inv_pos.mpr hc)) 0
  have hTc : HasLevyTriplet νc Tc := by
    simpa only [νc, Tc, add_zero] using hT.map_mul_add (a := c⁻¹) (by positivity) 0
  have hconv_c : TendstoInDistribution
      (fun n ω => (∑ i ∈ Finset.range n, X i ω) / (c * B n)) atTop id
      (fun _ : ℕ => P) νc := by
    have h := hconv.smul_of_tendsto (tendsto_const_nhds (x := c⁻¹))
    have hkey (n : ℕ) (ω : Ω) : c⁻¹ • ((∑ i ∈ Finset.range n, X i ω) / B n) =
        (∑ i ∈ Finset.range n, X i ω) / (c * B n) := by
      rw [smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
    have hY : ∀ n, AEMeasurable
        (fun ω => (∑ i ∈ Finset.range n, X i ω) / (c * B n)) P := fun n =>
      (h.forall_aemeasurable n).congr (Eventually.of_forall fun ω => hkey n ω)
    refine h.congr_map hY aemeasurable_id ?_ ?_
    · filter_upwards with n
      apply Measure.map_congr
      filter_upwards with ω
      exact hkey n ω
    · simp only [id_eq, νc, smul_eq_mul, Measure.map_id]
  have hc1' : Tc.levyMeasure {x | |x| = 1} = 0 := by
    rw [LevyTriplet.mapAffine_levyMeasure_setOf_abs_eq _ (ne_of_gt (inv_pos.mpr hc)) 0 1,
      show (1 : ℝ) / |c⁻¹| = c by rw [abs_of_pos (inv_pos.mpr hc), one_div, inv_inv]]
    exact hc1
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  -- First moment and variance of the truncated summands.
  have hmean0 : Tendsto (fun n : ℕ => (n * ∫ ω, Real.truncate (c * |B n|) (X 0 ω) ∂P) / B n)
      atTop (𝓝 (c * Tc.drift)) := by
    simpa only [sub_zero, Tc] using
      tendsto_natCast_mul_integral_truncate_const_mul_sub_div_of_tendsto_centering
        (a := B) (b := fun _ : ℕ => (0 : ℝ)) hindep hident hT
        (by simpa only [sub_zero] using hconv)
        (by simpa only [zero_div] using tendsto_const_nhds (x := (0 : ℝ))) hc hc1
  have hmean : Tendsto
      (fun n : ℕ => (n * ∫ ω, Real.truncate (c * |B n|) (X 0 ω) ∂P) / (c * B n))
      atTop (𝓝 Tc.drift) := by
    have h := hmean0.div_const c
    have hval : c * Tc.drift / c = Tc.drift := by field_simp [hc.ne']
    rw [hval] at h
    refine h.congr' ?_
    filter_upwards with n
    rw [div_div, mul_comm (B n) c]
  -- Stage 2: the truncated variance tends to the truncated second moment of the triplet.
  have hvar :
      Tendsto (fun n : ℕ => n * Var[fun ω => Real.truncate (c * |B n|) (X 0 ω); P] /
        (c * B n) ^ 2) atTop (𝓝 Tc.truncVar) := by
    have h := hindep.tendsto_natCast_mul_variance_truncate_div_sq_of_levyMeasure
      (a := fun n => c * B n) (b := fun _ : ℕ => (0 : ℝ)) hident hTc hc1'
      (by simpa only [sub_zero] using hconv_c)
    refine h.congr fun n => ?_
    rw [abs_mul, abs_of_pos hc]
  -- The squared mean term vanishes after normalization.
  have hmean_lim : Tendsto
      (fun n : ℕ => ((n * ∫ ω, Real.truncate (c * |B n|) (X 0 ω) ∂P) / (c * B n)) ^ 2 / n)
      atTop (𝓝 0) := by
    have hsq := (hmean.pow 2).div_atTop tendsto_natCast_atTop_atTop
    simpa using hsq
  -- Stage 3: combine variance and squared mean, then expand the scaled second moment.
  have hcTc : c ^ 2 * Tc.truncVar = (T.gaussVar : ℝ) + truncSecondMoment T.levyMeasure c := by
    have h := LevyTriplet.mapAffine_truncVar (T := T) (a := c⁻¹) (d := 0)
      (ne_of_gt (inv_pos.mpr hc))
    have habs : |c⁻¹|⁻¹ = c := by rw [abs_of_pos (inv_pos.mpr hc), inv_inv]
    dsimp only [Tc]
    rw [h, habs]
    field_simp [hc.ne']
  have hlim0 : Tendsto
      (fun n : ℕ => c ^ 2 * (n * Var[fun ω => Real.truncate (c * |B n|) (X 0 ω); P] /
        (c * B n) ^ 2 + ((n * ∫ ω, Real.truncate (c * |B n|) (X 0 ω) ∂P) / (c * B n)) ^ 2 / n))
      atTop (𝓝 (c ^ 2 * Tc.truncVar)) := by
    simpa only [add_zero] using (hvar.add hmean_lim).const_mul (c ^ 2)
  have hlim : Tendsto
      (fun n : ℕ => c ^ 2 * (n * Var[fun ω => Real.truncate (c * |B n|) (X 0 ω); P] /
        (c * B n) ^ 2 + ((n * ∫ ω, Real.truncate (c * |B n|) (X 0 ω) ∂P) / (c * B n)) ^ 2 / n))
      atTop (𝓝 ((T.gaussVar : ℝ) + truncSecondMoment T.levyMeasure c)) := by
    rw [← hcTc]
    exact hlim0
  -- Expand the variance and the scaled second moment algebraically.
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  by_cases hBn : B n = 0
  · simp [hBn]
  · exact scaled_sq_integral_eq_variance_decomp
      (hX.memLp_truncate_comp (c * |B n|) 2) hBn hc.ne' (Nat.pos_iff_ne_zero.mp hn)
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

/-- **Scaled truncated first moments.** Let `X 0, X 1, …` be independent identically distributed
real random variables with sums `S n`. If `(S n - b n) / a n` converges in distribution to a stable
law `ν` with triplet `T`, and `c > 0`, then
`(n E[X 0; |X 0| ≤ c |a n|] - b n) / a n` converges to `c` times the drift of
`T.mapAffine (c⁻¹) 0`. -/
theorem tendsto_natCast_mul_integral_truncate_const_mul_sub_div {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {T : LevyTriplet} (hν : IsStableLaw ν) (hT : HasLevyTriplet ν T) {a b : ℕ → ℝ}
    (hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ : ℕ => P) ν) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => (n * ∫ ω, Real.truncate (c * |a n|) (X 0 ω) ∂P - b n) / a n) atTop
      (𝓝 (c * (T.mapAffine (ne_of_gt (inv_pos.mpr hc)) 0).drift)) :=
  hindep.tendsto_natCast_mul_integral_truncate_const_mul_sub_div_of_tendsto_centering
    hident hT hconv
    (hindep.tendsto_centering_div_natCast_mul_norming hident hν.not_isDegenerate hconv)
    hc (hν.levyMeasure_setOf_abs_eq hT c)
/-- Let `X 0, X 1, …` be independent identically distributed real random variables with sums `S n`,
norming constants `a n` and centering constants `b n`. If `(S n - b n) / a n` converges in
distribution to a law `ν` with triplet `T`, then `n` times the expectation of a bounded continuous
`f` vanishing near `0` at `(X 0 - b n / n) / a n` tends to `∫ f dT.levyMeasure`. -/
theorem tendsto_natCast_mul_integral_comp_sub_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {T : LevyTriplet} (hT : HasLevyTriplet ν T) {a b : ℕ → ℝ}
    (hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ : ℕ => P) ν)
    {f : ℝ → ℝ} (hf : Continuous f) {C ε : ℝ} (hC : ∀ r, |f r| ≤ C) (hε : 0 < ε)
    (hf0 : ∀ r, |r| < ε → f r = 0) :
    Tendsto (fun n : ℕ => n * ∫ ω, f ((X 0 ω - b n / n) / a n) ∂P) atTop
      (𝓝 (∫ r, f r ∂T.levyMeasure)) := by
  have hX : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  let ρ : ℕ → Measure ℝ := fun n => (P.map (X 0)).map fun x => (x - b n / n) / a n
  have hrows := (hindep.tendstoInDistribution_sum_range_sub_div_iff_iid hident (ν := ν) (a := a)
    (b := b)).1 hconv
  have hρprob (n : ℕ) : IsProbabilityMeasure (ρ n) := by unfold ρ; infer_instance
  have hav : TendstoAwayFromZero (fun n : ℕ => (n : ℝ≥0∞) • ρ n) T.levyMeasure :=
    hrows.tendstoAwayFromZero_of_iid tendsto_id hT
  -- Stage 1: rescaled laws and their vague convergence away from zero.
  have hfin := hav.tendsto_integral (f := f) hf hC hε hf0
  -- Stage 2: identify the rescaled integral with the sample integral.
  have hmap : Tendsto (fun n : ℕ => n * ∫ ω, f ((X 0 ω - b n / n) / a n) ∂P) atTop
      (𝓝 (∫ r, f r ∂T.levyMeasure)) := by
    refine hfin.congr' ?_
    filter_upwards with n
    rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
    congr 1
    have hint_eq : (∫ r, f r ∂ρ n) = ∫ ω, f ((X 0 ω - b n / n) / a n) ∂P := by
      have hg : Measurable fun x : ℝ => (x - b n / n) / a n := by fun_prop
      have hmap_eq : ρ n = P.map fun ω => (X 0 ω - b n / n) / a n := by
        dsimp only [ρ]; exact AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX
      rw [hmap_eq]
      exact integral_map (hg.comp_aemeasurable hX) hf.measurable.aestronglyMeasurable
    rw [hint_eq]
  exact hmap
/-- Let `X 0, X 1, …` be independent identically distributed real random variables with sums `S n`
and norming constants `B n`. If `S n / B n` converges in distribution to a law `ν` with triplet `T`,
then `n E[f (X 0 / B n)] → ∫ f dT.levyMeasure` for a bounded continuous `f` vanishing near `0`. -/
theorem tendsto_natCast_mul_integral_comp_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {T : LevyTriplet} (hT : HasLevyTriplet ν T) {B : ℕ → ℝ}
    (hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
      (fun _ : ℕ => P) ν)
    {f : ℝ → ℝ} (hf : Continuous f) {C ε : ℝ} (hC : ∀ r, |f r| ≤ C) (hε : 0 < ε)
    (hf0 : ∀ r, |r| < ε → f r = 0) :
    Tendsto (fun n : ℕ => n * ∫ ω, f (X 0 ω / B n) ∂P) atTop
      (𝓝 (∫ r, f r ∂T.levyMeasure)) := by
  have h := tendsto_natCast_mul_integral_comp_sub_div hindep hident hT (a := B)
    (b := fun _ : ℕ => (0 : ℝ)) (by simpa only [sub_zero] using hconv) hf hC hε hf0
  simpa only [sub_zero, zero_div] using h
/-- **Scaled truncated second moments.** Let `X 0, X 1, …` be independent identically distributed
real random variables with sums `S n`. If the uncentered sums `S n / B n` converge in distribution
to a stable law `ν` with triplet `T`, and `c > 0`, then `n` times the integral of
`(truncate (c * |B n|) (X 0) / B n) ^ 2` converges to
`T.gaussVar + truncSecondMoment T.levyMeasure c = T.gaussVar + ∫_{[-c, c]} r ^ 2 dΠ`, where
`Π = T.levyMeasure`. -/
theorem tendsto_natCast_mul_integral_truncate_const_mul_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {T : LevyTriplet} (hν : IsStableLaw ν) (hT : HasLevyTriplet ν T) {B : ℕ → ℝ}
    (hconv : TendstoInDistribution (fun n ω => (∑ i ∈ Finset.range n, X i ω) / B n) atTop id
      (fun _ : ℕ => P) ν) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => n * ∫ ω, (Real.truncate (c * |B n|) (X 0 ω) / B n) ^ 2 ∂P) atTop
      (𝓝 ((T.gaussVar : ℝ) + truncSecondMoment T.levyMeasure c)) :=
  hindep.tendsto_natCast_mul_integral_truncate_const_mul_div_sq_of_levyMeasure
    hident hT hconv hc (hν.levyMeasure_setOf_abs_eq hT c)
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
