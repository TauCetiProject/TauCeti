/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Probability.CentralLimitTheorem.ConditionalVariance
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.MeasureTheory.Measure.TotalVariation.Map
import TauCeti.Probability.Approximation.Poisson.LeCam
import TauCeti.Probability.Distributions.Bernoulli.Uniform

/-!
# Bernoulli rows: the conditional Lindeberg condition is needed

The martingale central limit theorem with conditional variances,
`TauCeti.MeasureTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_condVar`, asks that the
conditional variances `∑ⱼ E[(X n j) ^ 2 | ℱ n j]` tend in probability to a constant `σ²` and that,
for every `ε > 0`, the conditional Lindeberg sums `∑ⱼ E[(X n j) ^ 2 1{|X n j| > ε} | ℱ n j]` tend to
`0` in probability. This file shows that the second condition cannot be dropped, by the classical
example of rare events.

Row `n` consists of `n` independent centred Bernoulli variables `X n j = Bⱼ - 1/n`, `j < n`, where
`Bⱼ` is `1` with probability `1/n` and `0` otherwise. To put all rows on one probability space,
they are driven by one independent sequence `U 0, U 1, …` of real variables, with `U 1, U 2, …`
uniform on `[0, 1]`: `X n j = 1{U (j + 1) < 1/n} - 1/n`, and every row carries the natural
filtration of `U`, so that entry `j` is measurable at time `j + 1` and independent of the past at
time `j`. The variable `U 0` only enters the filtration at time `0`. Then

* `X` is a martingale difference array of bounded entries;
* its conditional variances are the constants `n⁻¹ (1 - n⁻¹)`, whose row sums `1 - n⁻¹` tend to
  `σ² = 1`;
* for every level `ε < 1` its conditional Lindeberg sums tend to `1` rather than `0`;
* its row sums, `#{j < n | U (j + 1) < 1/n} - 1` for `n ≥ 1`, converge in law to `N - 1` for a
  Poisson variable `N` of mean `1`, the law of rare events, so they converge in law to no centred
  Gaussian law: the limit charges the point `-1`, which no centred Gaussian law does.

Realizing `U` as the coordinates of the infinite product of the uniform law on the unit interval
gives a martingale difference array of square-integrable entries whose conditional variances tend
to `1`, whose conditional Lindeberg condition fails, and whose row sums are not asymptotically
Gaussian.

## Main results

* `TauCeti.Examples.ConditionalLindeberg.bernoulliArray`: the array `1{U (j + 1) < 1/n} - 1/n`.
* `TauCeti.Examples.ConditionalLindeberg.hasLaw_bernoulliArray` and
  `TauCeti.Examples.ConditionalLindeberg.iIndepFun_bernoulliArray`: its entries are centred
  Bernoulli variables of parameter `1/n`, independent within each row.
* `TauCeti.Examples.ConditionalLindeberg.isMartingaleDiffArray_bernoulliArray`: it is a
  martingale difference array.
* `TauCeti.Examples.ConditionalLindeberg.tendstoInMeasure_sum_condExp_sq_bernoulliArray`: its
  conditional variances tend to `1`.
* `TauCeti.Examples.ConditionalLindeberg.tendstoInMeasure_sum_condExp_indicator_sq_bernoulliArray`:
  its conditional Lindeberg sums tend to `1`.
* `TauCeti.Examples.ConditionalLindeberg.tendstoInDistribution_sum_bernoulliArray`: its row sums
  converge in law to a centred Poisson law.
* `TauCeti.Examples.ConditionalLindeberg.not_tendstoInDistribution_sum_bernoulliArray`: its row
  sums converge in law to no centred Gaussian law.
* `TauCeti.Examples.ConditionalLindeberg.exists_isMartingaleDiffArray_not_tendstoInDistribution`:
  the conditional Lindeberg condition cannot be dropped from the martingale central limit theorem
  with conditional variances.

The law of a thresholded uniform variable is read off from
`ProbabilityTheory.map_volume_restrict_Icc_ite_lt_eq_bernoulliMeasure` and Mathlib's Bernoulli law
`ProbabilityTheory.bernoulliMeasure`. The law of rare events follows from Le Cam's inequality
`TauCeti.Probability.tvDist_poissonBinomialMeasure_le_two_mul_sum_sq`, since convergence in total
variation implies convergence in law.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press, 2019,
  §3.6 (Poisson convergence, the law of rare events) and §8.2 (Theorem 8.2.4).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset TauCeti.MeasureTheory TauCeti.Probability
open scoped NNReal ENNReal Topology unitInterval

namespace TauCeti.Examples.ConditionalLindeberg

/-! ### Centred Bernoulli variables from a uniform variable -/

/-- The centred Bernoulli function of parameter `p`: `1 - p` below `p` and `-p` from `p` on. -/
private def bern (p x : ℝ) : ℝ := if x < p then 1 - p else -p

/-- A function of `bern p` is the piecewise constant function with values `φ (1 - p)` below `p`
and `φ (-p)` from `p` on. -/
private lemma comp_bern {E : Type*} (φ : ℝ → E) (p : ℝ) :
    φ ∘ bern p = (Set.Iio p).piecewise (fun _ ↦ φ (1 - p)) fun _ ↦ φ (-p) := by
  ext x
  by_cases hx : x < p <;> simp [bern, hx]

private lemma stronglyMeasurable_comp_bern {E : Type*} [TopologicalSpace E] (φ : ℝ → E)
    (p : ℝ) : StronglyMeasurable (φ ∘ bern p) := by
  rw [comp_bern]
  exact stronglyMeasurable_const.piecewise measurableSet_Iio stronglyMeasurable_const

private lemma measurable_bern (p : ℝ) : Measurable (bern p) :=
  (stronglyMeasurable_comp_bern id p).measurable

private lemma abs_bern_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ) : |bern p x| ≤ 1 := by
  by_cases hx : x < p
  · simp only [bern, hx, ↓reduceIte, abs_le]
    constructor <;> linarith
  · simp only [bern, hx, ↓reduceIte, abs_neg, abs_of_nonneg hp0]
    exact hp1

/-- Under the uniform law on `[0, 1]`, `bern p` has the Bernoulli law taking the value `1 - p`
with probability `p` and `-p` with probability `1 - p`. -/
private lemma map_bern (p : I) :
    (volume.restrict (Set.Icc (0 : ℝ) 1)).map (bern p) = Ber(1 - (p : ℝ), -(p : ℝ), p) := by
  unfold bern
  exact map_volume_restrict_Icc_ite_lt_eq_bernoulliMeasure _ _ p

/-! ### The Bernoulli array -/

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {U : ℕ → Ω → ℝ}

/-- The centred Bernoulli array driven by a sequence `U`: entry `j` of row `n` is
`1{U (j + 1) < 1/n} - 1/n`. When the `U j` are independent and uniform on `[0, 1]`, row `n`
consists of `n` independent centred Bernoulli variables of parameter `1/n`. -/
def bernoulliArray (U : ℕ → Ω → ℝ) (n j : ℕ) (ω : Ω) : ℝ :=
  (Set.Iio (n : ℝ)⁻¹).indicator 1 (U (j + 1) ω) - (n : ℝ)⁻¹

/-- Unfolding the definition of the Bernoulli array. -/
theorem bernoulliArray_apply (U : ℕ → Ω → ℝ) (n j : ℕ) (ω : Ω) :
    bernoulliArray U n j ω = (Set.Iio (n : ℝ)⁻¹).indicator 1 (U (j + 1) ω) - (n : ℝ)⁻¹ := (rfl)

private lemma bernoulliArray_eq_comp (n j : ℕ) :
    bernoulliArray U n j = bern (n : ℝ)⁻¹ ∘ U (j + 1) := by
  ext ω
  by_cases h : U (j + 1) ω < (n : ℝ)⁻¹ <;> simp [bernoulliArray_apply, bern, h]

private lemma inv_natCast_mem (n : ℕ) : 0 ≤ (n : ℝ)⁻¹ ∧ (n : ℝ)⁻¹ ≤ 1 :=
  ⟨inv_nonneg.2 n.cast_nonneg, Nat.cast_inv_le_one n⟩

/-- Every entry of the Bernoulli array has absolute value at most `1`. -/
theorem abs_bernoulliArray_le (n j : ℕ) (ω : Ω) : |bernoulliArray U n j ω| ≤ 1 := by
  rw [bernoulliArray_eq_comp]
  exact abs_bern_le (inv_natCast_mem n).1 (inv_natCast_mem n).2 _

/-- Entry `j` of every row of the Bernoulli array is almost everywhere measurable as soon as
`U (j + 1)` is. -/
theorem aemeasurable_bernoulliArray {n j : ℕ} (hU : AEMeasurable (U (j + 1)) μ) :
    AEMeasurable (bernoulliArray U n j) μ := by
  rw [bernoulliArray_eq_comp]
  exact (measurable_bern _).comp_aemeasurable hU

/-- The entries of the Bernoulli array are square integrable, indeed in every `Lᵖ`, on a finite
measure space. -/
theorem memLp_bernoulliArray [IsFiniteMeasure μ] {n j : ℕ} (hU : AEMeasurable (U (j + 1)) μ)
    (p : ℝ≥0∞) : MemLp (bernoulliArray U n j) p μ := by
  refine MemLp.of_bound (aemeasurable_bernoulliArray hU).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_bernoulliArray_le n j ω

/-- If `U (j + 1)` is uniform on `[0, 1]`, then entry `j` of row `n` has the centred Bernoulli law
of parameter `1/n`: it takes the value `1 - 1/n` with probability `1/n` and `-1/n` otherwise. -/
theorem hasLaw_bernoulliArray {j : ℕ}
    (hlaw : HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) (n : ℕ) :
    HasLaw (bernoulliArray U n j)
      Ber(1 - (n : ℝ)⁻¹, -(n : ℝ)⁻¹, ⟨(n : ℝ)⁻¹, inv_nonneg.2 n.cast_nonneg, Nat.cast_inv_le_one n⟩)
      μ := by
  rw [bernoulliArray_eq_comp]
  exact HasLaw.comp ⟨(measurable_bern _).aemeasurable, map_bern ⟨(n : ℝ)⁻¹, inv_natCast_mem n⟩⟩
    hlaw

/-- When the sequence `U` is independent, the entries of each row of the Bernoulli array are
independent. -/
theorem iIndepFun_bernoulliArray (hind : iIndepFun U μ) (n : ℕ) :
    iIndepFun (bernoulliArray U n) μ := by
  rw [funext (bernoulliArray_eq_comp (U := U) n)]
  exact (hind.precomp Nat.succ_injective).comp (fun _ ↦ bern (n : ℝ)⁻¹)
    fun _ ↦ measurable_bern _

/-- If `U (j + 1)` is uniform on `[0, 1]`, then entry `j` of row `n` takes the value `1 - 1/n`
with probability `1/n` and `-1/n` otherwise. -/
private lemma integral_comp_bernoulliArray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (hlaw : ∀ j, HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ) (φ : ℝ → E) (n j : ℕ) :
    ∫ ω, φ (bernoulliArray U n j ω) ∂μ =
      (n : ℝ)⁻¹ • φ (1 - (n : ℝ)⁻¹) + (1 - (n : ℝ)⁻¹) • φ (-(n : ℝ)⁻¹) := by
  exact ((hasLaw_bernoulliArray (hlaw j) n).integral_comp
    (integrable_bernoulliMeasure _ _ _ φ).1).trans (integral_bernoulliMeasure _ _ _ φ)

/-- In the Lindeberg sums of the Bernoulli array, the value `-1/n` contributes at most `1/n`, so
its contribution tends to `0`. -/
private lemma tendsto_mul_indicator_sq_neg_inv (ε : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) *
      (n * {x : ℝ | ε < |x|}.indicator (fun x ↦ x ^ 2) (-(n : ℝ)⁻¹))) atTop (𝓝 0) := by
  have h0 (n : ℕ) : 0 ≤ {x : ℝ | ε < |x|}.indicator (fun x ↦ x ^ 2) (-(n : ℝ)⁻¹) :=
    Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_inv_atTop_nhds_zero_nat
    (fun n ↦ mul_nonneg (sub_nonneg.2 (inv_natCast_mem n).2) (mul_nonneg n.cast_nonneg (h0 n)))
    fun n ↦ ?_
  have h1 : {x : ℝ | ε < |x|}.indicator (fun x ↦ x ^ 2) (-(n : ℝ)⁻¹) ≤ (n : ℝ)⁻¹ ^ 2 :=
    (Set.indicator_le_self' (fun _ _ ↦ sq_nonneg _) _).trans_eq (neg_sq _)
  have h2 : (n : ℝ) * (n : ℝ)⁻¹ ^ 2 = (n : ℝ)⁻¹ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · field_simp
  calc _ ≤ 1 * (n * (n : ℝ)⁻¹ ^ 2) :=
        mul_le_mul (by linarith [(inv_natCast_mem n).1])
          (mul_le_mul_of_nonneg_left h1 n.cast_nonneg) (mul_nonneg n.cast_nonneg (h0 n))
          zero_le_one
    _ = (n : ℝ)⁻¹ := by rw [one_mul, h2]

section NaturalFiltration

variable (hUm : ∀ j, StronglyMeasurable (U j)) (hind : iIndepFun U μ)
  (hlaw : ∀ j, HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ)

include hUm in
/-- Entry `j` of every row is measurable for the natural filtration of `U` at time `j + 1`. -/
private lemma stronglyMeasurable_comp_bernoulliArray {E : Type*} [TopologicalSpace E]
    (φ : ℝ → E) (n j : ℕ) :
    StronglyMeasurable[Filtration.natural U hUm (j + 1)] fun ω ↦ φ (bernoulliArray U n j ω) := by
  rw [bernoulliArray_eq_comp]
  exact (stronglyMeasurable_comp_bern φ _).comp_measurable
    (Filtration.stronglyAdapted_natural hUm (j + 1)).measurable

include hUm hind in
/-- A function of entry `j` is independent of the natural filtration of `U` at time `j`, so its
conditional expectation given that σ-algebra is its mean. -/
private lemma condExp_comp_bernoulliArray (φ : ℝ → ℝ) (n j : ℕ) :
    μ[fun ω ↦ φ (bernoulliArray U n j ω) | Filtration.natural U hUm j] =ᵐ[μ]
      fun _ ↦ ∫ ω, φ (bernoulliArray U n j ω) ∂μ := by
  have := hind.isProbabilityMeasure
  rw [bernoulliArray_eq_comp]
  exact condExp_indep_eq (hUm (j + 1)).measurable.comap_le (Filtration.le _ j)
    ((stronglyMeasurable_comp_bern φ _).comp_measurable (comap_measurable (U (j + 1))))
    (hind.indep_comap_natural_of_lt hUm j.lt_succ_self)

include hUm hind hlaw

/-- **The Bernoulli array is a martingale difference array** for the natural filtration of an
independent sequence `U` whose terms `U (j + 1)` are uniform on `[0, 1]`, in every row. The law of
`U 0` does not matter: it only enters the filtration. -/
theorem isMartingaleDiffArray_bernoulliArray :
    IsMartingaleDiffArray μ (fun _ ↦ Filtration.natural U hUm) (fun n ↦ n) (bernoulliArray U) where
  stronglyMeasurable n j _ := stronglyMeasurable_comp_bernoulliArray hUm id n j
  integrable n j _ := by
    have := hind.isProbabilityMeasure
    exact memLp_one_iff_integrable.1 (memLp_bernoulliArray (hUm _).measurable.aemeasurable 1)
  condExp_eq_zero n j _ := by
    refine (condExp_comp_bernoulliArray hUm hind id n j).trans (Eventually.of_forall fun _ ↦ ?_)
    rw [integral_comp_bernoulliArray hlaw id]
    simp only [id, smul_eq_mul, Pi.zero_apply]
    ring

/-- The conditional variances of the Bernoulli array are the constants `n⁻¹ (1 - n⁻¹)`. -/
private lemma condExp_sq_bernoulliArray (n j : ℕ) :
    μ[fun ω ↦ bernoulliArray U n j ω ^ 2 | Filtration.natural U hUm j] =ᵐ[μ]
      fun _ ↦ (n : ℝ)⁻¹ * (1 - (n : ℝ)⁻¹) := by
  refine (condExp_comp_bernoulliArray hUm hind (· ^ 2) n j).trans
    (Eventually.of_forall fun _ ↦ ?_)
  simp only [integral_comp_bernoulliArray hlaw (· ^ 2), smul_eq_mul]
  ring

/-- **The conditional variances of the Bernoulli array tend to `1`.** Their row sums are
`1 - n⁻¹` for `n ≠ 0`. -/
theorem tendstoInMeasure_sum_condExp_sq_bernoulliArray :
    TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range n,
      μ[fun ω ↦ bernoulliArray U n j ω ^ 2 | Filtration.natural U hUm j] ω) atTop
      (fun _ ↦ 1) := by
  have hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((n : ℝ)⁻¹ * (1 - (n : ℝ)⁻¹))) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub (1 : ℝ)
    rw [sub_zero] at h
    refine h.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    field_simp
  refine hc.tendstoInMeasure_const.congr_left fun n ↦ ?_
  filter_upwards [ae_all_iff.2 (condExp_sq_bernoulliArray hUm hind hlaw n)] with ω hω
  simp [hω]

/-- **The conditional Lindeberg sums of the Bernoulli array tend to `1`** at every level `ε < 1`,
in particular they do not tend to `0`. Once `ε < 1 - 1/n`, the value `1 - 1/n` of an entry
contributes `(1 - 1/n) ^ 2` to the row sum, while the value `-1/n` contributes at most `1/n`. -/
theorem tendstoInMeasure_sum_condExp_indicator_sq_bernoulliArray {ε : ℝ} (hε : ε < 1) :
    TendstoInMeasure μ (fun n ↦ ∑ j ∈ range n,
      μ[{ω | ε < |bernoulliArray U n j ω|}.indicator (fun ω ↦ bernoulliArray U n j ω ^ 2) |
        Filtration.natural U hUm j]) atTop (fun _ ↦ 1) := by
  set φ : ℝ → ℝ := {x | ε < |x|}.indicator fun x ↦ x ^ 2
  have hφ (n j : ℕ) : {ω | ε < |bernoulliArray U n j ω|}.indicator
      (fun ω ↦ bernoulliArray U n j ω ^ 2) = fun ω ↦ φ (bernoulliArray U n j ω) := by
    ext ω
    simp [φ, Set.indicator_apply]
  set c : ℕ → ℝ := fun n ↦
    n * ((n : ℝ)⁻¹ * φ (1 - (n : ℝ)⁻¹) + (1 - (n : ℝ)⁻¹) * φ (-(n : ℝ)⁻¹))
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  -- The value `-1/n` contributes at most `1/n`.
  have hg : Tendsto (fun n : ℕ ↦ (1 - (n : ℝ)⁻¹) * (n * φ (-(n : ℝ)⁻¹))) atTop (𝓝 0) :=
    tendsto_mul_indicator_sq_neg_inv ε
  -- The value `1 - 1/n` eventually exceeds `ε` and contributes `(1 - 1/n) ^ 2`.
  have hc : Tendsto c atTop (𝓝 1) := by
    have h := ((hinv.const_sub (1 : ℝ)).pow 2).add hg
    rw [sub_zero, one_pow, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0, hinv.eventually (Iio_mem_nhds (sub_pos.2 hε))] with n
      hn hnε
    have h1 : φ (1 - (n : ℝ)⁻¹) = (1 - (n : ℝ)⁻¹) ^ 2 := Set.indicator_of_mem (by
      simp only [Set.mem_ofPred_eq]
      rw [abs_of_nonneg (by linarith [(inv_natCast_mem n).2])]
      linarith) _
    simp only [c, h1]
    field_simp
  refine hc.tendstoInMeasure_const.congr_left fun n ↦ ?_
  have h := ae_all_iff.2 fun j ↦ condExp_comp_bernoulliArray hUm hind φ n j
  filter_upwards [h] with ω hω
  simp only [Finset.sum_apply, hφ, hω, integral_comp_bernoulliArray hlaw φ, smul_eq_mul, sum_const,
    card_range, nsmul_eq_mul, c]

end NaturalFiltration

section RowSums

variable (hind : iIndepFun U μ)
  (hlaw : ∀ j, HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ)

include hind hlaw

/-- For `n ≥ 1`, the row sum `n` of the Bernoulli array is `C - 1`, where the count
`C = #{j < n | U (j + 1) < 1/n}` has the binomial law of `n` trials of parameter `1/n`, written as
a Poisson-binomial law. -/
private lemma hasLaw_sum_bernoulliArray {n : ℕ} (hn : n ≠ 0) :
    HasLaw (fun ω ↦ ∑ j ∈ range n, bernoulliArray U n j ω)
      ((poissonBinomialMeasure fun _ : Fin n ↦
        (⟨(n : ℝ)⁻¹, inv_natCast_mem n⟩ : I)).map fun k : ℕ ↦ (k : ℝ) - 1) μ := by
  set p : I := ⟨(n : ℝ)⁻¹, inv_natCast_mem n⟩
  let B : Fin n → ℝ → ℕ := fun _ x ↦ if x < p then 1 else 0
  have hB (j : Fin n) : Measurable (B j) :=
    Measurable.ite measurableSet_Iio measurable_const measurable_const
  have hlawB : HasLaw (fun ω ↦ ∑ j : Fin n, B j (U (j + 1) ω))
      (poissonBinomialMeasure fun _ : Fin n ↦ p) μ := by
    refine iIndepFun.hasLaw_sum_poissonBinomialMeasure ?_ fun j ↦
      HasLaw.comp ⟨(hB j).aemeasurable, map_volume_restrict_Icc_ite_lt_eq_bernoulliMeasure _ _ p⟩
        (hlaw j)
    exact (hind.precomp (Nat.succ_injective.comp Fin.val_injective)).comp B hB
  refine (HasLaw.comp ⟨by fun_prop, rfl⟩ hlawB).congr (Eventually.of_forall fun ω ↦ ?_)
  have h (j : ℕ) : bernoulliArray U n j ω =
      ((if U (j + 1) ω < p then 1 else 0 : ℕ) : ℝ) - (n : ℝ)⁻¹ := by
    by_cases hj : U (j + 1) ω < (n : ℝ)⁻¹ <;> simp [bernoulliArray_apply, p, hj]
  simp only [Function.comp_apply, h, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn : (n : ℝ) ≠ 0), B, Nat.cast_sum,
    ← Fin.sum_univ_eq_sum_range fun j ↦ ((if U (j + 1) ω < p then 1 else 0 : ℕ) : ℝ)]

/-- **The law of rare events for the Bernoulli array.** Its row sums,
`#{j < n | U (j + 1) < 1/n} - 1` for `n ≥ 1`, converge in law to `N - 1` for any random variable
`N` with the Poisson law of mean `1`. By Le Cam's inequality, their laws are within total variation
distance `2/n` of that limit law. -/
theorem tendstoInDistribution_sum_bernoulliArray [IsProbabilityMeasure μ] {Ω' : Type*}
    [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {N : Ω' → ℝ} (hN : HasLaw N Po(ℝ, 1) μ') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ range n, bernoulliArray U n j ω) atTop
      (fun ω' ↦ N ω' - 1) (fun _ ↦ μ) μ' where
  forall_aemeasurable n :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ aemeasurable_bernoulliArray (hlaw j).aemeasurable
  aemeasurable_limit := hN.aemeasurable.sub_const 1
  tendsto := by
    have hlim : μ'.map (fun ω' ↦ N ω' - 1) = Po(1).map fun k : ℕ ↦ (k : ℝ) - 1 := by
      rw [(HasLaw.fun_comp (Y := fun x : ℝ ↦ x - 1) ⟨by fun_prop, rfl⟩ hN).map_eq,
        Measure.map_map (by fun_prop) (by fun_prop), Function.comp_def]
    refine ProbabilityMeasure.tendsto_of_tendsto_tvDist (squeeze_zero' (by simp [tvDist_nonneg])
      ?_ (by simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2))
    filter_upwards [eventually_ne_atTop 0] with n hn
    set p : I := ⟨(n : ℝ)⁻¹, inv_natCast_mem n⟩
    have hp : ∑ _ : Fin n, unitInterval.toNNReal p = 1 := by
      ext
      simp [p, Nat.cast_ne_zero.2 hn]
    have hsq : 2 * ∑ _ : Fin n, (p : ℝ) ^ 2 = 2 * (n : ℝ)⁻¹ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, p]
      field_simp
    simp only [Measure.coe_toProbabilityMeasure, hlim,
      (hasLaw_sum_bernoulliArray hind hlaw hn).map_eq]
    rw [← hsq, ← hp]
    exact (tvDist_map_le _ _ (by fun_prop)).trans
      (tvDist_poissonBinomialMeasure_le_two_mul_sum_sq _)

/-- **The row sums of the Bernoulli array are not asymptotically Gaussian**: they converge in law
to no centred Gaussian law `N(0, v)`, degenerate or not. Their limit law, that of `N - 1` for a
Poisson variable `N` of mean `1`, charges the point `-1`. -/
theorem not_tendstoInDistribution_sum_bernoulliArray [IsProbabilityMeasure μ] (v : ℝ≥0)
    {Ω' : Type*} [MeasurableSpace Ω']
    {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 v) μ') :
    ¬ TendstoInDistribution (fun n ω ↦ ∑ j ∈ range n, bernoulliArray U n j ω) atTop Z
      (fun _ ↦ μ) μ' := by
  intro h
  have hlaw := tendstoInDistribution_unique _ h
    (tendstoInDistribution_sum_bernoulliArray hind hlaw (HasLaw.id (μ := Po(ℝ, 1))))
  have hpt := congrArg (fun ν : Measure ℝ ↦ ν {-1}) hlaw
  simp only [hZ.map_eq] at hpt
  -- The Gaussian law does not charge `-1`.
  have hG : gaussianReal 0 v {-1} = 0 := by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · have := nullSingletonClass_gaussianReal (μ := 0) hv
      exact measure_singleton _
  -- The law of `N - 1` charges `-1` with mass `P(N = 0) = e⁻¹`.
  have hP : (Po(ℝ, 1).map fun x : ℝ ↦ x - 1) {-1} ≠ 0 := by
    rw [Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      Measure.map_apply measurable_from_nat (by measurability)]
    have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' ((fun x : ℝ ↦ x - 1) ⁻¹' {-1}) = {0} := by
      ext k
      simp
    rw [hpre, poissonMeasure_singleton]
    simp [Real.exp_pos]
  exact hP (hpt.symm.trans hG)

end RowSums

/-- **The conditional Lindeberg condition cannot be dropped from the martingale central limit
theorem with conditional variances.** There is a martingale difference array `X` of
square-integrable entries, with row lengths `n` and one filtration `ℱ` for all rows, whose
conditional variances `∑_{j < n} E[(X n j) ^ 2 | ℱ j]` tend in probability to `1` and whose
conditional Lindeberg sums do not all tend to `0`, while its row sums converge in law to no centred
Gaussian law. -/
theorem exists_isMartingaleDiffArray_not_tendstoInDistribution :
    ∃ (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ m) (X : ℕ → ℕ → Ω → ℝ),
      IsMartingaleDiffArray μ (fun _ ↦ ℱ) (fun n ↦ n) X ∧ (∀ n j, MemLp (X n j) 2 μ) ∧
      TendstoInMeasure μ (fun n ω ↦ ∑ j ∈ range n, μ[fun ω ↦ X n j ω ^ 2 | ℱ j] ω) atTop
        (fun _ ↦ 1) ∧
      (¬ ∀ ε : ℝ, 0 < ε → TendstoInMeasure μ (fun n ↦ ∑ j ∈ range n,
        μ[{ω | ε < |X n j ω|}.indicator (fun ω ↦ X n j ω ^ 2) | ℱ j]) atTop 0) ∧
      ∀ (v : ℝ≥0) {Ω' : Type} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
        {Z : Ω' → ℝ}, HasLaw Z (gaussianReal 0 v) μ' →
        ¬ TendstoInDistribution (fun n ω ↦ ∑ j ∈ range n, X n j ω) atTop Z (fun _ ↦ μ) μ' := by
  set μ : Measure (ℕ → I) := Measure.infinitePi fun _ ↦ volume
  set U : ℕ → (ℕ → I) → ℝ := fun j ω ↦ ω j
  have hUm (j : ℕ) : StronglyMeasurable (U j) :=
    (measurable_subtypeVal.comp (measurable_pi_apply j)).stronglyMeasurable
  have hind : iIndepFun U μ := iIndepFun_infinitePi fun _ ↦ measurable_subtypeVal
  have hlaw (j : ℕ) : HasLaw (U (j + 1)) (volume.restrict (Set.Icc 0 1)) μ :=
    (unitInterval.measurePreserving_subtypeVal.comp
      (measurePreserving_eval_infinitePi _ (j + 1))).hasLaw
  refine ⟨ℕ → I, inferInstance, μ, inferInstance, Filtration.natural U hUm, bernoulliArray U,
    isMartingaleDiffArray_bernoulliArray hUm hind hlaw,
    fun _ _ ↦ memLp_bernoulliArray (hUm _).measurable.aemeasurable 2,
    tendstoInMeasure_sum_condExp_sq_bernoulliArray hUm hind hlaw, fun hL ↦ ?_,
    fun v _ _ _ _ _ hZ ↦ not_tendstoInDistribution_sum_bernoulliArray hind hlaw v hZ⟩
  have h := tendstoInMeasure_ae_unique (hL (1 / 2) (by norm_num))
    (tendstoInMeasure_sum_condExp_indicator_sq_bernoulliArray hUm hind hlaw (by norm_num))
  obtain ⟨ω, hω⟩ := h.exists
  simp at hω

end TauCeti.Examples.ConditionalLindeberg
