/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.Independence.IdenticallyDistributed
public import TauCeti.Analysis.Convex.FiniteMean
-- Public: the statement is about `Measure.infinitePi`.
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import TauCeti.Algebra.BigOperators.Finset.Pairs
import Mathlib.Probability.Independence.Integrable
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.SpecialFunctions.Choose
import TauCeti.Analysis.SpecificLimits.Cesaro.Basic
import TauCeti.Data.Nat.Pairing.Square
import TauCeti.Probability.ProductMeasure

/-!
# Laws of large numbers

Mathlib's `ProbabilityTheory.strong_law_ae` takes a sequence of pairwise independent, identically
distributed, integrable random variables on an abstract probability space. We apply it to an
i.i.d. sequence with common law `P` (`TauCeti.IsIndependentIdenticallyDistributed`). For a
`P`-integrable statistic `s` with values in a real Banach space, the sample means converge almost
surely to `∫ s dP`. For the same Banach-valued statistics we also prove convergence in measure
and convergence in probability under the finite powers `Measure.pi fun _ : Fin n ↦ P`.
For `0 < r < ∞`, the `L^r` norms of the sample means of a pairwise independent, identically
distributed `L^{max r 1}` sequence converge to the norm of the mean.
The strong law on the canonical model is the special case where the sequence consists of the
coordinate maps of `Measure.infinitePi fun _ : ℕ => P`.

We also state the strong law for the sample mean `TauCeti.finiteMean` and prove the
infinite-mean extension for
real variables whose positive part has infinite mean and whose negative part has finite mean: their
averages tend almost surely to infinity. This form permits inverting sums in renewal and occupation
limit theorems without a finite-mean hypothesis. For real variables of nonzero mean, the partial
sums tend almost surely to `+∞` or `-∞` according to the sign of the mean; this controls the
supremum of a random walk with drift.

For variables with no moment assumptions, the fraction of coordinates whose norm exceeds a
threshold tending to infinity still tends almost surely to zero. The event is simultaneous for
all diverging thresholds; this is useful for removing large entries by rank bounds.

For a square-integrable sequence with the normalization `1 / √n` of the central limit theorem, the
sums of squares up to `⌊n t⌋` converge in probability to `t` times the second moment.

For an array indexed by the strictly increasing pairs of natural numbers, the strictly upper
entries of an `n × n` corner form an initial segment of length `n.choose 2` in column order. For an
array indexed by `ℕ × ℕ`, the entries of the square corner `Fin n × Fin n` form the initial
segment of length `n ^ 2` of the shell-by-shell enumeration `Nat.unpair`. In both cases the strong
law then controls the averages over these corners.

The file starts with convergence results for Mathlib's truncations `ProbabilityTheory.truncation`,
which replace the values of a function outside `(-A, A]` by `0`.

## Main results

* `ProbabilityTheory.tendsto_truncation`, `ProbabilityTheory.tendsto_integral_truncation_pow` — as
  `A → ∞`, the truncations of `f` converge pointwise to `f`, and the integrals of their `n`-th
  powers converge to the one of `f ^ n` if `f` is in `Lⁿ`.
* `TauCeti.ae_tendsto_sampleMean_of_hasLaw` — the strong law for a statistic of pairwise independent
  samples of a common law.
* `TauCeti.ae_tendsto_sampleMean_of_iid` and `TauCeti.tendstoInMeasure_sampleMean_of_iid` —
  the strong and weak laws for statistics of an i.i.d. sequence.
* `TauCeti.tendsto_finiteMean_ae` — the sample means of a pairwise independent, identically
  distributed, integrable sequence converge almost surely to the common mean.
* `TauCeti.tendsto_eLpNorm_inv_smul_sum_range` — for `0 < r < ∞`, the `L^r` norms of the sample
  means of a pairwise independent, identically distributed `L^{max r 1}` sequence converge to the
  norm of the mean.
* `MeasureTheory.MemLp.tendstoInMeasure_sum_range_floor_inv_sqrt_mul_sq` — the sums of squares of
  `X j / √n` over `j < ⌊n t⌋` converge in probability to `t` times the second moment of `X 0`.
* `TauCeti.Probability.strong_law_ae_infinitePi` — for `f` integrable against `Q`, the averages
  `n⁻¹ • ∑_{i < n} f (xᵢ)` converge `Q^{⊗ℕ}`-almost everywhere to `∫ f dQ`.
* `TauCeti.Probability.tendstoInProbability_sampleMean_pi` — the weak law for samples of size `n`:
  under the laws `Measure.pi fun _ : Fin n ↦ P` the sample means of a `P`-integrable statistic
  converge in probability to its mean.
* `TauCeti.Probability.ae_tendsto_card_filter_mem_div` — the fraction of the first `n`
  coordinates lying in a measurable set `s` tends `Q^{⊗ℕ}`-almost everywhere to `Q.real s`.
* `TauCeti.Probability.measurableSet_tendsto_average_integral` — the corresponding convergence
  event is measurable when the probability measure is allowed to vary.
* `TauCeti.Probability.measure_compl_tendsto_average_integral_eq_zero` — the tagged product law
  `δ_Q ⊗ Q^{⊗ℕ}` gives that event full measure.
* `TauCeti.Probability.strong_law_ae_real_of_lintegral_eq_top` — real i.i.d. averages diverge
  almost surely to `+∞` when the positive part has infinite extended mean and the negative part
  finite extended mean; pairwise independence suffices.
* `TauCeti.Probability.ae_tendsto_sum_atTop_of_integral_pos` and
  `TauCeti.Probability.ae_tendsto_sum_atBot_of_integral_neg` — a random walk with pairwise
  independent, identically distributed real increments of positive (negative) mean tends almost
  surely to `+∞` (`-∞`).
* `TauCeti.Probability.ae_tendsto_card_filter_norm_gt_div` — empirical tail frequencies at
  diverging thresholds tend almost surely to zero, without a moment assumption.
* `TauCeti.Probability.ae_tendsto_inv_smul_sum_finStrictUpper` — the averages of a pairwise
  independent, identically distributed Banach-valued array over the strictly upper corners
  `FinStrictUpper n` converge almost surely to the common mean.
* `TauCeti.Probability.ae_tendsto_inv_smul_sum_fin_prod_fin` — the same for the averages of an
  array indexed by `ℕ × ℕ` over its square corners `Fin n × Fin n`.

## Implementation

The strong law for an i.i.d. sequence is Mathlib's, applied to `ω ↦ s (X i ω)`: integrability and
the value `∫ s dP` of the limit are transported along the common law `P`. The coordinates of the
countable power are i.i.d. by
`MeasureTheory.Measure.isIndependentIdenticallyDistributed_eval_infinitePi`, so the strong law on
the canonical model is a special case, and nothing is reproved about product measures.

The statistic `s` need only be almost-everywhere strongly measurable, as `Integrable s P` gives:
since every `X i` has law `P`, `s` is almost-everywhere measurable for the law of each `X i`,
which is what `IdentDistrib.comp_of_aemeasurable` and `iIndepFun.comp₀` need to transfer identical
distribution and independence to the summands. The measurable tagged form below still assumes its
integrand measurable, as measurability of its convergence event requires.

The measurable tagged form packages the same theorem for integration over a random law. This is
general probability theory with no exchangeability in its statements. It is used by the conditional
strong law for conditionally i.i.d. processes in
`TauCeti.Probability.Exchangeability.ConditionallyIID.StrongLaw`, where the conditional statement is
reduced fibrewise to this one over the mixing law.

The infinite-mean extension applies Mathlib's strong law to bounded truncations of the positive
part and to the integrable negative part, and uses monotone convergence to make the truncated
expectations arbitrarily large.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998, §2.2,
  Proposition 2.16 and the remark following it, pp. 15–16.
* William Feller, *An Introduction to Probability Theory and Its Applications*, vol. II,
  2nd edition, Wiley, 1971, Chapter XI, §1 (infinite-mean renewal limits).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory

open scoped Topology ENNReal NNReal

namespace ProbabilityTheory

variable {α : Type*}

/-- Truncations of a strongly measurable function are strongly measurable. This is the version of
Mathlib's `MeasureTheory.AEStronglyMeasurable.truncation` without a measure. -/
theorem _root_.MeasureTheory.StronglyMeasurable.truncation {_ : MeasurableSpace α} {f : α → ℝ}
    (hf : StronglyMeasurable f) (A : ℝ) : StronglyMeasurable (truncation f A) := by
  simpa only [ProbabilityTheory.truncation] using
    ((measurable_id.indicator measurableSet_Ioc).comp hf.measurable).stronglyMeasurable

/-- The truncations of a function converge pointwise to the function. -/
theorem tendsto_truncation (f : α → ℝ) (x : α) :
    Tendsto (truncation f · x) atTop (𝓝 (f x)) :=
  tendsto_const_nhds.congr' ((eventually_gt_atTop |f x|).mono fun _ h ↦ (truncation_eq_self h).symm)

/-- The integrals of the `n`-th powers of the truncations of a function in `Lⁿ` converge to the
integral of its `n`-th power. Mathlib's `ProbabilityTheory.tendsto_integral_truncation` is the case
`n = 1`. -/
theorem tendsto_integral_truncation_pow {_ : MeasurableSpace α} {μ : Measure α} {f : α → ℝ} {n : ℕ}
    (hf : MemLp f n μ) :
    Tendsto (fun A ↦ ∫ x, truncation f A x ^ n ∂μ) atTop (𝓝 (∫ x, f x ^ n ∂μ)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  refine tendsto_integral_filter_of_dominated_convergence (‖f ·‖ ^ n)
    (.of_forall fun A ↦ hf.aestronglyMeasurable.truncation.pow n)
    (.of_forall fun A ↦ .of_forall fun x ↦ ?_) (hf.integrable_norm_pow hn)
    (.of_forall fun x ↦ (tendsto_truncation f x).pow n)
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (abs_truncation_le_abs_self f A x) n

end ProbabilityTheory

namespace TauCeti

/-- **Strong consistency of the sample mean.** For a pairwise independent, identically
distributed sequence of integrable random vectors in a real Banach space, the sample mean of the
first `R` terms converges almost surely to the mean. This is Etemadi's strong law of large
numbers. -/
theorem tendsto_finiteMean_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (Z : ℕ → Ω → E)
    (hZ : Integrable (Z 0) μ) (hind : Pairwise fun i j ↦ Z i ⟂ᵢ[μ] Z j)
    (hident : ∀ i, IdentDistrib (Z i) (Z 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun R : ℕ ↦ finiteMean ℝ (fun r : Fin R ↦ Z r ω)) atTop (𝓝 μ[Z 0]) := by
  filter_upwards [strong_law_ae Z hZ hind hident] with ω hω
  simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin,
    Fin.sum_univ_eq_sum_range fun i ↦ Z i ω] using hω

/-- **Convergence of the moments of sample means.** For a pairwise independent, identically
distributed sequence with values in a real Banach space and `0 < r < ∞`, if the terms lie in
`L^{max r 1}`, then the `L^r` norms of the sample means `n⁻¹ • ∑_{i < n} X i` converge to the norm
of the mean. -/
theorem tendsto_eLpNorm_inv_smul_sum_range {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] (X : ℕ → Ω → E) {r : ℝ≥0∞}
    (hr0 : r ≠ 0) (hr : r ≠ ∞) (hX : MemLp (X 0) (max r 1) μ)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) r μ) atTop
      (𝓝 ‖μ[X 0]‖ₑ) := by
  set c := μ[X 0]
  set q := max r 1
  have hq : 1 ≤ q := le_max_right _ _
  have hmeas (n : ℕ) :
      AEStronglyMeasurable (fun ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) μ :=
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦
      ((hident i).memLp_iff.2 hX).aestronglyMeasurable).const_smul _
  have hconst (t : ℝ≥0∞) (ht : t ≠ 0) : eLpNorm (fun _ : Ω ↦ c) t μ = ‖c‖ₑ := by
    simp [eLpNorm_const c ht (IsProbabilityMeasure.ne_zero μ)]
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · -- Lower bound: Fatou's lemma along the almost sure convergence of the strong law.
    rw [← hconst r hr0]
    exact Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ aestronglyMeasurable_const
      (strong_law_ae X (hX.integrable hq) hindep hident)
  · -- Upper bound: compare with `L^q`, then use Minkowski's inequality and the `L^q` strong law.
    have hL := (strong_law_Lp hq (max_ne_top hr ENNReal.one_ne_top) X hX hindep hident).add_const
      ‖c‖ₑ
    rw [zero_add] at hL
    rw [← hL.limsup_eq]
    refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
    calc eLpNorm (fun ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) r μ
        ≤ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω) q μ :=
          eLpNorm_le_eLpNorm_of_exponent_le (le_max_left _ _)
      _ ≤ eLpNorm (fun ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω - c) q μ +
            eLpNorm (fun _ : Ω ↦ c) q μ := by
          refine (le_of_eq ?_).trans (eLpNorm_add_le (μ := μ)
            (f := fun ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, X i ω - c) (g := fun _ ↦ c) hq)
          congr 1
          ext ω
          simp
      _ = _ := by rw [hconst q (zero_lt_one.trans_le hq).ne']

/-- **The law of large numbers for the squares, in the normalization of the central limit theorem.**
For a pairwise independent, identically distributed sequence of square-integrable real random
variables, the sums `∑_{j < ⌊n t⌋} (X j / √n) ^ 2` converge in probability to `t 𝔼[(X 0) ^ 2]`, for
every `t ≥ 0`. -/
theorem _root_.MeasureTheory.MemLp.tendstoInMeasure_sum_range_floor_inv_sqrt_mul_sq {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ℕ → Ω → ℝ} (hX : MemLp (X 0) 2 μ)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (t : ℝ≥0) :
    TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ ∑ j ∈ Finset.range ⌊(n : ℝ≥0) * t⌋₊, ((√n)⁻¹ * X j ω) ^ 2) atTop
      fun _ ↦ (∫ ω, X 0 ω ^ 2 ∂μ) * t := by
  by_cases h0 : X 0 =ᵐ[μ] 0
  · -- All the variables vanish almost everywhere. Here `μ` may be infinite.
    have hzero : ∀ᵐ ω ∂μ, ∀ j, X j ω = 0 :=
      ae_all_iff.2 fun j ↦ (hident j).symm.ae_snd (measurableSet_singleton (0 : ℝ)) h0
    have hint : ∫ ω, X 0 ω ^ 2 ∂μ = 0 :=
      integral_eq_zero_of_ae (h0.mono fun ω hω ↦ by simp [hω])
    refine TendstoInMeasure.congr (f := fun _ _ ↦ 0) (g := fun _ ↦ 0) (fun n ↦ ?_)
      (.of_forall fun _ ↦ by simp [hint]) fun ε hε ↦ by simp [hε.not_ge]
    filter_upwards [hzero] with ω hω
    simp [hω]
  have : IsProbabilityMeasure μ :=
    MemLp.isProbabilityMeasure_of_indepFun (X 0) (X 1) two_ne_zero ENNReal.ofNat_ne_top hX h0
      (hindep zero_ne_one)
  have hsq : Measurable fun x : ℝ ↦ x ^ 2 := by fun_prop
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
    (((hident j).aemeasurable_fst.const_mul _).pow_const 2).aestronglyMeasurable) ?_
  have hslln := strong_law_ae_real (fun j ω ↦ X j ω ^ 2) hX.integrable_sq
    (fun i j hij ↦ (hindep hij).comp hsq hsq) fun j ↦ (hident j).comp hsq
  simp only [div_eq_inv_mul] at hslln
  filter_upwards [hslln] with ω hω using hω.sum_range_floor_mul_inv_sqrt_mul_sq t

section IID

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- **The strong law for pairwise independent samples of a common law**. The sample mean of a
`P`-integrable Banach-valued statistic `s` converges almost surely to `∫ s dP`. -/
theorem ae_tendsto_sampleMean_of_hasLaw {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {μ : Measure Ω} {P : Measure E} {X : ℕ → Ω → E}
    (hX : ∀ i, HasLaw (X i) P μ) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) {s : E → G}
    (hint : Integrable s P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (X i ω)) atTop
      (𝓝 (∫ x, s x ∂P)) := by
  borelize G
  have hs (i : ℕ) : AEMeasurable s (μ.map (X i)) := by
    rw [(hX i).map_eq]
    exact hint.1.aemeasurable
  rw [← (hX 0).integral_comp hint.1]
  simpa only [Function.comp_apply] using
    strong_law_ae (fun i ↦ s ∘ X i) ((hX 0).integrable_comp hint)
      (fun i j hij ↦ (hindep hij).comp₀ (hX i).aemeasurable (hX j).aemeasurable (hs i) (hs j))
      (fun i ↦ ((hX i).identDistrib (hX 0)).comp_of_aemeasurable (hs i))

/-- **The strong law for an i.i.d. sequence**. The sample mean of a `P`-integrable Banach-valued
statistic `s` converges almost surely to `∫ s dP`. -/
theorem ae_tendsto_sampleMean_of_iid {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] {μ : Measure Ω} {P : Measure E} {X : ℕ → Ω → E}
    (hiid : IsIndependentIdenticallyDistributed μ X P) {s : E → G} (hint : Integrable s P) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (X i ω)) atTop
      (𝓝 (∫ x, s x ∂P)) :=
  ae_tendsto_sampleMean_of_hasLaw hiid.hasLaw (fun _ _ hij ↦ hiid.iIndepFun.indepFun hij) hint

/-- **The weak law of large numbers**: the sample mean `n⁻¹ ∑_{i<n} s (X i)` of an integrable
statistic `s` of an i.i.d. sequence converges in probability to `∫ s dP`. -/
theorem tendstoInMeasure_sampleMean_of_iid {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [CompleteSpace G] (μ : Measure Ω) (P : Measure E) (X : ℕ → Ω → E)
    (hiid : IsIndependentIdenticallyDistributed μ X P) (s : E → G) (hint : Integrable s P) :
    TendstoInMeasure μ (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, s (X i ω)) atTop
      (fun _ ↦ ∫ x, s x ∂P) := by
  have := hiid.iIndepFun.isProbabilityMeasure
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ ?_)
    (ae_tendsto_sampleMean_of_iid hiid hint)
  exact (integrable_finsetSum _ fun i _ ↦
    (hiid.hasLaw i).integrable_fun_comp hint).aestronglyMeasurable.const_smul _

end IID

namespace Probability

variable {α : Type*} [MeasurableSpace α] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The strong law of large numbers on the canonical i.i.d. model.** For an `f` integrable
against `Q`, the averages of `f` along the coordinates of `Q^{⊗ℕ}` converge almost
everywhere to `∫ f dQ`.

This is `TauCeti.ae_tendsto_sampleMean_of_iid` for the coordinate process of a countable power; it
is the form in which a statement about *some* i.i.d. sequence becomes a statement about the product
measure itself, and so can be integrated over a mixing law. -/
theorem strong_law_ae_infinitePi (Q : Measure α) [IsProbabilityMeasure Q] {f : α → E}
    (hint : Integrable f Q) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => Q),
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (x i)) atTop
        (𝓝 (∫ y, f y ∂Q)) :=
  ae_tendsto_sampleMean_of_iid Q.isIndependentIdenticallyDistributed_eval_infinitePi hint

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The weak law of large numbers for samples of size `n`.** For a probability measure `P` and
a `P`-integrable statistic `s` with values in a real Banach space, the sample mean
`n⁻¹ ∑ᵢ s (xᵢ)` of `x : Fin n → α` under `Measure.pi fun _ : Fin n ↦ P` converges in
probability to `∫ s dP`. These laws live on different spaces as `n` grows. -/
theorem tendstoInProbability_sampleMean_pi (P : Measure α) [IsProbabilityMeasure P] {s : α → E}
    (hint : Integrable s P) :
    TendstoInProbability (fun n : ℕ ↦ Measure.pi fun _ : Fin n ↦ P)
      (fun (n : ℕ) x ↦ (n : ℝ)⁻¹ • ∑ i, s (x i)) atTop (∫ x, s x ∂P) := by
  set Q : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ P
  -- The first `n` coordinates of the countable power have the finite power as their law.
  have hmp (n : ℕ) : MeasurePreserving (fun x : ℕ → α ↦ fun i : Fin n ↦ x i) Q
      (Measure.pi fun _ : Fin n ↦ P) :=
    TauCeti.measurePreserving_infinitePi_pi_comp_of_injective (fun _ : ℕ ↦ P)
      (Fin.val_injective (n := n))
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun x : Fin n → α ↦ (n : ℝ)⁻¹ • ∑ i, s (x i))
      (Measure.pi fun _ : Fin n ↦ P) :=
    (Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ hint.1.comp_quasiMeasurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ P) i).quasiMeasurePreserving).const_smul _
  have hQ : TendstoInMeasure Q (fun (n : ℕ) (x : ℕ → α) ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, s (x i))
      atTop fun _ ↦ ∫ x, s x ∂P := by
    have hsum (n : ℕ) (x : ℕ → α) := Fin.sum_univ_eq_sum_range (fun i ↦ s (x i)) n
    simp_rw [hsum]
    exact tendstoInMeasure_sampleMean_of_iid Q P _
      P.isIndependentIdenticallyDistributed_eval_infinitePi s hint
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦
    (tendstoInMeasure_iff_dist.1 hQ ε hε).congr fun n ↦ ?_
  exact (hmp n).measure_preimage
    (aestronglyMeasurable_const.nullMeasurableSet_le ((hmeas n).dist aestronglyMeasurable_const))

/-- **The strong law for empirical frequencies.** For a measurable set `s`, the fraction of the
first `n` coordinates lying in `s` tends `Q^{⊗ℕ}`-almost everywhere to `Q.real s`. -/
theorem ae_tendsto_card_filter_mem_div (Q : Measure α) [IsProbabilityMeasure Q] {s : Set α}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) :
    ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => Q),
      Tendsto (fun n : ℕ => (((Finset.range n).filter fun i => x i ∈ s).card : ℝ) / n) atTop
        (𝓝 (Q.real s)) := by
  filter_upwards [strong_law_ae_infinitePi Q ((integrable_const (1 : ℝ)).indicator hs)] with x hx
  rw [integral_indicator_const _ hs, smul_eq_mul, mul_one] at hx
  refine hx.congr fun n => ?_
  simp [Set.indicator_apply, Finset.sum_boole, inv_mul_eq_div]

variable [SecondCountableTopology E]

omit [CompleteSpace E] in
/-- The set of a probability measure and a path for which the path averages of `f` converge to its
integral against that measure is measurable. -/
theorem measurableSet_tendsto_average_integral {f : α → E} (hf : Measurable f) :
    MeasurableSet {z : ProbabilityMeasure α × (ℕ → α) |
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (z.2 i)) atTop
        (𝓝 (∫ y, f y ∂(z.1 : Measure α)))} :=
  MeasureTheory.measurableSet_tendsto_fun
    (fun _n => (Finset.measurable_sum _ fun i _ =>
      hf.comp ((measurable_pi_apply i).comp measurable_snd)).const_smul _)
    ((hf.stronglyMeasurable.integral_kernel
      (κ := ⟨((↑) : ProbabilityMeasure α → Measure α), measurable_subtypeVal⟩)).measurable.comp
        measurable_fst)

/-- The tagged i.i.d. product law `δ_Q ⊗ Q^{⊗ℕ}` gives full measure to the event that the path
averages of `f` converge to its integral against `Q`. -/
theorem measure_compl_tendsto_average_integral_eq_zero {f : α → E} (hf : Measurable f)
    (Q : ProbabilityMeasure α) (hint : Integrable f (Q : Measure α)) :
    ((Measure.dirac Q).prod (Measure.infinitePi fun _ : ℕ => (Q : Measure α)))
      {z : ProbabilityMeasure α × (ℕ → α) |
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (z.2 i)) atTop
          (𝓝 (∫ y, f y ∂(z.1 : Measure α)))}ᶜ = 0 := by
  have hsl : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => (Q : Measure α)),
      (Q, x) ∈ {z : ProbabilityMeasure α × (ℕ → α) |
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, f (z.2 i)) atTop
          (𝓝 (∫ y, f y ∂(z.1 : Measure α)))} := by
    filter_upwards [strong_law_ae_infinitePi (Q : Measure α) hint] with x hx
    simpa only [Set.mem_ofPred_eq] using hx
  rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left
    (measurableSet_tendsto_average_integral hf).compl]
  exact ae_iff.mp hsl

section InfiniteMean

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- For pairwise independent identically distributed real random variables whose positive part
has infinite extended mean and whose negative part has finite extended mean, the sample averages
tend almost surely to infinity. This is the strong law with mean `+∞`. -/
theorem strong_law_ae_real_of_lintegral_eq_top (X : ℕ → Ω → ℝ)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hneg : ∫⁻ ω, ENNReal.ofReal (-X 0 ω) ∂μ ≠ ⊤)
    (hmean : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂μ = ⊤) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / n) atTop atTop := by
  -- `Y k` truncates the positive part at `k`; `N` is the negative part, so `X ≥ Y k - N`.
  let Y (k n : ℕ) (ω : Ω) : ℝ := min (max (X n ω) 0) k
  let N (n : ℕ) (ω : Ω) : ℝ := max (-X n ω) 0
  have hYm (k : ℕ) : Measurable (fun x : ℝ ↦ min (max x 0) (k : ℝ)) :=
    (measurable_id.max measurable_const).min measurable_const
  have hNm : Measurable (fun x : ℝ ↦ max (-x) 0) := measurable_id.neg.max measurable_const
  have hYpos (k : ℕ) (ω : Ω) : 0 ≤ Y k 0 ω := le_min (le_max_right _ _) (Nat.cast_nonneg k)
  have hYi (k : ℕ) : Integrable (Y k 0) μ := by
    refine (integrable_const (k : ℝ)).mono'
      ((hYm k).comp_aemeasurable (hid 0).aemeasurable_fst).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    simpa only [Y, Real.norm_eq_abs, abs_of_nonneg (hYpos k ω)]
      using min_le_right (max (X 0 ω) 0) (k : ℝ)
  have hNi : Integrable (N 0) μ := by
    refine (lintegral_ofReal_ne_top_iff_integrable
      (hNm.comp_aemeasurable (hid 0).aemeasurable_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ le_max_right _ _)).1 ?_
    simpa [Function.comp_def] using hneg
  -- Monotone convergence prevents all truncated expectations from sharing a finite bound.
  have hlarge (b : ℝ) : ∃ k, b < ∫ ω, Y k 0 ω ∂μ := by
    by_contra! h
    have hsup : (fun ω ↦ ENNReal.ofReal (X 0 ω)) =
        fun ω ↦ ⨆ k : ℕ, ENNReal.ofReal (Y k 0 ω) := by
      funext ω
      apply le_antisymm
      · obtain ⟨k, hk⟩ := exists_nat_ge (max (X 0 ω) 0)
        exact le_iSup_of_le k (by simp [Y, min_eq_left hk])
      · -- `ENNReal.ofReal` already sends the negative values cut off by `max` to zero.
        exact iSup_le fun k ↦ (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (by simp)
    have hbound : ∫⁻ ω, ENNReal.ofReal (X 0 ω) ∂μ ≤ ENNReal.ofReal b := by
      rw [hsup, lintegral_iSup']
      · refine iSup_le fun k ↦ ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (hYi k)
          (Filter.Eventually.of_forall (hYpos k))]
        exact ENNReal.ofReal_le_ofReal (h k)
      · intro k
        exact (hYm k).ennreal_ofReal.comp_aemeasurable
          (hid 0).aemeasurable_fst
      · exact Filter.Eventually.of_forall fun ω i j hij ↦
          ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.2 hij))
    exact (ENNReal.ofReal_lt_top).not_ge (hmean ▸ hbound)
  have hsl (k : ℕ) : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, Y k i ω) / n) atTop
        (𝓝 (∫ ω, Y k 0 ω ∂μ)) :=
    strong_law_ae_real (Y k) (hYi k)
      (fun i j hij ↦ (hindep hij).comp (hYm k) (hYm k))
      (fun i ↦ (hid i).comp (hYm k))
  have hslN := strong_law_ae_real N hNi (fun i j hij ↦ (hindep hij).comp hNm hNm)
    (fun i ↦ (hid i).comp hNm)
  -- Intersect only countably many strong-law events, then choose the truncation for each bound.
  filter_upwards [ae_all_iff.2 hsl, hslN] with ω hω hωN
  refine tendsto_atTop.2 fun b ↦ ?_
  obtain ⟨k, hk⟩ := hlarge (b + ∫ ω, N 0 ω ∂μ)
  filter_upwards [((hω k).sub hωN).eventually (lt_mem_nhds (lt_sub_iff_add_lt.2 hk))]
    with n hn
  rw [← sub_div, ← Finset.sum_sub_distrib] at hn
  -- Each summand of the truncated difference is at most `X i ω = max (X i ω) 0 - N i ω`.
  refine hn.le.trans (div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_)
    (Nat.cast_nonneg n))
  calc Y k i ω - N i ω ≤ max (X i ω) 0 - max (-X i ω) 0 := sub_le_sub_right (min_le_left _ _) _
    _ = X i ω := max_zero_sub_max_neg_zero_eq_self _

end InfiniteMean

section Drift

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

/-- **A random walk with positive drift tends to `+∞`.** For pairwise independent, identically
distributed real increments of positive mean, the partial sums tend almost surely to `+∞`.
Integrability is contained in the sign of the Bochner mean. -/
theorem ae_tendsto_sum_atTop_of_integral_pos
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hmean : 0 < ∫ ω, X 0 ω ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, X i ω) atTop atTop := by
  filter_upwards [strong_law_ae X (.of_integral_ne_zero hmean.ne') hindep hid] with ω hω
  refine (tendsto_natCast_atTop_atTop.atTop_mul_pos hmean hω).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [smul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn)]

/-- **A random walk with negative drift tends to `-∞`.** For pairwise independent, identically
distributed real increments of negative mean, the partial sums tend almost surely to `-∞`.
Integrability is contained in the sign of the Bochner mean. -/
theorem ae_tendsto_sum_atBot_of_integral_neg
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hid : ∀ i, IdentDistrib (X i) (X 0) μ μ) (hmean : ∫ ω, X 0 ω ∂μ < 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.range n, X i ω) atTop atBot := by
  filter_upwards [strong_law_ae X (.of_integral_ne_zero hmean.ne) hindep hid] with ω hω
  refine (tendsto_natCast_atTop_atTop.atTop_mul_neg hmean hω).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [smul_eq_mul, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn)]

end Drift

section EscapingThresholds

variable {Ω F : Type*} [MeasurableSpace Ω] [SeminormedAddCommGroup F]
  [MeasurableSpace F] [OpensMeasurableSpace F] {P : Measure Ω} [IsFiniteMeasure P]

/-- For pairwise independent identically distributed random variables, the proportion of the
first `n` coordinates whose norm exceeds any threshold tending to infinity tends almost surely
to zero. No moment assumption is needed. The full-measure event works simultaneously for all
threshold sequences, so the thresholds may even be chosen after the sample point is fixed. -/
theorem ae_tendsto_card_filter_norm_gt_div (X : ℕ → Ω → F)
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    ∀ᵐ ω ∂P, ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
      Tendsto (fun n ↦
        (((Finset.range n).filter fun i ↦ b n < ‖X i ω‖).card : ℝ) / n)
        atTop (𝓝 0) := by
  classical
  let f (k : ℕ) : F → ℝ := {x | (k : ℝ) < ‖x‖}.indicator 1
  have hfm (k : ℕ) : Measurable (f k) :=
    measurable_const.indicator (measurableSet_lt measurable_const continuous_norm.measurable)
  have hbound (k : ℕ) (x : F) : ‖f k x‖ ≤ 1 := by
    simp only [f, Set.indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  have hfi (k : ℕ) : Integrable (fun ω ↦ f k (X 0 ω)) P :=
    Integrable.of_bound
      ((hfm k).comp_aemeasurable (hid 0).aemeasurable_fst).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ hbound k (X 0 ω))
  -- Apply the strong law only to bounded indicators at fixed integer thresholds.
  have hsl (k : ℕ) : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ (∑ i ∈ Finset.range n, f k (X i ω)) / n) atTop
        (𝓝 (∫ ω, f k (X 0 ω) ∂P)) :=
    strong_law_ae_real (fun i ω ↦ f k (X i ω)) (hfi k)
      (fun i j hij ↦ (hindep hij).comp (hfm k) (hfm k))
      (fun i ↦ (hid i).comp (hfm k))
  -- The expectations vanish as the fixed threshold tends to infinity.
  have htail : Tendsto (fun k ↦ ∫ ω, f k (X 0 ω) ∂P) atTop (𝓝 0) := by
    have hpoint (ω : Ω) : Tendsto (fun k ↦ f k (X 0 ω)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_ge_atTop ‖X 0 ω‖)] with k hk
      simp [f, not_lt.mpr hk]
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun k ↦ (hfi k).aestronglyMeasurable)
      (integrable_const 1) (fun k ↦ ae_of_all _ fun ω ↦ hbound k (X 0 ω))
      (ae_of_all _ hpoint)
  -- Intersect countably many events before allowing an arbitrary threshold sequence.
  filter_upwards [ae_all_iff.2 hsl] with ω hω
  intro b hb
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun n ↦ ha.trans_le (by positivity)
  · intro ε hε
    obtain ⟨k, hk⟩ := (htail.eventually (gt_mem_nhds hε)).exists
    filter_upwards [hb.eventually (eventually_ge_atTop (k : ℝ)),
      (hω k).eventually (gt_mem_nhds hk)] with n hn hsum
    refine lt_of_le_of_lt ?_ hsum
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    rw [Finset.natCast_card_filter]
    simp only [f, Set.indicator_apply, Pi.one_apply]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h h' h'
    · rfl
    · exact False.elim (h' (hn.trans_lt h))
    · norm_num
    · rfl

end EscapingThresholds

section StrictUpper

/-- Strong law for the arithmetic means of the strictly upper triangular corners of an
identically distributed, pairwise independent array with values in a Banach space. -/
theorem ae_tendsto_inv_smul_sum_finStrictUpper {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    {X : StrictUpper → Ω → F} (hInt : Integrable (X ⟨(0, 1), by decide⟩) P)
    (hind : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hid : ∀ i, IdentDistrib (X i) (X ⟨(0, 1), by decide⟩) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      (n.choose 2 : ℝ)⁻¹ • ∑ ij : FinStrictUpper n, X ij.toStrictUpper ω)
      atTop (𝓝 (∫ ω, X ⟨(0, 1), by decide⟩ ω ∂P)) := by
  let Y (k : ℕ) := X (strictUpperEquivNat.symm k)
  have hY0 : Y 0 = X ⟨(0, 1), by decide⟩ := by simp only [Y, strictUpperEquivNat_symm_zero]
  have hY := strong_law_ae Y (by rwa [hY0])
    (fun i j hij ↦ hind (strictUpperEquivNat.symm.injective.ne hij))
    (fun i ↦ by rw [hY0]; exact hid _)
  filter_upwards [hY] with ω hω
  simp_rw [sum_finStrictUpper_eq_sum_range _ (fun ij ↦ X ij ω)]
  simpa only [Function.comp_def, Y, strictUpperEquivNat_symm_zero] using
    hω.comp (tendsto_choose_atTop two_ne_zero)

end StrictUpper

section SquareCorner

/-- Strong law for the arithmetic means of the square corners of an identically distributed,
pairwise independent array indexed by `ℕ × ℕ` with values in a Banach space. -/
theorem ae_tendsto_inv_smul_sum_fin_prod_fin {Ω F : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    {X : ℕ × ℕ → Ω → F} (hInt : Integrable (X (0, 0)) P)
    (hind : Pairwise fun ij kl ↦ IndepFun (X ij) (X kl) P)
    (hid : ∀ ij, IdentDistrib (X ij) (X (0, 0)) P P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ 2)⁻¹ • ∑ ij : Fin n × Fin n, X (ij.1, ij.2) ω)
      atTop (𝓝 (∫ ω, X (0, 0) ω ∂P)) := by
  let Y (k : ℕ) := X k.unpair
  have hY0 : Y 0 = X (0, 0) := by simp only [Y, Nat.unpair_zero, Prod.mk_zero_zero]
  have hY := strong_law_ae Y (by rwa [hY0])
    (fun i j hij ↦ hind (Nat.pairEquiv.symm.injective.ne hij))
    (fun i ↦ by rw [hY0]; exact hid _)
  filter_upwards [hY] with ω hω
  simp_rw [Nat.sum_fin_prod_fin_eq_sum_range_sq _ (fun ij ↦ X ij ω)]
  simpa only [Function.comp_def, Y, Nat.cast_pow, hY0] using
    hω.comp (tendsto_pow_atTop two_ne_zero)

end SquareCorner

end Probability

end TauCeti
