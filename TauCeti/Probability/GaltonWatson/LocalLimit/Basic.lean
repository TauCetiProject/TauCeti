/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Kernel
public import TauCeti.Probability.GaltonWatson.Tree
public import TauCeti.Probability.LocalLimit.MaximalSpan.One
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.MeasureTheory.Measure.NatCast
import TauCeti.Probability.GaltonWatson.VertexCount
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.LocalLimit.RealLattice

/-!
# The probability that a critical Bienaymé–Galton–Watson tree has `n` vertices

Let `ν` be an offspring law on `ℕ` of span `d`, the largest integer dividing every number of
children of positive probability, and let `T` be the Bienaymé–Galton–Watson (BGW) tree with
offspring law `ν`. If `ν` is critical, of mean `1`, and has a finite variance `σ² > 0`, then

`P(|T| = n) ∼ d (2πσ²)^(-1/2) n^(-3/2)` as `n → ∞` along `n ≡ 1 (mod d)`.

By Kemperman's formula, `MeasureTheory.Measure.natCast_mul_bgwLaw_vertexCount`, `n P(|T| = n)` is
the probability that `n` independent offspring numbers add up to `n - 1`. Their sums are multiples
of `d`, and when `ν` charges `0` no coarser lattice carries them, so Gnedenko's local limit theorem
gives their local probabilities with lattice spacing `d`.

No second moment is needed for the limit of `n^(3/2) P(|T| = n)`. When the offspring variance is
infinite, the real variance `Var[·; ν]` is `0` by convention, the constant `d / √(2πσ²)` is
`d / 0 = 0`, and the theorem says that `P(|T| = n) = o(n^(-3/2))`.

## Main results

* `MeasureTheory.Measure.hasMaximalSpan_map_natCast_offspringSpan`: for a law charging `0`, the
  greatest common divisor of the charged values is the maximal span of the lattice local limit
  theorem.
* `MeasureTheory.Measure.hasMaximalSpanOne_map_natCast_sub`: for a law charging `0` of span `1`, the
  steps `k - c` have maximal span one.
* `MeasureTheory.Measure.hasMaximalSpan_map_natCast_eval_infinitePi`,
  `MeasureTheory.Measure.hasMaximalSpan_map_sub_one_eval_infinitePi`,
  `MeasureTheory.Measure.infinitePi_real_setOf_sum_natCast_eq` and
  `MeasureTheory.Measure.integral_natCast_eval_infinitePi`: the span, the law of the sums and the
  mean of independent offspring numbers read as integers, the form in which the lattice local limit
  theorems take them, and the span of the steps `ω i - 1`.
* `MeasureTheory.Measure.integral_sub_one_eval_infinitePi` and
  `MeasureTheory.Measure.variance_sub_one_eval_infinitePi`: the mean and the variance of the steps
  `ω i - 1`.
* `MeasureTheory.Measure.tendstoInDistribution_sum_eval_infinitePi`: the central limit theorem for
  the coordinates of `ν^ℕ`.
* `MeasureTheory.Measure.localLimit_convolutionPower_offspringSpan_of_infinitePi`: a local limit
  theorem for the coordinates of `ν^ℕ`, read as integers, with any norming and any limit term, is
  one for the convolution powers of `ν`.
* `MeasureTheory.Measure.localLimit_convolutionPower_offspringSpan`: the local limit theorem for
  sums of independent offspring numbers of a law charging `0`.
* `MeasureTheory.Measure.tendsto_mul_convolutionPower_offspringSpan_of_localLimit`: a local limit
  theorem with norming `a n` and limit density `g` gives `a n P(ξ₁ + ⋯ + ξₙ = n - 1) → d g(0)` along
  `n ≡ 1 (mod d)`.
* `MeasureTheory.Measure.tendsto_sqrt_mul_convolutionPower_offspringSpan`: for critical `ν`,
  `√n P(ξ₁ + ⋯ + ξₙ = n - 1) → d / √(2πσ²)` along `n ≡ 1 (mod d)`.
* `MeasureTheory.Measure.tendsto_bgwLaw_vertexCount`: for critical `ν`,
  `n^(3/2) P(|T| = n) → d / √(2πσ²)` along `n ≡ 1 (mod d)`.
* `MeasureTheory.Measure.isEquivalent_bgwLaw_vertexCount`: the same limit as an asymptotic
  equivalence, when the variance is finite.

## References

* S. Janson, *Asymptotic normality of fringe subtrees and additive functionals in conditioned
  Galton–Watson trees*, arXiv:1312.1211v1, (4.13), p. 15, where the asymptotics of `P(|T| = n)` are
  attributed to Kolchin.
* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1, (2.6), p. 6, (3.2)–(3.3), p. 7, and Theorem 14.5, p. 63.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics TauCeti TauCeti.Probability
open scoped Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ}

/-! ### The span of an offspring law and the lattice local limit theorem -/

/-- For a law on `ℕ` charging `0` and some `k ≠ 0`, the greatest common divisor `ν.offspringSpan`
of the charged values is the maximal span in the sense of the lattice local limit theorem: `ν` is
carried by `dℤ`, and by no coset `b + hℤ` with `h > d`. Without an atom at `0` the two can differ:
the law uniform on `{1, 3}` is carried by `1 + 2ℤ`, while its charged values have greatest common
divisor `1`. -/
theorem hasMaximalSpan_map_natCast_offspringSpan (h0 : ν {0} ≠ 0) (hd : ν.offspringSpan ≠ 0) :
    (ν.map (Nat.cast : ℕ → ℤ)).HasMaximalSpan 0 ν.offspringSpan := by
  rw [hasMaximalSpan_iff_exists_measure_singleton_ne_zero]
  refine ⟨Nat.pos_of_ne_zero hd, fun k hk ↦ ?_, fun b h hh ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := ae_iff_of_countable.1
      (ae_map_mem_range (f := (Nat.cast : ℕ → ℤ)) .of_discrete .of_discrete) k hk
    rw [map_natCast_singleton] at hk
    simpa using Int.natCast_dvd_natCast.2 (offspringSpan_dvd hk)
  · -- A coset `b + hℤ` carrying `ν` contains `0`, so it is `hℤ`, and `h` divides `d`.
    by_contra! H
    have hb : (h : ℤ) ∣ b := by
      simpa using H 0 (by simpa using (map_natCast_singleton (R := ℤ) ν 0).trans_ne h0)
    refine hh.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (dvd_offspringSpan_iff.2 fun k hk ↦ ?_))
    exact Int.natCast_dvd_natCast.1 ((dvd_sub_left hb).1
      (H k ((map_natCast_singleton ν k).trans_ne hk)))

/-- For a law on `ℕ` charging `0` and some `k ≠ 0`, each number of a family of independent numbers
of law `ν`, read as an integer, has maximal span `ν.offspringSpan`. -/
theorem hasMaximalSpan_map_natCast_eval_infinitePi [IsProbabilityMeasure ν] (h0 : ν {0} ≠ 0)
    (hd : ν.offspringSpan ≠ 0) {ι : Type*} (i : ι) :
    ((infinitePi fun _ : ι ↦ ν).map fun ω ↦ (ω i : ℤ)).HasMaximalSpan 0 ν.offspringSpan := by
  have hlaw : (infinitePi fun _ : ι ↦ ν).map (fun ω ↦ (ω i : ℤ)) = ν.map (Nat.cast : ℕ → ℤ) :=
    ((ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ι)).comp
      (f := (Nat.cast : ℕ → ℤ)) .of_discrete).map_eq i
  rw [hlaw]
  exact hasMaximalSpan_map_natCast_offspringSpan h0 hd

/-- For independent offspring numbers `ω i` of a law charging `0` and some `k ≠ 0`, each step
`ω i - 1` of the walk exploring the trees has maximal span `d = ν.offspringSpan` on `-1 + dℤ`. -/
theorem hasMaximalSpan_map_sub_one_eval_infinitePi [IsProbabilityMeasure ν] (h0 : ν {0} ≠ 0)
    (hd : ν.offspringSpan ≠ 0) {ι : Type*} (i : ι) :
    ((infinitePi fun _ : ι ↦ ν).map fun ω ↦ (ω i : ℤ) - 1).HasMaximalSpan (-1)
      ν.offspringSpan := by
  have h := (hasMaximalSpan_map_natCast_eval_infinitePi h0 hd i).map_add_const (-1)
  rw [map_map (f := fun ω : ι → ℕ ↦ (ω i : ℤ)) .of_discrete
    ((measurable_of_countable _).comp (measurable_pi_apply i))] at h
  simpa only [Function.comp_def, ← sub_eq_add_neg, zero_sub] using h

/-- The probability that finitely many numbers, indexed by `s`, of a family of independent numbers
of law `ν` add up to `k`, with integer values. -/
theorem infinitePi_real_setOf_sum_natCast_eq (ν : Measure ℕ) [IsProbabilityMeasure ν]
    {ι : Type*} (s : Finset ι) (k : ℕ) :
    (infinitePi fun _ : ι ↦ ν).real {ω | ∑ i ∈ s, (ω i : ℤ) = k} =
      (ν.convolutionPower s.card).real {k} := by
  have h := infinitePi_setOf_sum_mem ν s (T := {k}) MeasurableSet.of_discrete.nullMeasurableSet
  rw [measureReal_def, measureReal_def, ← h]
  simp only [Set.mem_singleton_iff, ← Nat.cast_sum, Nat.cast_inj]

/-- The mean of each number of a family of independent numbers of law `ν` is the mean of `ν`. If
`ν` has no finite mean, both sides are `0` by the convention of the Bochner integral. -/
theorem integral_natCast_eval_infinitePi (ν : Measure ℕ) [IsProbabilityMeasure ν] {ι : Type*}
    (i : ι) : ∫ ω : ι → ℕ, (ω i : ℝ) ∂infinitePi (fun _ : ι ↦ ν) = ∫ k, (k : ℝ) ∂ν :=
  ((ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ι)).hasLaw i).integral_comp
    (f := fun k : ℕ ↦ (k : ℝ)) .of_discrete

/-- The steps `k - c` of a walk whose offspring law `ν` charges `0` and has span `1` have maximal
span one, for every shift `c`. For `c = 1` these are the steps of the Łukasiewicz path. A
probability law with `ν.offspringMean ≤ 1` other than `δ₁` charges `0`
(`eq_dirac_one_of_offspringMean_le_one`). The hypothesis `ν {0} ≠ 0` cannot be dropped: the law
uniform on `{1, 3}` has span `1`, but is carried by `1 + 2ℤ`. -/
theorem hasMaximalSpanOne_map_natCast_sub (h0 : ν {0} ≠ 0) (hspan : ν.offspringSpan = 1) (c : ℤ) :
    (ν.map fun k : ℕ ↦ (k : ℤ) - c).HasMaximalSpanOne := by
  have h := hasMaximalSpan_map_natCast_offspringSpan h0 (by simp [hspan])
  rw [hspan, hasMaximalSpan_one_iff, ← hasMaximalSpan_one_iff (c := c)] at h
  have h' := h.hasMaximalSpanOne_map_sub_ediv
  rw [map_map .of_discrete .of_discrete] at h'
  simpa [Function.comp_def] using h'

/-- For independent offspring numbers `ω i` of a law of finite mean, the mean of each step `ω i - 1`
is the mean of the law minus `1`. -/
theorem integral_sub_one_eval_infinitePi [IsProbabilityMeasure ν]
    (hν : Integrable (fun k : ℕ ↦ (k : ℝ)) ν) {ι : Type*} (i : ι) :
    ∫ ω : ι → ℕ, (((ω i : ℤ) - 1 : ℤ) : ℝ) ∂infinitePi (fun _ : ι ↦ ν) = ∫ k, (k : ℝ) ∂ν - 1 := by
  have hlaw := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ι)).hasLaw i
  have h := hlaw.integral_comp (f := fun k : ℕ ↦ (k : ℝ) - 1) .of_discrete
  rw [integral_sub hν (integrable_const 1)] at h
  simpa using h

/-- For independent offspring numbers `ω i` of law `ν`, the variance of each step `ω i - 1` is that
of `ν`. If `ν` has no finite second moment, both are `0` by the convention of `variance`. -/
theorem variance_sub_one_eval_infinitePi (ν : Measure ℕ) [IsProbabilityMeasure ν] {ι : Type*}
    (i : ι) : Var[fun ω : ι → ℕ ↦ (((ω i : ℤ) - 1 : ℤ) : ℝ); infinitePi fun _ : ι ↦ ν] =
      Var[fun k : ℕ ↦ (k : ℝ); ν] := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ι ↦ ν) i).variance_fun_comp
    (f := fun k : ℕ ↦ (k : ℝ) - 1) .of_discrete
  simpa using h.trans (variance_sub_const (X := fun k : ℕ ↦ (k : ℝ)) .of_discrete 1)

/-- **The central limit theorem for offspring numbers.** Let `ν` be a law on `ℕ` of mean `m` and
finite variance `σ²`, and let `ω i` be independent of law `ν`. Then
`(ω 0 + ⋯ + ω (n - 1) - n m) / √n` converges in distribution to `N(0, σ²)`, the point mass at `0` if
`σ² = 0`. -/
theorem tendstoInDistribution_sum_eval_infinitePi (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    TendstoInDistribution (fun (n : ℕ) (ω : ℕ → ℕ) ↦
        (∑ i ∈ Finset.range n, (ω i : ℝ) - n * ∫ k, (k : ℝ) ∂ν) / √(n : ℝ)) atTop id
      (fun _ ↦ infinitePi fun _ : ℕ ↦ ν)
      (gaussianReal 0 (Var[fun k : ℕ ↦ (k : ℝ); ν]).toNNReal) := by
  have hcast := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := (Nat.cast : ℕ → ℝ)) .of_discrete
  have hpres := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i (ω : ℕ → ℕ) ↦ (ω i : ℝ))
    HasLaw.id (hν.comp_measurePreserving hpres) hcast.iIndepFun fun i ↦ hcast.identDistrib i 0
  simpa only [integral_natCast_eval_infinitePi, hpres.variance_fun_comp
    (f := fun k : ℕ ↦ (k : ℝ)) .of_discrete, ← div_eq_inv_mul] using h

/-- **From independent integer variables to convolution powers.** Let `ν` be a law on `ℕ` of span
`d`, and let `ξ₁, ξ₂, …` be the coordinates of the infinite product of copies of `ν`, read as
integers, the form in which the lattice local limit theorems take them. If, uniformly in `k`,
`(a n / d) P(ξ₁ + ⋯ + ξₙ = d k) - g n k → 0`, then the same holds with the mass of `d k` under the
`n`-th convolution power of `ν`. The norming `a` and the limit term `g` are arbitrary. For `d = 0`,
that is `ν = δ₀`, both statements say that `g n k → 0` uniformly in `k`. -/
theorem localLimit_convolutionPower_offspringSpan_of_infinitePi (ν : Measure ℕ)
    [IsProbabilityMeasure ν] {a : ℕ → ℝ} {g : ℕ → ℕ → ℝ}
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      |a n / ν.offspringSpan * (infinitePi fun _ : ℕ ↦ ν).real
        {ω | ∑ i ∈ Finset.range n, (ω i : ℤ) = ν.offspringSpan * k} - g n k| ≤ ε) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      |a n / ν.offspringSpan * (ν.convolutionPower n).real {ν.offspringSpan * k} - g n k| ≤ ε := by
  intro ε hε
  filter_upwards [h ε hε] with n hn k
  have hsum := infinitePi_real_setOf_sum_natCast_eq ν (Finset.range n) (ν.offspringSpan * k)
  rw [Finset.card_range, Nat.cast_mul] at hsum
  rw [← hsum]
  exact hn k

/-- **The local limit theorem for sums of offspring numbers.** Let `ν` be a law on `ℕ` charging
`0`, of span `d`, mean `m` and variance `σ²`. Then, uniformly in `k`, the probability that `n`
independent numbers of law `ν` add up to `d k` satisfies
`(√n / d) P(ξ₁ + ⋯ + ξₙ = d k) - (2πσ²)^(-1/2) exp (-(d k - n m)² / (2 n σ²)) → 0`; the second term
is the normal density with mean `0` and variance `σ²` at `(d k - n m) / √n`. No moment is assumed:
if `ν` has no finite second moment, then `σ² = 0` by the convention of `variance` and the normal
term is `0`. The hypothesis `ν {0} ≠ 0` cannot be dropped: for `ν = δ₁` the sum is `n`. -/
theorem localLimit_convolutionPower_offspringSpan (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (h0 : ν {0} ≠ 0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      |√(n : ℝ) / ν.offspringSpan * (ν.convolutionPower n).real {ν.offspringSpan * k} -
          gaussianPDFReal 0 (Var[fun k : ℕ ↦ (k : ℝ); ν]).toNNReal
            ((ν.offspringSpan * k - n * ∫ k, (k : ℝ) ∂ν) / √(n : ℝ))| ≤ ε := by
  rcases eq_or_ne ν.offspringSpan 0 with hd | hd
  · have hae : (fun k : ℕ ↦ (k : ℝ)) =ᵐ[ν] 0 := ae_iff_of_countable.2 fun k hk ↦ by
      simpa using offspringSpan_eq_zero_iff.1 hd k hk
    exact fun ε hε ↦ .of_forall fun n k ↦ by simp [hd, variance_congr hae, hε.le]
  let P : Measure (ℕ → ℕ) := infinitePi fun _ ↦ ν
  have hcast := (ν.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)).comp
    (f := (Nat.cast : ℕ → ℤ)) .of_discrete
  have hvar : Var[fun ω : ℕ → ℕ ↦ (ω 0 : ℝ); P] = Var[fun k : ℕ ↦ (k : ℝ); ν] :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0).variance_fun_comp .of_discrete
  have hmean : ∫ ω, (ω 0 : ℝ) ∂P = ∫ k, (k : ℝ) ∂ν := integral_natCast_eval_infinitePi ν 0
  refine localLimit_convolutionPower_offspringSpan_of_infinitePi ν fun ε hε ↦ ?_
  filter_upwards [localLimit_lattice_of_hasMaximalSpan (P := P) (fun i ω ↦ (ω i : ℤ))
    hcast.iIndepFun (fun i ↦ hcast.identDistrib i 0)
    (hasMaximalSpan_map_natCast_eval_infinitePi h0 hd 0) ε hε] with n hn k
  simpa only [Int.cast_natCast, hvar, hmean, Int.cast_zero, mul_zero, zero_add] using hn k

/-- **From a local limit theorem to the probability of the value `n - 1`.** Let `ν` have span
`d ≠ 0`, let `a n → ∞`, and suppose that, uniformly in `k`,
`(a n / d) P(ξ₁ + ⋯ + ξₙ = d k) - g ((d k - n) / a n) → 0`, where `g` is continuous at `0`. Then
`a n P(ξ₁ + ⋯ + ξₙ = n - 1) → d g(0)` as `n = d j + 1 → ∞`. The centering `n` is that of a critical
law. -/
theorem tendsto_mul_convolutionPower_offspringSpan_of_localLimit (hd : ν.offspringSpan ≠ 0)
    {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) {g : ℝ → ℝ} (hg : ContinuousAt g 0)
    (h : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ,
      |a n / ν.offspringSpan * (ν.convolutionPower n).real {ν.offspringSpan * k} -
        g ((ν.offspringSpan * k - n) / a n)| ≤ ε) :
    Tendsto (fun j : ℕ ↦ a (ν.offspringSpan * j + 1) *
        (ν.convolutionPower (ν.offspringSpan * j + 1)).real {ν.offspringSpan * j}) atTop
      (𝓝 (ν.offspringSpan * g 0)) := by
  set d := ν.offspringSpan
  have hn : Tendsto (fun j : ℕ ↦ d * j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (tendsto_id.const_mul_atTop' (Nat.pos_of_ne_zero hd))
  -- The hypothesis at `d j = n - 1`, whose distance to `n` is `1`.
  have hdiff : Tendsto (fun j : ℕ ↦ a (d * j + 1) / d *
      (ν.convolutionPower (d * j + 1)).real {d * j} - g (-1 / a (d * j + 1))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hn.eventually (h (ε / 2) (half_pos hε))] with j hj
    have := hj j
    rw [show (d : ℝ) * j - ((d * j + 1 : ℕ) : ℝ) = -1 by push_cast; ring] at this
    rw [Real.dist_eq, sub_zero]
    exact this.trans_lt (half_lt_self hε)
  have hval : Tendsto (fun j : ℕ ↦ g (-1 / a (d * j + 1))) atTop (𝓝 (g 0)) :=
    hg.tendsto.comp (tendsto_const_nhds.div_atTop (ha.comp hn))
  have hlim := (hdiff.add hval).const_mul (d : ℝ)
  rw [zero_add] at hlim
  refine hlim.congr fun j ↦ ?_
  field_simp
  ring

/-! ### Critical laws -/

/-- **Local probabilities of critical offspring sums.** For a critical offspring law `ν` of span
`d` and variance `σ²`, the probability that `n` independent offspring numbers add up to `n - 1`
satisfies `√n P(ξ₁ + ⋯ + ξₙ = n - 1) → d / √(2πσ²)` as `n = d j + 1 → ∞`. When the variance is
infinite, or `ν = δ₁`, the real variance is `0` and the limit is `d / 0 = 0`. -/
theorem tendsto_sqrt_mul_convolutionPower_offspringSpan (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) :
    Tendsto (fun j : ℕ ↦ √((ν.offspringSpan * j + 1 : ℕ) : ℝ) *
        (ν.convolutionPower (ν.offspringSpan * j + 1)).real {ν.offspringSpan * j}) atTop
      (𝓝 (ν.offspringSpan / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν]))) := by
  by_cases h0 : ν {0} = 0
  · have hν := eq_dirac_one_of_offspringMean_le_one hcrit.le h0
    simp [hν, convolutionPower_dirac, measureReal_def, variance_dirac, -convolutionPower_succ]
  have hd : ν.offspringSpan ≠ 0 :=
    offspringSpan_eq_zero_iff_offspringMean_eq_zero.not.2 (by simp [hcrit])
  have hmean := integral_natCast_eq_one_of_offspringMean_eq_one hcrit
  set v := (Var[fun k : ℕ ↦ (k : ℝ); ν]).toNNReal
  have hcont : Continuous (gaussianPDFReal 0 v) := by
    rw [gaussianPDFReal_def]
    fun_prop
  have hconst : gaussianPDFReal 0 v 0 = (√(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν]))⁻¹ := by
    simp [gaussianPDFReal, v, Real.coe_toNNReal _ (variance_nonneg _ _)]
  rw [div_eq_mul_inv, ← hconst]
  exact tendsto_mul_convolutionPower_offspringSpan_of_localLimit hd (a := fun n ↦ √(n : ℝ))
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hcont.continuousAt
    (by simpa only [hmean, mul_one] using localLimit_convolutionPower_offspringSpan ν h0)

/-! ### The number of vertices of the tree -/

/-- **The size of a critical BGW tree.** For a critical offspring law `ν` of span `d` and variance
`σ²`, the number of vertices `|T|` of the BGW tree satisfies
`n^(3/2) P(|T| = n) → d / √(2πσ²)` as `n = d j + 1 → ∞`. No second moment is assumed: when the
variance is infinite, or `ν = δ₁`, the real variance is `0`, the limit is `d / 0 = 0`, and the
statement says that `P(|T| = n) = o(n^(-3/2))`. -/
theorem tendsto_bgwLaw_vertexCount (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) :
    Tendsto (fun j : ℕ ↦ ((ν.offspringSpan * j + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) *
        (bgwLaw ν).real {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)})
      atTop (𝓝 (ν.offspringSpan / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν]))) := by
  refine (tendsto_sqrt_mul_convolutionPower_offspringSpan ν hcrit).congr fun j ↦ ?_
  have hK := natCast_mul_measureReal_bgwLaw_vertexCount ν
    (Nat.le_add_left 1 (ν.offspringSpan * j))
  rw [Nat.add_sub_cancel] at hK
  rw [← hK, ← mul_assoc, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
    Real.rpow_add_one (by positivity), ← Real.sqrt_eq_rpow]

/-- **The size of a critical BGW tree, finite variance.** For a critical offspring law `ν` of span
`d` and finite variance `σ²`, `P(|T| = n) ∼ d (2πσ²)^(-1/2) n^(-3/2)` as `n = d j + 1 → ∞`. The
law `δ₁` is allowed: both sides are then `0`. For infinite variance the right side is `0` by the
convention of `variance` and the equivalence fails. -/
theorem isEquivalent_bgwLaw_vertexCount (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (hν : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 ν) :
    (fun j : ℕ ↦ (bgwLaw ν).real
        {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)}) ~[atTop]
      fun j ↦ ν.offspringSpan / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν]) *
        ((ν.offspringSpan * j + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ) := by
  rcases eq_or_ne (Var[fun k : ℕ ↦ (k : ℝ); ν]) 0 with hv | hv
  · -- The offspring number is almost surely its mean `1`, and no tree is finite.
    have hae := ae_eq_integral_of_variance_eq_zero hν hv
    have h0 : ν {0} = 0 := by
      by_contra h0
      have := ae_iff_of_countable.1 hae 0 h0
      simp [integral_natCast_eq_one_of_offspringMean_eq_one hcrit] at this
    have hzero (j : ℕ) : (bgwLaw ν).real
        {T : LocallyFiniteTree | T.vertexCount = (ν.offspringSpan * j + 1 : ℕ)} = 0 := by
      rw [measureReal_def, bgwLaw_vertexCount_of_forall_two_le ν (fun k hk ↦ ?_)
        (Nat.le_add_left 1 _), h0, zero_mul, ENNReal.toReal_zero]
      rw [eq_dirac_one_of_offspringMean_le_one hcrit.le h0]
      simp [show 1 ≠ k by omega]
    simp only [hzero, hv, mul_zero, Real.sqrt_zero, div_zero, zero_mul]
    exact .refl
  have hc : ν.offspringSpan / √(2 * Real.pi * Var[fun k : ℕ ↦ (k : ℝ); ν]) ≠ 0 := by
    have := (offspringSpan_eq_zero_iff_offspringMean_eq_zero (ν := ν)).not.2 (by simp [hcrit])
    have := (variance_nonneg (fun k : ℕ ↦ (k : ℝ)) ν).lt_of_ne' hv
    positivity
  refine (((isEquivalent_const_iff_tendsto hc).2 (tendsto_bgwLaw_vertexCount ν hcrit)).mul
    (.refl (u := fun j : ℕ ↦ ((ν.offspringSpan * j + 1 : ℕ) : ℝ) ^ (-(3 / 2) : ℝ)))).congr_left
      (.of_forall fun j ↦ ?_)
  rw [Pi.mul_apply, mul_right_comm, ← Real.rpow_add (by positivity)]
  simp

end MeasureTheory.Measure
