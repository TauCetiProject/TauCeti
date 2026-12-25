/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy.Convolution
public import TauCeti.MeasureTheory.Group.Convolution.Countable
import TauCeti.Analysis.SpecificLimits.Cesaro.ENNReal
import TauCeti.Analysis.Subadditive
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.Topology.Instances.ENNReal

/-!
# The Avez entropy of a random walk

Let `μ` be a probability measure on a countable discrete monoid `M`, the step law of the random
walk that multiplies its position on the right by independent steps of law `μ`. Started at the
identity, its position at time `n` has law the convolution power `μ^{*n} = μ.mconvolutionPower n`.
Write `H(ν) = TauCeti.countablePartitionEntropy ν id` for the Shannon entropy of `ν` in natural
units, with values in `[0, ∞]`. The **Avez entropy** (asymptotic entropy) of `μ` is
`h(μ) = inf_{n ≥ 1} H(μ^{*n}) / n`, the exponential rate at which the walk spreads out.

The entropies `H(μ^{*n})` are subadditive in `n`
(`MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_add_le`) and, on a
left-cancellative monoid such as a group, nondecreasing
(`MeasureTheory.Measure.monotone_countablePartitionEntropy_mconvolutionPower`). When `H(μ) < ∞`,
Fekete's lemma turns subadditivity into the convergence of `H(μ^{*n}) / n` to `h(μ)`; when
`H(μ) = ∞`, monotonicity makes every `H(μ^{*n})` with `n ≥ 1` infinite, and `h(μ) = ∞`.

On a left-cancellative monoid the Kaimanovich–Vershik inequality
(`MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_add_add_le_add`) makes
`n ↦ H(μ^{*n})` concave, so the increments `H(μ^{*(n+1)}) - H(μ^{*n})` are nonincreasing
(`MeasureTheory.Measure.antitone_countablePartitionEntropy_mconvolutionPower_succ_sub`). When
`H(μ) < ∞` they decrease to `h(μ)`, and `H(μ^{*(n+k)}) - H(μ^{*n}) → k h(μ)`; this is the limit
that relates the conditional entropy of the walk given its tail σ-algebra to `h(μ)`.

On a finite monoid every `H(μ^{*n})` is at most `log |M|`, so `h(μ) = 0`. On a finite group the
uniform law `uniformOn univ` is its own convolution power at every positive time
(`MeasureTheory.Measure.measureReal_mconvolutionPower_uniformOn_univ_singleton`), so the pathwise
entropy `-(1/n) log pₙ(xₙ)` of its walk equals `log |G| / n` along every path `(xₙ)`.

## Main definitions and results

* `MeasureTheory.Measure.avezEntropy`: the Avez entropy `h(μ) = ⨅ n, H(μ^{*(n+1)}) / (n + 1)`.
* `MeasureTheory.Measure.tendsto_avezEntropy`: `H(μ^{*n}) / n → h(μ)`.
* `MeasureTheory.Measure.avezEntropy_le_countablePartitionEntropy`: `h(μ) ≤ H(μ)`.
* `MeasureTheory.Measure.avezEntropy_eq_top_iff`: `h(μ) = ∞` exactly when `H(μ) = ∞`.
* `MeasureTheory.Measure.avezEntropy_dirac`: a walk with deterministic steps has Avez entropy `0`.
* `MeasureTheory.Measure.avezEntropy_eq_iInf_countablePartitionEntropy_mconvolutionPower_succ_sub`,
  `MeasureTheory.Measure.tendsto_countablePartitionEntropy_mconvolutionPower_succ_sub`: if
  `H(μ) < ∞`, the increments decrease to `h(μ)`.
* `MeasureTheory.Measure.tendsto_countablePartitionEntropy_mconvolutionPower_add_sub`: if
  `H(μ) < ∞`, then `H(μ^{*(n+k)}) - H(μ^{*n}) → k h(μ)`.
* `MeasureTheory.Measure.avezEntropy_eq_zero_of_finite`: on a finite monoid, `h(μ) = 0`.
* `MeasureTheory.Measure.tendsto_neg_log_measureReal_mconvolutionPower_uniformOn_univ_div`: the
  pathwise entropy `-(1/n) log pₙ(xₙ)` of the uniform walk on a finite group tends to `0` along
  every path.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.1, (14.3) and the paragraph before it, p. 473; Theorem 14.10, p. 476.
* A. Avez, Entropie des groupes de type fini, *C. R. Acad. Sci. Paris Sér. A* 275 (1972),
  1363–1366, cited through Lyons and Peres.
* R. Lyons and Y. Peres, *op. cit.*, Theorem 14.7, p. 474 (the increments converge to `h(μ)`,
  proved there through the tail σ-algebra).
* V. A. Kaimanovich and A. M. Vershik, Random walks on discrete groups: boundary and entropy,
  *Ann. Probab.* 11 (1983), 457–490.
-/

public section

open TauCeti Filter Topology
open scoped ENNReal

namespace MeasureTheory.Measure

variable {M : Type*} [Monoid M] [MeasurableSpace M]

/-- The **Avez entropy** `h(μ) = inf_{n ≥ 1} H(μ^{*n}) / n` of a measure `μ` on a monoid, where
`H(μ^{*n})` is the Shannon entropy `TauCeti.countablePartitionEntropy` (in natural units) of the
`n`-th convolution power of `μ`. It takes values in `[0, ∞]`. For a probability measure on a
countable discrete left-cancellative monoid it is the limit of `H(μ^{*n}) / n`
(`MeasureTheory.Measure.tendsto_avezEntropy`). -/
noncomputable def avezEntropy (μ : Measure M) : ℝ≥0∞ :=
  ⨅ n : ℕ, countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id / (n + 1)

theorem avezEntropy_def (μ : Measure M) :
    μ.avezEntropy =
      ⨅ n : ℕ, countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id / (n + 1) :=
  (rfl)

/-- The Avez entropy is at most the entropy of every convolution power of positive order divided
by that order. -/
theorem avezEntropy_le_div (μ : Measure M) {n : ℕ} (hn : 0 < n) :
    μ.avezEntropy ≤ countablePartitionEntropy (μ.mconvolutionPower n) id / n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hn
  rw [zero_add, Nat.cast_succ]
  exact iInf_le _ m

/-- A value `c` is a lower bound for the Avez entropy exactly when `c ≤ H(μ^{*n}) / n` for every
`n ≥ 1`. -/
theorem le_avezEntropy_iff {μ : Measure M} {c : ℝ≥0∞} :
    c ≤ μ.avezEntropy ↔
      ∀ n, 0 < n → c ≤ countablePartitionEntropy (μ.mconvolutionPower n) id / n := by
  refine ⟨fun h n hn ↦ h.trans (μ.avezEntropy_le_div hn), fun h ↦ le_iInf fun n ↦ ?_⟩
  simpa only [Nat.cast_succ] using h (n + 1) n.succ_pos

/-- The Avez entropy of any measure on a monoid is at least the infimum of the entropy increments
`H(μ^{*(n+1)}) - H(μ^{*n})`. -/
theorem iInf_countablePartitionEntropy_mconvolutionPower_succ_sub_le_avezEntropy
    (μ : Measure M) :
    ⨅ n : ℕ, (countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id) ≤ μ.avezEntropy := by
  set L := ⨅ n : ℕ, (countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id -
    countablePartitionEntropy (μ.mconvolutionPower n) id)
  -- Each increment is at least `L`, so `n L ≤ H(μ^{*n})`.
  have hmul (n : ℕ) : n * L ≤ countablePartitionEntropy (μ.mconvolutionPower n) id := by
    induction n with
    | zero => simp
    | succ n ih =>
      rcases le_total (countablePartitionEntropy (μ.mconvolutionPower n) id)
        (countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id) with h | h
      · rw [Nat.cast_succ, add_mul, one_mul]
        exact (add_le_add ih (iInf_le _ n)).trans_eq (add_tsub_cancel_of_le h)
      · -- A decreasing step has increment `0`, which forces `L = 0`.
        have hL : L = 0 := nonpos_iff_eq_zero.1 ((iInf_le _ n).trans_eq (tsub_eq_zero_of_le h))
        simp [hL]
  refine le_avezEntropy_iff.2 fun n hn ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 hn.ne'))
    (.inl (ENNReal.natCast_ne_top n)), mul_comm]
  exact hmul n

section MeasurableMul

variable [MeasurableMul₂ M]

/-- The Avez entropy is at most the entropy of the step law. -/
theorem avezEntropy_le_countablePartitionEntropy (μ : Measure M) :
    μ.avezEntropy ≤ countablePartitionEntropy μ id := by
  refine (μ.avezEntropy_le_div one_pos).trans ?_
  by_cases hμ : SFinite μ
  · rw [mconvolutionPower_one, Nat.cast_one, div_one]
  · -- Mathlib's convolution of a measure that is not s-finite vanishes.
    have h1 : μ.mconvolutionPower 1 = 0 := mconvolutionPower_succ_of_not_sfinite hμ 0
    simp [h1]

/-- A walk with deterministic steps has Avez entropy zero: every convolution power of a point mass
is a point mass. -/
@[simp]
theorem avezEntropy_dirac (x : M) : (dirac x).avezEntropy = 0 := by
  simp [avezEntropy_def, mconvolutionPower_dirac, countablePartitionEntropy_dirac]

end MeasurableMul

section Countable

variable [Countable M] [MeasurableSingletonClass M]

/-- On a countable discrete left-cancellative monoid, a probability measure (or the zero measure)
has infinite Avez entropy exactly when it has infinite entropy. -/
theorem avezEntropy_eq_top_iff [IsLeftCancelMul M] {μ : Measure M}
    [IsZeroOrProbabilityMeasure μ] :
    μ.avezEntropy = ∞ ↔ countablePartitionEntropy μ id = ∞ := by
  refine ⟨fun h ↦ top_le_iff.1 (h ▸ μ.avezEntropy_le_countablePartitionEntropy), fun h ↦ ?_⟩
  refine top_le_iff.1 (le_avezEntropy_iff.2 fun n hn ↦ ?_)
  -- Entropy is nondecreasing along the convolution powers, so `H(μ^{*n}) ≥ H(μ) = ∞`.
  have hn' : countablePartitionEntropy (μ.mconvolutionPower n) id = ∞ := by
    simpa only [mconvolutionPower_one, h, top_le_iff] using
      monotone_countablePartitionEntropy_mconvolutionPower μ (Nat.one_le_iff_ne_zero.2 hn.ne')
  rw [hn', ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top n)]

/-- **Avez entropy as a limit.** For a probability measure (or the zero measure) `μ` on a countable
discrete left-cancellative monoid, `H(μ^{*n}) / n` converges to the Avez entropy `h(μ)`, its
infimum over `n ≥ 1`. -/
theorem tendsto_avezEntropy [IsLeftCancelMul M] (μ : Measure M) [IsZeroOrProbabilityMeasure μ] :
    Tendsto (fun n : ℕ ↦ countablePartitionEntropy (μ.mconvolutionPower n) id / n) atTop
      (𝓝 μ.avezEntropy) := by
  -- Fekete's lemma for the subadditive entropies; monotonicity covers `H(μ) = ∞`.
  rw [avezEntropy_def]
  exact tendsto_div_ennreal_of_subadditive_of_le
    (countablePartitionEntropy_mconvolutionPower_add_le μ) fun _ hn ↦
      monotone_countablePartitionEntropy_mconvolutionPower μ hn

section Increment

/-- `H(μ^{*(n+k)}) - H(μ^{*n})` telescopes into the `k` entropy increments after time `n`. -/
private theorem countablePartitionEntropy_mconvolutionPower_add_sub_eq_sum [IsLeftCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] (n k : ℕ) :
    countablePartitionEntropy (μ.mconvolutionPower (n + k)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id =
        ∑ j ∈ Finset.range k, (countablePartitionEntropy (μ.mconvolutionPower (n + j + 1)) id -
          countablePartitionEntropy (μ.mconvolutionPower (n + j)) id) := by
  have hmono := monotone_countablePartitionEntropy_mconvolutionPower μ
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, ← add_assoc, add_comm (_ - _ : ℝ≥0∞),
      tsub_add_tsub_cancel (hmono (Nat.le_add_right _ _)) (hmono (Nat.le_add_right _ _))]

/-- For a probability measure (or the zero measure) of finite entropy on a countable discrete
left-cancellative monoid, the Avez entropy is the infimum of the entropy increments
`H(μ^{*(n+1)}) - H(μ^{*n})`. -/
theorem avezEntropy_eq_iInf_countablePartitionEntropy_mconvolutionPower_succ_sub [IsLeftCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] (hμ : countablePartitionEntropy μ id ≠ ∞) :
    μ.avezEntropy = ⨅ n : ℕ, (countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id) := by
  -- `H(μ^{*n})` is the sum of the first `n` increments, which are antitone, so by Cesàro
  -- `H(μ^{*n}) / n` tends to their infimum as well as to `h(μ)`.
  have hsum (n : ℕ) : countablePartitionEntropy (μ.mconvolutionPower n) id =
      ∑ j ∈ Finset.range n, (countablePartitionEntropy (μ.mconvolutionPower (j + 1)) id -
        countablePartitionEntropy (μ.mconvolutionPower j) id) := by
    simpa [countablePartitionEntropy_dirac] using
      countablePartitionEntropy_mconvolutionPower_add_sub_eq_sum μ 0 n
  have hc0 : countablePartitionEntropy (μ.mconvolutionPower (0 + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower 0) id ≠ ∞ :=
    ne_top_of_le_ne_top (by rwa [zero_add, mconvolutionPower_one]) tsub_le_self
  refine tendsto_nhds_unique (tendsto_avezEntropy μ) ?_
  exact (ENNReal.tendsto_sum_range_div_of_antitone
    (antitone_countablePartitionEntropy_mconvolutionPower_succ_sub μ) hc0).congr fun n ↦ by
      rw [← hsum]

/-- For a probability measure (or the zero measure) of finite entropy on a countable discrete
left-cancellative monoid, every entropy increment `H(μ^{*(m+1)}) - H(μ^{*m})` is at least the
Avez entropy. -/
theorem avezEntropy_le_countablePartitionEntropy_mconvolutionPower_succ_sub [IsLeftCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] (hμ : countablePartitionEntropy μ id ≠ ∞)
    (m : ℕ) :
    μ.avezEntropy ≤ countablePartitionEntropy (μ.mconvolutionPower (m + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower m) id :=
  (avezEntropy_eq_iInf_countablePartitionEntropy_mconvolutionPower_succ_sub μ hμ).trans_le
    (iInf_le (fun n : ℕ ↦ countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id) m)

/-- **Entropy increments converge to the Avez entropy.** For a probability measure (or the zero
measure) of finite entropy on a countable discrete left-cancellative monoid, the increments
`H(μ^{*(n+1)}) - H(μ^{*n})` decrease to the Avez entropy `h(μ)`. -/
theorem tendsto_countablePartitionEntropy_mconvolutionPower_succ_sub [IsLeftCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] (hμ : countablePartitionEntropy μ id ≠ ∞) :
    Tendsto (fun n : ℕ ↦ countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id) atTop (𝓝 μ.avezEntropy) := by
  rw [avezEntropy_eq_iInf_countablePartitionEntropy_mconvolutionPower_succ_sub μ hμ]
  exact tendsto_atTop_iInf (antitone_countablePartitionEntropy_mconvolutionPower_succ_sub μ)

/-- For a probability measure (or the zero measure) of finite entropy on a countable discrete
left-cancellative monoid, `H(μ^{*(n+k)}) - H(μ^{*n}) → k h(μ)` as `n → ∞`, for every `k`. -/
theorem tendsto_countablePartitionEntropy_mconvolutionPower_add_sub [IsLeftCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] (hμ : countablePartitionEntropy μ id ≠ ∞)
    (k : ℕ) :
    Tendsto (fun n : ℕ ↦ countablePartitionEntropy (μ.mconvolutionPower (n + k)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id) atTop (𝓝 (k * μ.avezEntropy)) := by
  -- Telescope the difference into `k` consecutive increments.
  simp_rw [countablePartitionEntropy_mconvolutionPower_add_sub_eq_sum μ _ k]
  have hj (j : ℕ) : Tendsto (fun n : ℕ ↦
      countablePartitionEntropy (μ.mconvolutionPower (n + j + 1)) id -
        countablePartitionEntropy (μ.mconvolutionPower (n + j)) id) atTop (𝓝 μ.avezEntropy) :=
    (tendsto_countablePartitionEntropy_mconvolutionPower_succ_sub μ hμ).comp
      (tendsto_add_atTop_nat j)
  simpa using tendsto_finsetSum (Finset.range k) fun j _ ↦ hj j

end Increment

end Countable

section Finite

variable [MeasurableSingletonClass M]

/-- On a finite monoid the Avez entropy of a probability measure (or of the zero measure) is zero:
every convolution power has entropy at most `log |M|`, so `H(μ^{*n}) / n → 0`. -/
@[simp]
theorem avezEntropy_eq_zero_of_finite [Finite M] (μ : Measure M) [IsZeroOrProbabilityMeasure μ] :
    μ.avezEntropy = 0 := by
  cases nonempty_fintype M
  set C := ENNReal.ofReal (Real.log (Fintype.card M))
  have hle (n : ℕ) : 0 < n → μ.avezEntropy ≤ C / n := fun hn ↦
    (μ.avezEntropy_le_div hn).trans <| ENNReal.div_le_div_right
      (countablePartitionEntropy_le_ofReal_log_card measurable_id Finset.univ
        fun _ ↦ Finset.mem_univ _) _
  exact nonpos_iff_eq_zero.1 <| ge_of_tendsto
    (ENNReal.tendsto_const_div_atTop_nhds_zero_nat ENNReal.ofReal_ne_top) <|
    eventually_atTop.2 ⟨1, hle⟩

end Finite

section Uniform

open ProbabilityTheory

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- **Pathwise entropy of the uniform walk.** On a finite group, write `pₙ` for the law at time `n`
of the walk with uniform steps. Along every sequence `(xₙ)` in the group, in particular along every
path of the walk, `-(1/n) log pₙ(xₙ) = log |G| / n` for `n ≥ 1`, so it tends to `0`, the Avez
entropy of the uniform law (`MeasureTheory.Measure.avezEntropy_eq_zero_of_finite`). -/
theorem tendsto_neg_log_measureReal_mconvolutionPower_uniformOn_univ_div [Finite G] (x : ℕ → G) :
    Tendsto (fun n : ℕ ↦
        -Real.log (((uniformOn (Set.univ : Set G)).mconvolutionPower n).real {x n}) / n)
      atTop (𝓝 0) := by
  cases nonempty_fintype G
  refine (tendsto_const_div_atTop_nhds_zero_nat (Real.log (Fintype.card G))).congr'
    (eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩)
  dsimp only
  rw [measureReal_mconvolutionPower_uniformOn_univ_singleton (Nat.one_le_iff_ne_zero.1 hn),
    Real.log_inv, neg_neg]

end Uniform

end MeasureTheory.Measure
