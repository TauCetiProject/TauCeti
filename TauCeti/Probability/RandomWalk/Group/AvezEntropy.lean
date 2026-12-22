/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.PartitionEntropy.Convolution
import TauCeti.Analysis.Subadditive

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

## Main definitions and results

* `MeasureTheory.Measure.avezEntropy`: the Avez entropy `h(μ) = ⨅ n, H(μ^{*(n+1)}) / (n + 1)`.
* `MeasureTheory.Measure.tendsto_avezEntropy`: `H(μ^{*n}) / n → h(μ)`.
* `MeasureTheory.Measure.avezEntropy_le_countablePartitionEntropy`: `h(μ) ≤ H(μ)`.
* `MeasureTheory.Measure.avezEntropy_eq_top_iff`: `h(μ) = ∞` exactly when `H(μ) = ∞`.
* `MeasureTheory.Measure.avezEntropy_dirac`: a walk with deterministic steps has Avez entropy `0`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.1, (14.3) and the paragraph before it, p. 473.
* A. Avez, Entropie des groupes de type fini, *C. R. Acad. Sci. Paris Sér. A* 275 (1972),
  1363–1366, cited through Lyons and Peres.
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

/-- A lower bound for the Avez entropy is a lower bound for the entropy of every convolution power
of positive order divided by that order. -/
theorem le_avezEntropy_iff {μ : Measure M} {c : ℝ≥0∞} :
    c ≤ μ.avezEntropy ↔
      ∀ n, 0 < n → c ≤ countablePartitionEntropy (μ.mconvolutionPower n) id / n := by
  refine ⟨fun h n hn ↦ h.trans (μ.avezEntropy_le_div hn), fun h ↦ le_iInf fun n ↦ ?_⟩
  simpa only [Nat.cast_succ] using h (n + 1) n.succ_pos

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
  rcases eq_or_ne (countablePartitionEntropy μ id) ∞ with htop | hfin
  · -- Both the Avez entropy and every term of positive index are infinite.
    have h : μ.avezEntropy = ∞ := avezEntropy_eq_top_iff.2 htop
    rw [h]
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨1, fun n hn ↦
      (top_le_iff.1 (h ▸ μ.avezEntropy_le_div hn)).symm⟩)
  · -- Fekete's lemma for the subadditive entropies, which are finite from `H(μ) < ∞` on.
    exact tendsto_div_ennreal_of_subadditive (countablePartitionEntropy_mconvolutionPower_add_le μ)
      (by rwa [mconvolutionPower_one])

end Countable

end MeasureTheory.Measure
