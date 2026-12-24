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

On a cancellative monoid the Kaimanovich–Vershik inequality
(`MeasureTheory.Measure.countablePartitionEntropy_mconvolutionPower_add_add_le_add`) makes
`n ↦ H(μ^{*n})` concave, so the increments `H(μ^{*(n+1)}) - H(μ^{*n})` are nonincreasing. When
`H(μ) < ∞` they decrease to `h(μ)`, and `H(μ^{*(n+k)}) - H(μ^{*n}) → k h(μ)`; this is the limit
that relates the conditional entropy of the walk given its tail σ-algebra to `h(μ)`.

## Main definitions and results

* `MeasureTheory.Measure.avezEntropy`: the Avez entropy `h(μ) = ⨅ n, H(μ^{*(n+1)}) / (n + 1)`.
* `MeasureTheory.Measure.tendsto_avezEntropy`: `H(μ^{*n}) / n → h(μ)`.
* `MeasureTheory.Measure.avezEntropy_le_countablePartitionEntropy`: `h(μ) ≤ H(μ)`.
* `MeasureTheory.Measure.avezEntropy_eq_top_iff`: `h(μ) = ∞` exactly when `H(μ) = ∞`.
* `MeasureTheory.Measure.avezEntropy_dirac`: a walk with deterministic steps has Avez entropy `0`.
* `MeasureTheory.Measure.antitone_countablePartitionEntropy_mconvolutionPower_succ_sub`: the
  increments `H(μ^{*(n+1)}) - H(μ^{*n})` are nonincreasing.
* `MeasureTheory.Measure.avezEntropy_eq_iInf_countablePartitionEntropy_mconvolutionPower_succ_sub`,
  `MeasureTheory.Measure.tendsto_countablePartitionEntropy_mconvolutionPower_succ_sub`: if
  `H(μ) < ∞`, the increments decrease to `h(μ)`.
* `MeasureTheory.Measure.tendsto_countablePartitionEntropy_mconvolutionPower_add_sub`: if
  `H(μ) < ∞`, then `H(μ^{*(n+k)}) - H(μ^{*n}) → k h(μ)`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §14.1, (14.3) and the paragraph before it, p. 473.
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

/-- Monotonicity of `n ↦ H(μ^{*n})`, with the indices as hypotheses. -/
private theorem countablePartitionEntropy_mconvolutionPower_mono [IsLeftCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] ⦃a b : ℕ⦄ (hab : a ≤ b) :
    countablePartitionEntropy (μ.mconvolutionPower a) id ≤
      countablePartitionEntropy (μ.mconvolutionPower b) id :=
  monotone_countablePartitionEntropy_mconvolutionPower μ hab

/-- On a countable discrete cancellative monoid, the entropy increments
`H(μ^{*(n+1)}) - H(μ^{*n})` of the convolution powers of a probability measure (or the zero
measure) are nonincreasing in `n`: `n ↦ H(μ^{*n})` is concave. When `H(μ) = ∞` the increments are
`∞` at `n = 0` and `0` afterwards. -/
theorem antitone_countablePartitionEntropy_mconvolutionPower_succ_sub [IsCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] :
    Antitone fun n : ℕ ↦ countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id := by
  have hmono := countablePartitionEntropy_mconvolutionPower_mono μ
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have hn : n ≤ n + 1 := Nat.le_add_right n 1
  have key : countablePartitionEntropy (μ.mconvolutionPower (n + 1 + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id ≤
    countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id := by
    by_cases h0 : countablePartitionEntropy (μ.mconvolutionPower n) id = ∞
    · have h1 : countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id = ∞ :=
        top_le_iff.1 (h0 ▸ hmono hn)
      rw [h1, ENNReal.sub_top]
      exact zero_le
    -- The Kaimanovich–Vershik inequality `H(μ^{*(n+2)}) + H(μ^{*n}) ≤ 2 H(μ^{*(n+1)})`.
    have hkv := countablePartitionEntropy_mconvolutionPower_add_add_le_add μ 1 n 1
    rw [show 1 + n + 1 = n + 1 + 1 by omega, add_comm 1 n] at hkv
    rw [tsub_le_iff_right, ← ENNReal.add_le_add_iff_right h0]
    refine hkv.trans_eq ?_
    rw [add_right_comm, tsub_add_cancel_of_le (hmono hn)]
  exact key

/-- For a probability measure (or the zero measure) on a countable discrete left-cancellative
monoid, the Avez entropy is at least the infimum of the entropy increments
`H(μ^{*(n+1)}) - H(μ^{*n})`. -/
theorem iInf_countablePartitionEntropy_mconvolutionPower_succ_sub_le_avezEntropy
    [IsLeftCancelMul M] (μ : Measure M) [IsZeroOrProbabilityMeasure μ] :
    ⨅ n : ℕ, (countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id) ≤ μ.avezEntropy := by
  set L := ⨅ n : ℕ, (countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id -
    countablePartitionEntropy (μ.mconvolutionPower n) id)
  have hmono := countablePartitionEntropy_mconvolutionPower_mono μ
  -- Each increment is at least `L`, so `n L ≤ H(μ^{*n})`.
  have hmul (n : ℕ) : n * L ≤ countablePartitionEntropy (μ.mconvolutionPower n) id := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul,
        ← tsub_add_cancel_of_le (hmono (Nat.le_add_right n 1)), add_comm (_ - _)]
      exact add_le_add ih (iInf_le _ n)
  refine le_avezEntropy_iff.2 fun n hn ↦ ?_
  rw [ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 hn.ne'))
    (.inl (ENNReal.natCast_ne_top n)), mul_comm]
  exact hmul n

/-- For a probability measure (or the zero measure) of finite entropy on a countable discrete
cancellative monoid, every entropy increment `H(μ^{*(m+1)}) - H(μ^{*m})` is at least the Avez
entropy. -/
theorem avezEntropy_le_countablePartitionEntropy_mconvolutionPower_succ_sub [IsCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] (hμ : countablePartitionEntropy μ id ≠ ∞)
    (m : ℕ) :
    μ.avezEntropy ≤ countablePartitionEntropy (μ.mconvolutionPower (m + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower m) id := by
  set d := countablePartitionEntropy (μ.mconvolutionPower (m + 1)) id -
    countablePartitionEntropy (μ.mconvolutionPower m) id
  set C := countablePartitionEntropy (μ.mconvolutionPower m) id
  have hanti := antitone_countablePartitionEntropy_mconvolutionPower_succ_sub μ
  -- Increments after time `m` are at most `d`, so `H(μ^{*(m+k)}) ≤ C + k d`.
  have hle (k : ℕ) : countablePartitionEntropy (μ.mconvolutionPower (m + k)) id ≤ C + k * d := by
    induction k with
    | zero => simp [C]
    | succ k ih =>
      calc countablePartitionEntropy (μ.mconvolutionPower (m + (k + 1))) id
          ≤ (countablePartitionEntropy (μ.mconvolutionPower (m + k + 1)) id -
              countablePartitionEntropy (μ.mconvolutionPower (m + k)) id) +
            countablePartitionEntropy (μ.mconvolutionPower (m + k)) id := le_tsub_add
        _ ≤ d + (C + k * d) := add_le_add (hanti (Nat.le_add_right m k)) ih
        _ = C + (k + 1 : ℕ) * d := by push_cast; ring
  -- Hence `h(μ) ≤ C / (m + k + 1) + d` for every `k`, and `C / (m + k + 1) → 0`.
  have hbound (k : ℕ) : μ.avezEntropy ≤ C * ((m + k + 1 : ℕ) : ℝ≥0∞)⁻¹ + d := by
    have hk : ((k + 1 : ℕ) : ℝ≥0∞) ≤ ((m + k + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega)
    rw [← div_eq_mul_inv]
    calc μ.avezEntropy
        ≤ countablePartitionEntropy (μ.mconvolutionPower (m + k + 1)) id / (m + k + 1 : ℕ) :=
          μ.avezEntropy_le_div (Nat.add_one_pos (m + k))
      _ ≤ (C + (k + 1 : ℕ) * d) / (m + k + 1 : ℕ) := by gcongr; exact hle (k + 1)
      _ = C / (m + k + 1 : ℕ) + (k + 1 : ℕ) * d / (m + k + 1 : ℕ) := ENNReal.add_div
      _ ≤ C / (m + k + 1 : ℕ) + d := by
        gcongr
        refine ENNReal.div_le_of_le_mul ?_
        rw [mul_comm]
        gcongr
  have hN : Tendsto (fun k : ℕ ↦ m + k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ (Nat.le_add_left k m).trans (Nat.le_add_right _ 1)) tendsto_id
  have hlim : Tendsto (fun k : ℕ ↦ C * ((m + k + 1 : ℕ) : ℝ≥0∞)⁻¹ + d) atTop (𝓝 (C * 0 + d)) :=
    (ENNReal.Tendsto.const_mul (ENNReal.tendsto_inv_nat_nhds_zero.comp hN)
      (.inr (countablePartitionEntropy_mconvolutionPower_ne_top μ hμ m))).add tendsto_const_nhds
  simpa using ge_of_tendsto' hlim hbound

/-- For a probability measure (or the zero measure) of finite entropy on a countable discrete
cancellative monoid, the Avez entropy is the infimum of the entropy increments
`H(μ^{*(n+1)}) - H(μ^{*n})`. -/
theorem avezEntropy_eq_iInf_countablePartitionEntropy_mconvolutionPower_succ_sub [IsCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] (hμ : countablePartitionEntropy μ id ≠ ∞) :
    μ.avezEntropy = ⨅ n : ℕ, (countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id) :=
  le_antisymm (le_iInf (avezEntropy_le_countablePartitionEntropy_mconvolutionPower_succ_sub μ hμ))
    (iInf_countablePartitionEntropy_mconvolutionPower_succ_sub_le_avezEntropy μ)

/-- **Entropy increments converge to the Avez entropy.** For a probability measure (or the zero
measure) of finite entropy on a countable discrete cancellative monoid, the increments
`H(μ^{*(n+1)}) - H(μ^{*n})` decrease to the Avez entropy `h(μ)`. -/
theorem tendsto_countablePartitionEntropy_mconvolutionPower_succ_sub [IsCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] (hμ : countablePartitionEntropy μ id ≠ ∞) :
    Tendsto (fun n : ℕ ↦ countablePartitionEntropy (μ.mconvolutionPower (n + 1)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id) atTop (𝓝 μ.avezEntropy) := by
  rw [avezEntropy_eq_iInf_countablePartitionEntropy_mconvolutionPower_succ_sub μ hμ]
  exact tendsto_atTop_iInf (antitone_countablePartitionEntropy_mconvolutionPower_succ_sub μ)

/-- For a probability measure (or the zero measure) of finite entropy on a countable discrete
cancellative monoid, `H(μ^{*(n+k)}) - H(μ^{*n}) → k h(μ)` as `n → ∞`, for every `k`. -/
theorem tendsto_countablePartitionEntropy_mconvolutionPower_add_sub [IsCancelMul M]
    (μ : Measure M) [IsZeroOrProbabilityMeasure μ] (hμ : countablePartitionEntropy μ id ≠ ∞)
    (k : ℕ) :
    Tendsto (fun n : ℕ ↦ countablePartitionEntropy (μ.mconvolutionPower (n + k)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id) atTop (𝓝 (k * μ.avezEntropy)) := by
  have hmono := countablePartitionEntropy_mconvolutionPower_mono μ
  -- Telescope the difference into `k` consecutive increments.
  have htel (n : ℕ) : countablePartitionEntropy (μ.mconvolutionPower (n + k)) id -
      countablePartitionEntropy (μ.mconvolutionPower n) id =
        ∑ j ∈ Finset.range k, (countablePartitionEntropy (μ.mconvolutionPower (n + j + 1)) id -
          countablePartitionEntropy (μ.mconvolutionPower (n + j)) id) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, ← add_assoc, add_comm (_ - _ : ℝ≥0∞),
        tsub_add_tsub_cancel (hmono (Nat.le_add_right _ _)) (hmono (Nat.le_add_right _ _))]
  simp_rw [htel]
  have hj (j : ℕ) : Tendsto (fun n : ℕ ↦
      countablePartitionEntropy (μ.mconvolutionPower (n + j + 1)) id -
        countablePartitionEntropy (μ.mconvolutionPower (n + j)) id) atTop (𝓝 μ.avezEntropy) :=
    (tendsto_countablePartitionEntropy_mconvolutionPower_succ_sub μ hμ).comp
      (tendsto_add_atTop_nat j)
  simpa using tendsto_finsetSum (Finset.range k) fun j _ ↦ hj j

end Increment

end Countable

end MeasureTheory.Measure
