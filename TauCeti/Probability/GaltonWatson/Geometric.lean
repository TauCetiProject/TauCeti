/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Topology.UnitInterval.Half

/-!
# The geometric and fractional-linear Galton–Watson processes

For an offspring law `ν` whose generating function `f = pgf id ν` has the fractional-linear form
`f s = 1 - m (1 - s) / (1 + α (1 - s))`, every iterate `f^[n]` remains fractional-linear:

  `f^[n] s = 1 - m ^ n (1 - s) / (1 + α Sₙ (1 - s))`,  `Sₙ = 1 + m + ⋯ + m ^ (n - 1)`.

The geometric offspring law `geometricMeasure p` on `ℕ` (failures before the first success, of mean
`m = (1 - p) / p` and generating function `f s = p / (1 - (1 - p) s) = (1 + m (1 - s))⁻¹` on
`[-1, 1]`) is the case `α = m`. Here `1 + m Sₙ = Sₙ₊₁`, so the probability of extinction by
generation `n` is `P(Z n = 0) = Sₙ / Sₙ₊₁` for every `p ∈ [0, 1]` (including `p = 0`, where
`geometricMeasure 0 = dirac 0` and `(1 - 0) / 0 = 0`), the survival probability is
`P(Z n > 0) = m ^ n / Sₙ₊₁`, and for `p ≠ 0` the extinction probability is
`p / max p (1 - p)` (`1` for `p ≥ 1 / 2`, and `p / (1 - p) = 1 / m` for `0 < p < 1 / 2`).

Inverting the generating function of generation `n` identifies `((ν.gwKernel ^ n) 1)` as a
zero-modified shifted geometric law: conditioned on survival `{0 < Z n}`, the excess `Z n - 1` has
exact geometric law of success probability `(1 + α Sₙ)⁻¹` (so `Sₙ₊₁⁻¹` for geometric offspring,
and `(n + 1)⁻¹` in the critical case `p = 1 / 2`).

## Main results

* `TauCeti.Probability.iterate_eq_one_sub_of_fractionalLinear`: `n`-th iterate of a
  fractional-linear map fixing `1` over an arbitrary field.
* `TauCeti.Probability.iterate_pgf_of_fractionalLinear`,
  `TauCeti.Probability.iterate_pgf_zero_of_fractionalLinear`: `n`-th iterate of a fractional-linear
  offspring generating function on `[-1, 1]` and at `0`.
* `TauCeti.Probability.pgf_geometricMeasure_eq_one_sub`,
  `TauCeti.Probability.pgf_geometricMeasure_eq_inv`,
  `TauCeti.Probability.iterate_pgf_geometricMeasure`,
  `TauCeti.Probability.iterate_pgf_geometricMeasure_zero`: closed-form generating function and
  iterates for `geometricMeasure p`, with specializations at `p = 1 / 2` and `p ≠ 1 / 2`.
* `MeasureTheory.Measure.offspringMean_geometricMeasure`,
  `MeasureTheory.Measure.offspringMean_geometricMeasure_eq_zero_iff`: offspring mean `(1 - p) / p`.
* `MeasureTheory.Measure.extinctionProb_of_fractionalLinear`,
  `MeasureTheory.Measure.extinctionProb_geometric`: exact extinction probabilities.
* `MeasureTheory.Measure.gwKernel_pow_apply_of_fractionalLinear`,
  `MeasureTheory.Measure.gwKernel_pow_apply_geometricMeasure`: `n`-th generation law as a
  zero-modified shifted geometric distribution.
* `MeasureTheory.Measure.IsGaltonWatson.measureReal_eq_zero_geometric`,
  `MeasureTheory.Measure.IsGaltonWatson.measureReal_pos_geometric`,
  `MeasureTheory.Measure.IsGaltonWatson.measureReal_eq_succ_geometric`,
  `MeasureTheory.Measure.IsGaltonWatson.measureReal_exists_eq_zero_geometric`,
  `MeasureTheory.Measure.IsGaltonWatson.hasLaw_sub_one_cond_pos_geometric`: generation-`n`
  probabilities, extinction probability, and exact survival-conditioned geometric law.

## References

* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer (1972), Chapter I, Section 4.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  Section 5.1.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press
  (2019), Section 4.3.4.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal unitInterval

namespace TauCeti.Probability

/-! ### Fractional-linear iteration -/

/-- Closed-form `n`-th iterate of a fractional-linear map fixing `1` over an arbitrary field: if
`f` preserves a set `S` and satisfies `f t = 1 - m * (1 - t) / (1 + α * (1 - t))` on `S`, then
`f^[n] s = 1 - m ^ n * (1 - s) / (1 + α * (∑ k ∈ range n, m ^ k) * (1 - s))` for every `s ∈ S`
whose strictly earlier denominators `1 + α * (∑ i ∈ range k, m ^ i) * (1 - s)` (`k < n`) are
nonzero. -/
theorem iterate_eq_one_sub_of_fractionalLinear {𝕜 : Type*} [Field 𝕜] {f : 𝕜 → 𝕜} {S : Set 𝕜}
    {m α : 𝕜} (hmaps : MapsTo f S S)
    (hf : ∀ t ∈ S, f t = 1 - m * (1 - t) / (1 + α * (1 - t))) (n : ℕ) {s : 𝕜} (hs : s ∈ S)
    (hD : ∀ k < n, 1 + α * (∑ i ∈ range k, m ^ i) * (1 - s) ≠ 0) :
    f^[n] s = 1 - m ^ n * (1 - s) / (1 + α * (∑ k ∈ range n, m ^ k) * (1 - s)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set Sn : 𝕜 := ∑ i ∈ range n, m ^ i
    set D : 𝕜 := 1 + α * Sn * (1 - s)
    set D' : 𝕜 := 1 + α * (Sn + m ^ n) * (1 - s)
    have hDn : D ≠ 0 := hD n (Nat.lt_succ_self n)
    have hih : f^[n] s = 1 - m ^ n * (1 - s) / D :=
      ih fun k hk => hD k (hk.trans (Nat.lt_succ_self n))
    rw [Function.iterate_succ_apply', hf _ (hmaps.iterate n hs), hih, Finset.sum_range_succ]
    have h1 : 1 - (1 - m ^ n * (1 - s) / D) = m ^ n * (1 - s) / D := by ring
    have hden : 1 + α * (m ^ n * (1 - s) / D) = D' / D := by
      rw [eq_div_iff hDn, add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ hDn]
      dsimp only [D, D']; ring
    rw [h1, hden]
    change 1 - m * (m ^ n * (1 - s) / D) / (D' / D) = 1 - m ^ (n + 1) * (1 - s) / D'
    by_cases hDn1 : D' = 0
    · simp [hDn1]
    · rw [pow_succ']; field_simp [hDn, hDn1]

/-- Monotonicity and convexity of a probability-generating function on `[0, 1]` force `0 ≤ m` and
`0 ≤ m * α` whenever `pgf id ν` is fractional-linear with parameters `m, α` on `[0, 1]`. -/
private theorem nonneg_of_pgf_eq_fractionalLinear {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {m α : ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) :
    0 ≤ m ∧ 0 ≤ m * α := by
  set u : ℝ := min (1 / 2) (1 / (4 * (|α| + 1)))
  have hu_pos : 0 < u := lt_min (by norm_num) (by positivity)
  have hu_le : u ≤ 1 / 2 := min_le_left _ _
  have hαu : |α| * (2 * u) < 1 / 2 := by
    have hle : u ≤ 1 / (4 * (|α| + 1)) := min_le_right _ _
    rw [le_div_iff₀' (by positivity)] at hle
    nlinarith [abs_nonneg α]
  have hd1 : 0 < 1 + α * u := by
    have h1 : -(α * u) ≤ |α| * u := by
      simpa [abs_mul, abs_of_pos hu_pos] using neg_le_abs (α * u)
    nlinarith
  have hd2 : 0 < 1 + α * (2 * u) := by
    have h2 : -(α * (2 * u)) ≤ |α| * (2 * u) := by
      simpa [abs_mul, abs_of_pos (show 0 < 2 * u by linarith)] using neg_le_abs (α * (2 * u))
    linarith
  have hm : 0 ≤ m := by
    have hle : pgf id ν (1 - u) ≤ pgf id ν 1 :=
      monotoneOn_pgf ν ⟨by linarith, by linarith⟩ ⟨zero_le_one, le_rfl⟩ (by linarith)
    rw [hf (1 - u) ⟨by linarith, by linarith⟩, pgf_one, probReal_univ, sub_sub_cancel] at hle
    have hmu : 0 ≤ m * u := by simpa using (le_div_iff₀ hd1).mp (by linarith : 0 ≤ m * u / _)
    exact nonneg_of_mul_nonneg_left hmu hu_pos
  refine ⟨hm, ?_⟩
  obtain ⟨_, hconv_fn⟩ := convexOn_pgf ν
  have hconv := hconv_fn (x := 1 - 2 * u) ⟨by linarith, by linarith⟩
    (y := 1) ⟨zero_le_one, le_rfl⟩ (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have hmid : (1 / 2 : ℝ) * (1 - 2 * u) + (1 / 2 : ℝ) * 1 = 1 - u := by ring
  simp only [smul_eq_mul, hmid, pgf_one, probReal_univ] at hconv
  rw [hf (1 - u) ⟨by linarith, by linarith⟩, hf (1 - 2 * u) ⟨by linarith, by linarith⟩,
    sub_sub_cancel, sub_sub_cancel] at hconv
  have hsub : m * u / (1 + α * (2 * u)) ≤ m * u / (1 + α * u) := by
    have : m * (2 * u) / (1 + α * (2 * u)) = 2 * (m * u / (1 + α * (2 * u))) := by ring
    linarith
  rw [div_le_div_iff₀ hd2 hd1] at hsub
  exact nonneg_of_mul_nonneg_left (by nlinarith : 0 ≤ m * α * u ^ 2) (sq_pos_of_pos hu_pos)

/-- Shared iteration helper for fractional-linear probability-generating functions on an invariant
subset `S ⊆ (-∞, 1]`. -/
private theorem iterate_pgf_of_fractionalLinear_on {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {S : Set ℝ} {m α : ℝ} (hS : ∀ t ∈ S, t ≤ 1) (hmaps : MapsTo (pgf id ν) S S)
    (hf0 : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t)))
    (hfS : ∀ t ∈ S, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t)))
    (n : ℕ) {s : ℝ} (hs : s ∈ S) :
    (pgf id ν)^[n] s = 1 - m ^ n * (1 - s) / (1 + α * (∑ k ∈ range n, m ^ k) * (1 - s)) := by
  obtain ⟨hm, hmα⟩ := nonneg_of_pgf_eq_fractionalLinear hf0
  rcases hm.eq_or_lt with rfl | hm_pos
  · cases n with
    | zero => simp
    | succ n => rw [Function.iterate_succ_apply', hfS _ (hmaps.iterate n hs)]; simp
  · have hα : 0 ≤ α := nonneg_of_mul_nonneg_right hmα hm_pos
    refine iterate_eq_one_sub_of_fractionalLinear hmaps hfS n hs fun k _ => ne_of_gt ?_
    have hsum : 0 ≤ ∑ i ∈ range k, m ^ i := Finset.sum_nonneg fun i _ => pow_nonneg hm i
    linarith [mul_nonneg (mul_nonneg hα hsum) (sub_nonneg.mpr (hS s hs))]

/-- If the generating function of a probability measure `ν` on `ℕ` has the fractional-linear form
`1 - m * (1 - t) / (1 + α * (1 - t))` on `[-1, 1]`, then its `n`-th iterate on `[-1, 1]` is
`1 - m ^ n * (1 - s) / (1 + α * (∑ k ∈ range n, m ^ k) * (1 - s))`. -/
theorem iterate_pgf_of_fractionalLinear {ν : Measure ℕ} [IsProbabilityMeasure ν] {m α : ℝ}
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t)))
    (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    (pgf id ν)^[n] s = 1 - m ^ n * (1 - s) / (1 + α * (∑ k ∈ range n, m ^ k) * (1 - s)) := by
  have hmaps : MapsTo (pgf id ν) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := fun t ht =>
    abs_le.mp <| by simpa only [probReal_univ] using abs_pgf_le (μ := ν) id (abs_le.mpr ht)
  exact iterate_pgf_of_fractionalLinear_on (S := Icc (-1 : ℝ) 1) (fun _ ht => ht.right) hmaps
    (fun t ht => hf t ⟨by linarith [ht.left], ht.right⟩) hf n (abs_le.mp hs)

/-- If the generating function of a probability measure `ν` on `ℕ` has the fractional-linear form
`1 - m * (1 - t) / (1 + α * (1 - t))` on `[0, 1]`, then its `n`-th iterate at `0` is
`1 - m ^ n / (1 + α * ∑ k ∈ range n, m ^ k)`. -/
theorem iterate_pgf_zero_of_fractionalLinear {ν : Measure ℕ} [IsProbabilityMeasure ν] {m α : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) (n : ℕ) :
    (pgf id ν)^[n] 0 = 1 - m ^ n / (1 + α * ∑ k ∈ range n, m ^ k) := by
  simpa using iterate_pgf_of_fractionalLinear_on (S := Icc (0 : ℝ) 1) (fun _ ht => ht.right)
    (mapsTo_pgf_Icc ν) hf hf n ⟨le_rfl, zero_le_one⟩

/-! ### Generating function and iterates of the geometric offspring law -/

/-- The ratio `(1 - p) / p` is nonnegative for every `p` in `[0, 1]`. -/
private theorem geometricRatio_nonneg (p : unitInterval) : 0 ≤ (1 - (p : ℝ)) / p :=
  div_nonneg (sub_nonneg.mpr (unitInterval.le_one p)) (unitInterval.nonneg p)

/-- The mean `(1 - p) / p` of `geometricMeasure unitInterval.half` equals `1`. -/
private theorem geometricRatio_half :
    (1 - (unitInterval.half : ℝ)) / (unitInterval.half : ℝ) = 1 := by
  rw [unitInterval.coe_half]; norm_num

/-- On `[-1, 1]`, the probability-generating function of `geometricMeasure p` has the
fractional-linear form `1 - m * (1 - s) / (1 + m * (1 - s))` with `m = (1 - p) / p`, for every `p`
in the unit interval (including `p = 0`, where `geometricMeasure 0 = dirac 0` and `m = 0`). -/
theorem pgf_geometricMeasure_eq_one_sub (p : unitInterval) {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (geometricMeasure p) s =
      1 - ((1 - (p : ℝ)) / p) * (1 - s) / (1 + ((1 - (p : ℝ)) / p) * (1 - s)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [pgf_geometricMeasure_zero]
  · have hp0 : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
    have hq0 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr (unitInterval.le_one p)
    have ht : |(1 - (p : ℝ)) * s| < 1 := by
      rw [abs_mul, abs_of_nonneg hq0]
      calc (1 - (p : ℝ)) * |s| ≤ (1 - (p : ℝ)) * 1 := mul_le_mul_of_nonneg_left hs hq0
        _ < 1 := by linarith
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr (abs_le.mp hs).right
    have hden1 : 0 < 1 - (1 - (p : ℝ)) * s := by linarith [(abs_lt.mp ht).right]
    have hden2 : 0 < 1 + (1 - (p : ℝ)) / p * (1 - s) := by positivity
    rw [pgf_geometricMeasure hp ht]
    field_simp [hp0.ne', hden1.ne', hden2.ne']
    ring

/-- On `[-1, 1]`, the probability-generating function of `geometricMeasure p` equals
`(1 + ((1 - p) / p) * (1 - s))⁻¹`, for every `p` in the unit interval. -/
theorem pgf_geometricMeasure_eq_inv (p : unitInterval) {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (geometricMeasure p) s = (1 + ((1 - (p : ℝ)) / p) * (1 - s))⁻¹ := by
  rw [pgf_geometricMeasure_eq_one_sub p hs]
  set x : ℝ := (1 - (p : ℝ)) / p * (1 - s)
  have hden : 0 < 1 + x := by
    have : 0 ≤ x := mul_nonneg (geometricRatio_nonneg p) (sub_nonneg.mpr (abs_le.mp hs).right)
    linarith
  field_simp [hden.ne']
  ring

/-- Geometric sum recurrence `1 + m * ∑ k ∈ range n, m ^ k = ∑ k ∈ range (n + 1), m ^ k`. -/
private theorem one_add_mul_sum_range_pow (m : ℝ) (n : ℕ) :
    1 + m * ∑ k ∈ range n, m ^ k = ∑ k ∈ range (n + 1), m ^ k := by
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  simp_rw [← pow_succ']
  ring

/-- `∑ k ∈ range (n + 1), m ^ k` is at least `1` whenever `0 ≤ m`. -/
private theorem one_le_sum_range_succ_pow {m : ℝ} (hm : 0 ≤ m) (n : ℕ) :
    1 ≤ ∑ k ∈ range (n + 1), m ^ k := by
  rw [← one_add_mul_sum_range_pow]
  linarith [mul_nonneg hm (Finset.sum_nonneg (s := range n) fun k _ => pow_nonneg hm k)]

/-- Closed-form `n`-th iterate of the probability-generating function of `geometricMeasure p` on
`[-1, 1]`, for every `p` in the unit interval. -/
theorem iterate_pgf_geometricMeasure (p : unitInterval) (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    (pgf id (geometricMeasure p))^[n] s =
      1 - ((1 - (p : ℝ)) / p) ^ n * (1 - s) /
        (1 + ((1 - (p : ℝ)) / p) * (∑ k ∈ range n, ((1 - (p : ℝ)) / p) ^ k) * (1 - s)) :=
  iterate_pgf_of_fractionalLinear (fun _ ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ht))
    n hs

/-- For the geometric offspring law of mean `m = (1 - p) / p`, the `n`-th iterate of its generating
function at `0` is `(1 + m + ⋯ + m ^ (n - 1)) / (1 + m + ⋯ + m ^ n)`, for every `p` in the unit
interval (including `p = 0`, where `geometricMeasure 0 = dirac 0` and `m = 0`). -/
theorem iterate_pgf_geometricMeasure_zero (p : unitInterval) (n : ℕ) :
    (pgf id (geometricMeasure p))^[n] 0 =
      (∑ k ∈ range n, ((1 - (p : ℝ)) / p) ^ k) /
        ∑ k ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ k := by
  set m : ℝ := (1 - (p : ℝ)) / p
  have hden : 0 < ∑ k ∈ range (n + 1), m ^ k :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_range_succ_pow (geometricRatio_nonneg p) n)
  rw [iterate_pgf_zero_of_fractionalLinear (m := m) (α := m)
    (fun t ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ⟨by linarith [ht.left], ht.right⟩)),
    one_add_mul_sum_range_pow, one_sub_div hden.ne', Finset.sum_range_succ, add_sub_cancel_right]

/-- In the critical geometric case `p = 1 / 2` (mean `1`), the `n`-th iterate of the generating
function on `[-1, 1]` is `1 - (1 - s) / (1 + n * (1 - s))`. -/
theorem iterate_pgf_geometricMeasure_half (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    (pgf id (geometricMeasure unitInterval.half))^[n] s =
      1 - (1 - s) / (1 + (n : ℝ) * (1 - s)) := by
  rw [iterate_pgf_geometricMeasure unitInterval.half n hs, geometricRatio_half]
  simp

/-- In the critical geometric case `p = 1 / 2`, the `n`-th iterate of the generating function at
`0` is `n / (n + 1)`. -/
theorem iterate_pgf_geometricMeasure_half_zero (n : ℕ) :
    (pgf id (geometricMeasure unitInterval.half))^[n] 0 = (n : ℝ) / ((n : ℝ) + 1) := by
  rw [iterate_pgf_geometricMeasure_zero, geometricRatio_half]
  simp

/-- Away from the critical parameter `p = 1 / 2`, the `n`-th iterate of the geometric generating
function at `0` simplifies to `(m ^ n - 1) / (m ^ (n + 1) - 1)` with `m = (1 - p) / p`. -/
theorem iterate_pgf_geometricMeasure_zero_of_ne_half {p : unitInterval}
    (hp : p ≠ unitInterval.half) (n : ℕ) :
    (pgf id (geometricMeasure p))^[n] 0 =
      (((1 - (p : ℝ)) / p) ^ n - 1) / (((1 - (p : ℝ)) / p) ^ (n + 1) - 1) := by
  set m : ℝ := (1 - (p : ℝ)) / p
  have hm1 : m ≠ 1 := by
    intro h
    rcases eq_or_ne p 0 with rfl | hp0
    · norm_num [m] at h
    · have hppos : (p : ℝ) ≠ 0 :=
        (unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp0)).ne'
      apply hp; ext; rw [unitInterval.coe_half]
      have : 1 - (p : ℝ) = (p : ℝ) := by rwa [div_eq_one_iff_eq hppos] at h
      linarith
  rw [iterate_pgf_geometricMeasure_zero, geom_sum_eq hm1, geom_sum_eq hm1]
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr hm1) _ _

end TauCeti.Probability

namespace MeasureTheory.Measure

open TauCeti.Probability

/-! ### Offspring mean and extinction probability -/

/-- The offspring mean of `geometricMeasure p` is `ENNReal.ofReal ((1 - p) / p)` for every `p` in
`[0, 1]` (including `p = 0`, where `geometricMeasure 0 = dirac 0` and `(1 - 0) / 0 = 0`). -/
theorem offspringMean_geometricMeasure (p : unitInterval) :
    (geometricMeasure p).offspringMean = ENNReal.ofReal ((1 - (p : ℝ)) / p) := by
  rw [offspringMean_def, lintegral_cast_geometricMeasure]

/-- The geometric offspring law has mean zero exactly at the two degenerate endpoints `p = 0` and
`p = 1`, where it equals `dirac 0`. -/
theorem offspringMean_geometricMeasure_eq_zero_iff (p : unitInterval) :
    (geometricMeasure p).offspringMean = 0 ↔ p = 0 ∨ p = 1 := by
  rw [offspringMean_geometricMeasure, ENNReal.ofReal_eq_zero]
  constructor
  · intro h
    rcases eq_or_ne p 0 with rfl | hp0
    · exact Or.inl rfl
    · right
      have hppos : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp0)
      have h1 : 1 - (p : ℝ) ≤ 0 := by simpa using (div_le_iff₀ hppos).mp h
      ext; change (p : ℝ) = 1
      exact le_antisymm (unitInterval.le_one p) (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- Any fixed point `s ∈ [0, 1]` of a fractional-linear generating function with `0 ≤ α` satisfies
`s = 1` or `1 + α * (1 - s) = m`. -/
private theorem eq_one_or_of_pgf_fractionalLinear_eq_self {ν : Measure ℕ}
    {m α : ℝ} (hα : 0 ≤ α)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t)))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hfs : pgf id ν s = s) :
    s = 1 ∨ 1 + α * (1 - s) = m := by
  have hd : 0 < 1 + α * (1 - s) := by nlinarith [hs.right]
  rw [hf s hs] at hfs
  have hmul : (1 - s) * (1 + α * (1 - s) - m) = 0 := by
    have : m * (1 - s) / (1 + α * (1 - s)) = 1 - s := by linarith
    rw [div_eq_iff hd.ne'] at this; linarith
  exact (mul_eq_zero.mp hmul).imp (fun h1 => by linarith) (fun h2 => by linarith)

/-- Supercritical case `1 < m` of `extinctionProb_of_fractionalLinear`. -/
private theorem extinctionProb_of_fractionalLinear_of_one_lt {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {m α : ℝ} (hα : 0 ≤ α) (hm1 : 1 < m)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) :
    ν.extinctionProb = 1 - (m - 1) / α := by
  have h0 : 0 ≤ pgf id ν 0 := by rw [pgf_zero]; exact measureReal_nonneg
  rw [hf 0 ⟨le_rfl, zero_le_one⟩] at h0
  have hm_le : m ≤ 1 + α := (div_le_one (by linarith : 0 < 1 + α)).mp (by simpa using h0)
  have hα_pos : 0 < α := by linarith
  set q : ℝ := 1 - (m - 1) / α
  have hq_mem : q ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [(div_le_one hα_pos).mpr (by linarith : m - 1 ≤ α)],
      by linarith [div_nonneg (by linarith : 0 ≤ m - 1) hα_pos.le]⟩
  have hq_fix : pgf id ν q = q := by
    rw [hf q hq_mem, show 1 - q = (m - 1) / α by simp [q]]
    dsimp only [q]; field_simp [hα_pos.ne', (by linarith : m ≠ 0)]; ring
  refine isLeast_extinctionProb.unique ⟨⟨hq_mem.left, hq_mem.right, hq_fix⟩, ?_⟩
  rintro s ⟨hs0, hs1, hfs⟩
  rcases eq_one_or_of_pgf_fractionalLinear_eq_self hα hf ⟨hs0, hs1⟩ hfs with rfl | h2
  · exact hq_mem.right
  · exact (show s = q by dsimp only [q]; field_simp [hα_pos.ne']; linarith).ge

/-- **Extinction probability of a fractional-linear offspring law.** If `pgf id ν` equals
`1 - m * (1 - t) / (1 + α * (1 - t))` on `[0, 1]` and `(m, α) ≠ (1, 0)` (which excludes only the
point mass `dirac 1`), then `ν.extinctionProb = 1 - max 0 (m - 1) / α`: it equals `1` when `m ≤ 1`
and `1 - (m - 1) / α` when `m > 1`. -/
theorem extinctionProb_of_fractionalLinear {ν : Measure ℕ} [IsProbabilityMeasure ν] {m α : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t)))
    (h : m ≠ 1 ∨ α ≠ 0) :
    ν.extinctionProb = 1 - max 0 (m - 1) / α := by
  obtain ⟨hm, hmα⟩ := nonneg_of_pgf_eq_fractionalLinear hf
  rcases hm.eq_or_lt with rfl | hm_pos
  · have hq : ν.extinctionProb = 1 :=
      isLeast_extinctionProb.unique ⟨⟨zero_le_one, le_rfl, by simp⟩, fun s ⟨hs0, hs1, hfs⟩ => by
        rw [hf s ⟨hs0, hs1⟩] at hfs; norm_num at hfs; linarith⟩
    rw [hq, max_eq_left (by norm_num)]; simp
  · have hα : 0 ≤ α := nonneg_of_mul_nonneg_right hmα hm_pos
    by_cases hm1 : m ≤ 1
    · have hstrict : m < 1 ∨ 0 < α :=
        h.imp (fun hne => lt_of_le_of_ne hm1 hne) (fun hα0 => lt_of_le_of_ne hα (Ne.symm hα0))
      have hq : ν.extinctionProb = 1 :=
        isLeast_extinctionProb.unique ⟨⟨zero_le_one, le_rfl, by simp⟩, fun s ⟨hs0, hs1, hfs⟩ => by
          rcases eq_one_or_of_pgf_fractionalLinear_eq_self hα hf ⟨hs0, hs1⟩ hfs with rfl | h2
          · exact le_rfl
          · by_contra! hlt; rcases hstrict with hmlt | hαpos <;> nlinarith⟩
      rw [hq, max_eq_left (by linarith)]; simp
    · push Not at hm1
      rw [extinctionProb_of_fractionalLinear_of_one_lt hα hm1 hf, max_eq_right (by linarith)]

/-- The extinction probability of the Galton–Watson process with geometric offspring law of
parameter `p ≠ 0` is `p / max p (1 - p)`: it equals `1` for `p ≥ 1 / 2` and `p / (1 - p)` for
`0 < p < 1 / 2`. At `p = 0`, Mathlib's `geometricMeasure 0 = dirac 0` has extinction probability
`1` while `0 / max 0 1 = 0`. -/
theorem extinctionProb_geometric {p : unitInterval} (hp : p ≠ 0) :
    (geometricMeasure p).extinctionProb = (p : ℝ) / max (p : ℝ) (1 - p) := by
  set m : ℝ := (1 - (p : ℝ)) / p
  have hp0 : 0 < (p : ℝ) := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hne : m ≠ 1 ∨ m ≠ 0 := by by_cases h : m = 1 <;> [exact Or.inr (by simp [h]); exact Or.inl h]
  rw [extinctionProb_of_fractionalLinear (m := m) (α := m)
    (fun t ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ⟨by linarith [ht.left], ht.right⟩))
    hne]
  rcases le_total (p : ℝ) (1 - (p : ℝ)) with hle | hge
  · have hm1 : 1 ≤ m := (one_le_div hp0).mpr hle
    rw [max_eq_right (sub_nonneg.mpr hm1), max_eq_right hle]
    have h1p : 0 < 1 - (p : ℝ) := lt_of_lt_of_le hp0 hle
    simp only [m]; field_simp [hp0.ne', h1p.ne']; ring
  · have hm1 : m ≤ 1 := (div_le_one hp0).mpr hge
    rw [max_eq_left (sub_nonpos.mpr hm1), max_eq_left hge, zero_div, sub_zero, div_self hp0.ne']

/-- For `p ≥ 1 / 2`, the geometric offspring law is subcritical or critical and dies out almost
surely. -/
theorem extinctionProb_geometric_of_half_le {p : unitInterval} (hp : (1 / 2 : ℝ) ≤ p) :
    (geometricMeasure p).extinctionProb = 1 := by
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp; linarith
  have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le (by norm_num) hp
  rw [extinctionProb_geometric hp0, max_eq_left (by linarith), div_self hp_pos.ne']

/-- For `0 < p ≤ 1 / 2`, the extinction probability of `geometricMeasure p` is `p / (1 - p)`. -/
theorem extinctionProb_geometric_of_le_half {p : unitInterval} (hp0 : p ≠ 0)
    (hp : (p : ℝ) ≤ 1 / 2) :
    (geometricMeasure p).extinctionProb = (p : ℝ) / (1 - p) := by
  rw [extinctionProb_geometric hp0, max_eq_right (by linarith)]

/-- At `p = 0`, Mathlib's `geometricMeasure 0 = dirac 0` has extinction probability `1`. -/
@[simp]
theorem extinctionProb_geometric_zero : (geometricMeasure 0).extinctionProb = 1 := by
  simp only [geometricMeasure_zero, extinctionProb_dirac_zero]

/-- At the critical parameter `p = 1 / 2`, the geometric offspring law dies out almost surely. -/
@[simp]
theorem extinctionProb_geometric_half : (geometricMeasure unitInterval.half).extinctionProb = 1 :=
  extinctionProb_geometric_of_half_le (by rw [unitInterval.coe_half])

/-- At `p = 1`, `geometricMeasure 1 = dirac 0` has extinction probability `1`. -/
theorem extinctionProb_geometric_one : (geometricMeasure 1).extinctionProb = 1 := by
  simp only [geometricMeasure_one, extinctionProb_dirac_zero]

/-! ### Exact `n`-th generation law -/

/-- For `1 ≤ D`, clamping `D⁻¹` to `[0, 1]` leaves its real value unchanged. -/
private theorem coe_projIcc_inv {D : ℝ} (hD : 1 ≤ D) :
    ((Set.projIcc (0 : ℝ) 1 zero_le_one D⁻¹ : unitInterval) : ℝ) = D⁻¹ :=
  congrArg Subtype.val <| Set.projIcc_of_mem zero_le_one
    ⟨inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one hD).le, inv_le_one_of_one_le₀ hD⟩

/-- For `1 ≤ D`, `Set.projIcc 0 1 zero_le_one D⁻¹` is nonzero in the unit interval. -/
private theorem projIcc_inv_ne_zero {D : ℝ} (hD : 1 ≤ D) :
    Set.projIcc (0 : ℝ) 1 zero_le_one D⁻¹ ≠ 0 := fun h0 => by
  have hval : ((Set.projIcc (0 : ℝ) 1 zero_le_one D⁻¹ : unitInterval) : ℝ) = 0 := by simp [h0]
  rw [coe_projIcc_inv hD] at hval
  exact (inv_pos.mpr (lt_of_lt_of_le zero_lt_one hD)).ne' hval

/-- A probability measure on `ℕ` assigning mass `1` to `{0}` is `dirac 0`. -/
private theorem eq_dirac_zero_of_measureReal_zero_eq_one {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (h0 : ν.real {0} = 1) : ν = dirac 0 := by
  have hν0 : ν {0} = 1 := by rw [← ofReal_measureReal, h0, ENNReal.ofReal_one]
  have hcompl : ν {0}ᶜ = 0 := (prob_compl_eq_zero_iff (measurableSet_singleton 0)).mpr hν0
  refine Measure.ext_of_singleton fun k => ?_
  cases k with
  | zero => simp [hν0]
  | succ k =>
    have hk : ({k + 1} : Set ℕ) ⊆ {0}ᶜ := by intro x hx; simp_all
    simp [measure_mono_null hk hcompl]

/-- Probability-generating function of a zero-modified shifted geometric law on `(-1, 1)`. -/
private theorem pgf_zeroModifiedGeometric {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {D : ℝ}
    (hD : 1 ≤ D) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) :
    pgf id (ENNReal.ofReal (1 - q) • dirac 0 +
        ENNReal.ofReal q • (geometricMeasure (Set.projIcc 0 1 zero_le_one D⁻¹)).map (· + 1)) s =
      1 - q * D * (1 - s) / (1 + (D - 1) * (1 - s)) := by
  set r : unitInterval := Set.projIcc 0 1 zero_le_one D⁻¹
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have habs : |s| ≤ 1 := abs_le.mpr ⟨hs.left.le, hs.right.le⟩
  have hpgf_shift : ∫ k : ℕ, s ^ k ∂((geometricMeasure r).map (· + 1)) =
      s / (1 + (D - 1) * (1 - s)) := by
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp_rw [pow_succ']
    rw [integral_const_mul,
      show (∫ a : ℕ, s ^ a ∂geometricMeasure r) = pgf id (geometricMeasure r) s from
        (pgf_def id (geometricMeasure r) s).symm,
      pgf_geometricMeasure_eq_inv r habs, coe_projIcc_inv hD,
      show (1 - D⁻¹) / D⁻¹ = D - 1 by field_simp [hDpos.ne'], div_eq_mul_inv]
  have hdir_int : Integrable (fun k : ℕ => s ^ k) (dirac 0) :=
    integrable_pow_of_abs_le_one aemeasurable_id habs
  have hshift_int : Integrable (fun k : ℕ => s ^ k) ((geometricMeasure r).map (· + 1)) :=
    integrable_pow_of_abs_le_one aemeasurable_id habs
  rw [pgf_def]; simp only [id_eq]
  rw [integral_add_measure (hdir_int.smul_measure ENNReal.ofReal_ne_top)
      (hshift_int.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, pow_zero, hpgf_shift]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1), ENNReal.toReal_ofReal hq0,
    mul_one]
  have hden : 0 < 1 + (D - 1) * (1 - s) := by nlinarith [hs.right]
  field_simp [hden.ne']; ring

/-- **Exact `n`-th generation law for fractional-linear offspring.** If `pgf id ν` equals
`1 - m * (1 - t) / (1 + α * (1 - t))` on `[-1, 1]`, then the law `(ν.gwKernel ^ n) 1` of generation
`n` is a zero-modified shifted geometric distribution: mass `1 - m ^ n / D` at `0`, and mass
`m ^ n / D` on the shifted geometric law `(geometricMeasure (projIcc 0 1 _ D⁻¹)).map (· + 1)`,
where `D = 1 + α * ∑ k ∈ range n, m ^ k`. -/
theorem gwKernel_pow_apply_of_fractionalLinear {ν : Measure ℕ} [IsProbabilityMeasure ν] {m α : ℝ}
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) (n : ℕ) :
    (ν.gwKernel ^ n) 1 =
      ENNReal.ofReal (1 - m ^ n / (1 + α * ∑ k ∈ range n, m ^ k)) • dirac 0 +
      ENNReal.ofReal (m ^ n / (1 + α * ∑ k ∈ range n, m ^ k)) •
        (geometricMeasure (Set.projIcc 0 1 zero_le_one
          (1 + α * ∑ k ∈ range n, m ^ k)⁻¹)).map (· + 1) := by
  obtain ⟨hm, hmα⟩ := nonneg_of_pgf_eq_fractionalLinear
    (fun t ht => hf t ⟨by linarith [ht.left], ht.right⟩)
  rcases hm.eq_or_lt with rfl | hm_pos
  · cases n with
    | zero => simp [Kernel.one_def, Kernel.id_apply, geometricMeasure_one]
    | succ n =>
      have hν0 : ν = dirac 0 := eq_dirac_zero_of_measureReal_zero_eq_one <| by
        simpa [pgf_zero] using hf 0 ⟨by norm_num, zero_le_one⟩
      have hpow : ((dirac 0 : Measure ℕ).gwKernel ^ (n + 1)) 1 = dirac 0 :=
        eq_dirac_zero_of_measureReal_zero_eq_one <| by
          simpa [Function.iterate_succ_apply'] using
            gwKernel_pow_apply_real_singleton_zero (ν := dirac 0) (n + 1) 1
      simp [hν0, hpow]
  · have hα : 0 ≤ α := nonneg_of_mul_nonneg_right hmα hm_pos
    set D : ℝ := 1 + α * ∑ k ∈ range n, m ^ k
    have hD : 1 ≤ D := by
      dsimp only [D]
      linarith [mul_nonneg hα (Finset.sum_nonneg (s := range n) fun k _ => pow_nonneg hm_pos.le k)]
    have hq_mem : (pgf id ν)^[n] 0 ∈ Icc (0 : ℝ) 1 := iterate_pgf_zero_mem_Icc ν n
    rw [iterate_pgf_zero_of_fractionalLinear
      (fun t ht => hf t ⟨by linarith [ht.left], ht.right⟩)] at hq_mem
    have hq0 : 0 ≤ m ^ n / D := by dsimp only [D]; linarith [hq_mem.right]
    have hq1 : m ^ n / D ≤ 1 := by dsimp only [D]; linarith [hq_mem.left]
    have : IsFiniteMeasure (ENNReal.ofReal (1 - m ^ n / D) • dirac 0 +
        ENNReal.ofReal (m ^ n / D) •
          (geometricMeasure (Set.projIcc 0 1 zero_le_one D⁻¹)).map (· + 1)) :=
      ⟨by simp [Measure.map_apply (measurable_of_countable _) MeasurableSet.univ,
        ENNReal.add_lt_top, ENNReal.ofReal_lt_top]⟩
    refine measure_eq_of_pgf_eqOn fun s hs => ?_
    rw [pgf_gwKernel_pow_apply n 1 (abs_le.mpr ⟨hs.left.le, hs.right.le⟩), pow_one,
      iterate_pgf_of_fractionalLinear hf n (abs_le.mpr ⟨hs.left.le, hs.right.le⟩),
      pgf_zeroModifiedGeometric hq0 hq1 hD hs,
      div_mul_cancel₀ _ (lt_of_lt_of_le zero_lt_one hD).ne']
    congr 2; dsimp only [D]; ring

/-- **Exact `n`-th generation law for geometric offspring.** Generation `n` of a Galton–Watson
process with geometric offspring law of mean `m = (1 - p) / p` has mass `Sₙ / Sₙ₊₁` at `0` and
mass `m ^ n / Sₙ₊₁` on the shifted geometric law of success probability `Sₙ₊₁⁻¹`, where
`Sⱼ = ∑ k ∈ range j, m ^ k`. -/
theorem gwKernel_pow_apply_geometricMeasure (p : unitInterval) (n : ℕ) :
    ((geometricMeasure p).gwKernel ^ n) 1 =
      ENNReal.ofReal ((∑ k ∈ range n, ((1 - (p : ℝ)) / p) ^ k) /
          ∑ k ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ k) • dirac 0 +
      ENNReal.ofReal (((1 - (p : ℝ)) / p) ^ n /
          ∑ k ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ k) •
        (geometricMeasure (Set.projIcc 0 1 zero_le_one
          (∑ k ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ k)⁻¹)).map (· + 1) := by
  set m : ℝ := (1 - (p : ℝ)) / p
  have hden : 0 < ∑ k ∈ range (n + 1), m ^ k :=
    lt_of_lt_of_le zero_lt_one (one_le_sum_range_succ_pow (geometricRatio_nonneg p) n)
  rw [gwKernel_pow_apply_of_fractionalLinear (m := m) (α := m)
    (fun _ ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ht)),
    one_add_mul_sum_range_pow, one_sub_div hden.ne', Finset.sum_range_succ, add_sub_cancel_right]

/-! ### Galton–Watson processes with fractional-linear and geometric offspring -/

section Process

variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μ : Measure Ω}

/-- A Galton–Watson process with fractional-linear offspring generating function
`1 - m * (1 - t) / (1 + α * (1 - t))` on `[0, 1]` has died out by generation `n` with probability
`1 - m ^ n / (1 + α * ∑ k ∈ range n, m ^ k)`. -/
theorem IsGaltonWatson.measureReal_eq_zero_of_fractionalLinear {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (h : IsGaltonWatson ν Z μ) {m α : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) (n : ℕ) :
    μ.real {ω | Z n ω = 0} = 1 - m ^ n / (1 + α * ∑ k ∈ range n, m ^ k) := by
  rw [h.measureReal_eq_zero, iterate_pgf_zero_of_fractionalLinear hf]

/-- A Galton–Watson process with fractional-linear offspring generating function
`1 - m * (1 - t) / (1 + α * (1 - t))` on `[0, 1]` survives to generation `n` with probability
`m ^ n / (1 + α * ∑ k ∈ range n, m ^ k)`. -/
theorem IsGaltonWatson.measureReal_pos_of_fractionalLinear {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (h : IsGaltonWatson ν Z μ) {m α : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) (n : ℕ) :
    μ.real {ω | 0 < Z n ω} = m ^ n / (1 + α * ∑ k ∈ range n, m ^ k) := by
  rw [h.measureReal_pos, iterate_pgf_zero_of_fractionalLinear hf, sub_sub_cancel]

/-- Exact positive-state probabilities for a Galton–Watson process with fractional-linear offspring
generating function on `[-1, 1]`. -/
theorem IsGaltonWatson.measureReal_eq_succ_of_fractionalLinear {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (h : IsGaltonWatson ν Z μ) {m α : ℝ}
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) (n k : ℕ) :
    μ.real {ω | Z n ω = k + 1} =
      m ^ n / (1 + α * ∑ i ∈ range n, m ^ i) ^ 2 *
        (α * (∑ i ∈ range n, m ^ i) / (1 + α * ∑ i ∈ range n, m ^ i)) ^ k := by
  obtain ⟨hm, hmα⟩ := nonneg_of_pgf_eq_fractionalLinear
    (fun t ht => hf t ⟨by linarith [ht.left], ht.right⟩)
  rw [(h.hasLaw n).measureReal_eq (measurableSet_singleton (k + 1)),
    gwKernel_pow_apply_of_fractionalLinear hf]
  rcases hm.eq_or_lt with rfl | hm_pos
  · cases n with
    | zero => cases k <;> simp [geometricMeasure_one, measureReal_def]
    | succ n => simp [measureReal_def]
  · have hα : 0 ≤ α := nonneg_of_mul_nonneg_right hmα hm_pos
    set D : ℝ := 1 + α * ∑ i ∈ range n, m ^ i
    have hD : 1 ≤ D := by
      dsimp only [D]
      linarith [mul_nonneg hα (Finset.sum_nonneg (s := range n) fun i _ => pow_nonneg hm_pos.le i)]
    have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one hD
    have hpre : (· + 1 : ℕ → ℕ) ⁻¹' {k + 1} = {k} := by ext j; simp
    rw [measureReal_def, add_apply, smul_apply, smul_apply,
      show {x : ℕ | x = k + 1} = {k + 1} from Set.ofPred_eq_eq_singleton,
      dirac_apply' 0 .of_discrete,
      indicator_of_notMem (by simp), smul_eq_mul, mul_zero, zero_add, smul_eq_mul,
      Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (k + 1)), hpre,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hm_pos.le n) hDpos.le),
      ← measureReal_def, geometricMeasure_real_singleton (projIcc_inv_ne_zero hD),
      coe_projIcc_inv hD,
      show 1 - D⁻¹ = α * (∑ i ∈ range n, m ^ i) / D by
        rw [show α * (∑ i ∈ range n, m ^ i) = D - 1 by simp [D]]
        field_simp [hDpos.ne']]
    ring_nf

/-- **Conditional survival law for fractional-linear offspring.** Conditioned on surviving to
generation `n`, the excess `Z n - 1` of a Galton–Watson process with fractional-linear offspring
generating function on `[-1, 1]` has the exact geometric law of success probability
`(1 + α * ∑ k ∈ range n, m ^ k)⁻¹`. -/
theorem IsGaltonWatson.hasLaw_sub_one_cond_pos_of_fractionalLinear {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (h : IsGaltonWatson ν Z μ) {m α : ℝ}
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) (n : ℕ)
    (hpos : μ {ω | 0 < Z n ω} ≠ 0) :
    HasLaw (fun ω => Z n ω - 1)
      (geometricMeasure (Set.projIcc 0 1 zero_le_one (1 + α * ∑ k ∈ range n, m ^ k)⁻¹))
      (ProbabilityTheory.cond μ {ω | 0 < Z n ω}) := by
  set s : Set Ω := {ω | 0 < Z n ω}
  set D : ℝ := 1 + α * ∑ k ∈ range n, m ^ k
  have hnull : NullMeasurableSet s μ :=
    (h.hasLaw n).aemeasurable.nullMeasurableSet_preimage (s := Set.Ioi 0) .of_discrete
  have hae : AEMeasurable (fun ω => Z n ω - 1) (ProbabilityTheory.cond μ s) :=
    (Measurable.of_discrete (f := fun k : ℕ => k - 1)).comp_aemeasurable
      ((h.hasLaw n).aemeasurable.mono_ac cond_absolutelyContinuous)
  refine ⟨hae, Measure.ext_of_singleton fun k => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hae (measurableSet_singleton k),
    ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply₀' hnull]
  have hinter : (fun ω => Z n ω - 1) ⁻¹' {k} ∩ s = {ω | Z n ω = k + 1} := by
    ext ω; simp only [mem_inter_iff, Set.mem_preimage, mem_singleton_iff, s, mem_ofPred_eq]; omega
  rw [hinter, (h.hasLaw n).measure_eq (measurableSet_singleton (k + 1)),
    h.measure_pos, iterate_pgf_zero_of_fractionalLinear
      (fun t ht => hf t ⟨by linarith [ht.left], ht.right⟩), sub_sub_cancel,
    gwKernel_pow_apply_of_fractionalLinear hf]
  have hmn_ne : ENNReal.ofReal (m ^ n / D) ≠ 0 := by
    rwa [h.measure_pos, iterate_pgf_zero_of_fractionalLinear
      (fun t ht => hf t ⟨by linarith [ht.left], ht.right⟩), sub_sub_cancel] at hpos
  rw [add_apply, smul_apply, smul_apply, show {x : ℕ | x = k + 1} = {k + 1} from
      Set.ofPred_eq_eq_singleton, dirac_apply' 0 .of_discrete,
    indicator_of_notMem (by simp), smul_eq_mul, mul_zero, zero_add, smul_eq_mul,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (k + 1)),
    show (· + 1 : ℕ → ℕ) ⁻¹' {k + 1} = {k} by ext j; simp,
    ← mul_assoc, ENNReal.inv_mul_cancel hmn_ne ENNReal.ofReal_ne_top, one_mul]

/-- Closed-form probability-generating function of generation `n` of a Galton–Watson process with
geometric offspring law on `[-1, 1]`. -/
theorem IsGaltonWatson.pgf_geometric {p : unitInterval}
    (h : IsGaltonWatson (geometricMeasure p) Z μ) (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    pgf (Z n) μ s =
      1 - ((1 - (p : ℝ)) / p) ^ n * (1 - s) /
        (1 + ((1 - (p : ℝ)) / p) * (∑ k ∈ range n, ((1 - (p : ℝ)) / p) ^ k) * (1 - s)) := by
  rw [h.pgf_eq_iterate n hs, iterate_pgf_geometricMeasure p n hs]

/-- For the geometric offspring law with success probability `p`, of mean `m = (1 - p) / p`, the
probability of extinction by generation `n` is
`(1 + m + ⋯ + m ^ (n - 1)) / (1 + m + ⋯ + m ^ n)`. For `p = 0`, Mathlib's geometric law is the
point mass at `0` and the formula still holds with `m = 0`. -/
theorem IsGaltonWatson.measureReal_eq_zero_geometric {p : unitInterval}
    (h : IsGaltonWatson (geometricMeasure p) Z μ) (n : ℕ) :
    μ.real {ω | Z n ω = 0} =
      (∑ k ∈ range n, ((1 - (p : ℝ)) / p) ^ k) /
        ∑ k ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ k := by
  rw [h.measureReal_eq_zero, iterate_pgf_geometricMeasure_zero]

/-- For the geometric offspring law of mean `m = (1 - p) / p`, the probability of surviving to
generation `n` is `m ^ n / (1 + m + ⋯ + m ^ n)`. -/
theorem IsGaltonWatson.measureReal_pos_geometric {p : unitInterval}
    (h : IsGaltonWatson (geometricMeasure p) Z μ) (n : ℕ) :
    μ.real {ω | 0 < Z n ω} =
      ((1 - (p : ℝ)) / p) ^ n / ∑ k ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ k := by
  rw [h.measureReal_pos_of_fractionalLinear (m := (1 - (p : ℝ)) / p) (α := (1 - (p : ℝ)) / p)
    (fun t ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ⟨by linarith [ht.left], ht.right⟩)),
    one_add_mul_sum_range_pow]

/-- A Galton–Watson process with geometric offspring has zero survival probability at generation `n`
if and only if `n ≠ 0` and `p` is one of the degenerate endpoints `0` or `1`. -/
theorem IsGaltonWatson.measure_pos_eq_zero_geometric_iff {p : unitInterval}
    (h : IsGaltonWatson (geometricMeasure p) Z μ) {n : ℕ} :
    μ {ω | 0 < Z n ω} = 0 ↔ n ≠ 0 ∧ (p = 0 ∨ p = 1) := by
  rw [h.measure_pos_eq_zero_iff, offspringMean_geometricMeasure_eq_zero_iff]

/-- Exact positive-state probabilities `P(Z n = k + 1)` for a Galton–Watson process with geometric
offspring law of mean `m = (1 - p) / p`. -/
theorem IsGaltonWatson.measureReal_eq_succ_geometric {p : unitInterval}
    (h : IsGaltonWatson (geometricMeasure p) Z μ) (n k : ℕ) :
    μ.real {ω | Z n ω = k + 1} =
      ((1 - (p : ℝ)) / p) ^ n / (∑ i ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ i) ^ 2 *
        (((1 - (p : ℝ)) / p) * (∑ i ∈ range n, ((1 - (p : ℝ)) / p) ^ i) /
          ∑ i ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ i) ^ k := by
  rw [h.measureReal_eq_succ_of_fractionalLinear (m := (1 - (p : ℝ)) / p) (α := (1 - (p : ℝ)) / p)
    (fun _ ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ht)),
    one_add_mul_sum_range_pow]

/-- Away from the critical parameter `p = 1 / 2`, a Galton–Watson process with geometric offspring
has died out by generation `n` with probability `(m ^ n - 1) / (m ^ (n + 1) - 1)`, where
`m = (1 - p) / p`. -/
theorem IsGaltonWatson.measureReal_eq_zero_geometric_of_ne_half {p : unitInterval}
    (h : IsGaltonWatson (geometricMeasure p) Z μ) (hp : p ≠ unitInterval.half) (n : ℕ) :
    μ.real {ω | Z n ω = 0} =
      (((1 - (p : ℝ)) / p) ^ n - 1) / (((1 - (p : ℝ)) / p) ^ (n + 1) - 1) := by
  rw [h.measureReal_eq_zero, iterate_pgf_geometricMeasure_zero_of_ne_half hp]

/-- In the critical geometric case `p = 1 / 2`, a Galton–Watson process has died out by generation
`n` with probability `n / (n + 1)`. -/
theorem IsGaltonWatson.measureReal_eq_zero_geometric_half
    (h : IsGaltonWatson (geometricMeasure unitInterval.half) Z μ) (n : ℕ) :
    μ.real {ω | Z n ω = 0} = (n : ℝ) / ((n : ℝ) + 1) := by
  rw [h.measureReal_eq_zero, iterate_pgf_geometricMeasure_half_zero]

/-- In the critical geometric case `p = 1 / 2`, a Galton–Watson process survives to generation `n`
with probability `1 / (n + 1)`. -/
theorem IsGaltonWatson.measureReal_pos_geometric_half
    (h : IsGaltonWatson (geometricMeasure unitInterval.half) Z μ) (n : ℕ) :
    μ.real {ω | 0 < Z n ω} = 1 / ((n : ℝ) + 1) := by
  rw [h.measureReal_pos, iterate_pgf_geometricMeasure_half_zero]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp [hpos.ne']; ring

/-- In the critical geometric case `p = 1 / 2`, generation `n` takes the value `k + 1` with
probability `(1 / (n + 1) ^ 2) * (n / (n + 1)) ^ k`. -/
theorem IsGaltonWatson.measureReal_eq_succ_geometric_half
    (h : IsGaltonWatson (geometricMeasure unitInterval.half) Z μ) (n k : ℕ) :
    μ.real {ω | Z n ω = k + 1} =
      1 / ((n : ℝ) + 1) ^ 2 * ((n : ℝ) / ((n : ℝ) + 1)) ^ k := by
  rw [h.measureReal_eq_succ_geometric n k, geometricRatio_half]; simp

/-- A Galton–Watson process with geometric offspring of parameter `p ≠ 0` dies out with probability
`p / max p (1 - p)`. -/
theorem IsGaltonWatson.measureReal_exists_eq_zero_geometric {p : unitInterval}
    (h : IsGaltonWatson (geometricMeasure p) Z μ) (hp : p ≠ 0) :
    μ.real {ω | ∃ n, Z n ω = 0} = (p : ℝ) / max (p : ℝ) (1 - p) := by
  rw [h.measureReal_exists_eq_zero, extinctionProb_geometric hp]

/-- Conditioned on surviving to generation `n`, the excess `Z n - 1` of a Galton–Watson process
with geometric offspring of mean `m = (1 - p) / p` has exact geometric law of success probability
`(∑ k ∈ range (n + 1), m ^ k)⁻¹`. -/
theorem IsGaltonWatson.hasLaw_sub_one_cond_pos_geometric {p : unitInterval}
    (h : IsGaltonWatson (geometricMeasure p) Z μ) (n : ℕ) (hpos : μ {ω | 0 < Z n ω} ≠ 0) :
    HasLaw (fun ω => Z n ω - 1)
      (geometricMeasure (Set.projIcc 0 1 zero_le_one
        (∑ k ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ k)⁻¹))
      (ProbabilityTheory.cond μ {ω | 0 < Z n ω}) := by
  simpa only [one_add_mul_sum_range_pow] using
    h.hasLaw_sub_one_cond_pos_of_fractionalLinear (m := (1 - (p : ℝ)) / p)
      (α := (1 - (p : ℝ)) / p) (fun _ ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ht))
      n hpos

/-- In the critical geometric case `p = 1 / 2`, conditioned on surviving to generation `n`, the
excess `Z n - 1` has the exact geometric law of success probability `(n + 1)⁻¹`. -/
theorem IsGaltonWatson.hasLaw_sub_one_cond_pos_geometric_half
    (h : IsGaltonWatson (geometricMeasure unitInterval.half) Z μ) (n : ℕ) :
    HasLaw (fun ω => Z n ω - 1)
      (geometricMeasure (Set.projIcc 0 1 zero_le_one ((n : ℝ) + 1)⁻¹))
      (ProbabilityTheory.cond μ {ω | 0 < Z n ω}) := by
  have hpos : μ {ω | 0 < Z n ω} ≠ 0 := by
    rw [ne_eq, h.measure_pos_eq_zero_geometric_iff]
    rintro ⟨_, h0 | h1⟩
    · exact unitInterval.half_ne_zero h0
    · have := congrArg (fun x : unitInterval => (x : ℝ)) h1
      change (unitInterval.half : ℝ) = 1 at this
      rw [unitInterval.coe_half] at this; norm_num at this
  have hlaw := h.hasLaw_sub_one_cond_pos_geometric n hpos
  rw [geometricRatio_half] at hlaw
  simpa using hlaw

/-- In the critical geometric case `p = 1 / 2`, conditioned on surviving to generation `n`, the
generation size exceeds `k` with exact geometric tail probability `(n / (n + 1)) ^ k`. -/
theorem IsGaltonWatson.cond_measureReal_gt_geometric_half
    (h : IsGaltonWatson (geometricMeasure unitInterval.half) Z μ) (n k : ℕ) :
    (ProbabilityTheory.cond μ {ω | 0 < Z n ω}).real {ω | k < Z n ω} =
      ((n : ℝ) / ((n : ℝ) + 1)) ^ k := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := lt_of_lt_of_le zero_lt_one hn1
  have hset : {ω | k < Z n ω} = {ω | k ≤ Z n ω - 1} ∩ {ω | 0 < Z n ω} := by
    ext ω; simp only [mem_ofPred_eq, mem_inter_iff]; omega
  have hnull : NullMeasurableSet {ω | 0 < Z n ω} μ :=
    (h.hasLaw n).aemeasurable.nullMeasurableSet_preimage (s := Set.Ioi 0) .of_discrete
  have heq : (ProbabilityTheory.cond μ {ω | 0 < Z n ω}) {ω | k < Z n ω} =
      (ProbabilityTheory.cond μ {ω | 0 < Z n ω}) {ω | k ≤ Z n ω - 1} := by
    rw [hset, ProbabilityTheory.cond, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.restrict_apply₀' hnull, Measure.restrict_apply₀' hnull,
      Set.inter_assoc, Set.inter_self]
  rw [measureReal_def, heq, ← measureReal_def,
    (h.hasLaw_sub_one_cond_pos_geometric_half n).measureReal_eq (p := fun j => k ≤ j) .of_discrete,
    geometricMeasure_real_Ici (projIcc_inv_ne_zero hn1), coe_projIcc_inv hn1]
  congr 1; field_simp [hn1_pos.ne']; ring

end Process

/-! ### Worked values and hypothesis-sharpness checks -/

/-- Check at `p = 1 / 3` (`m = 2`): `f 0 = 1 / 3`, `f (f 0) = 3 / 7`, and
`extinctionProb = 1 / 2`. -/
example :
    let p : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    (pgf id (geometricMeasure p))^[1] 0 = 1 / 3 ∧
      (pgf id (geometricMeasure p))^[2] 0 = 3 / 7 ∧
      (geometricMeasure p).extinctionProb = 1 / 2 := by
  intro p
  have hp0 : p ≠ 0 := fun h => by have := congrArg Subtype.val h; norm_num [p] at this
  have hm : (1 - (p : ℝ)) / (p : ℝ) = 2 := by norm_num [p]
  refine ⟨?_, ?_, ?_⟩
  · rw [iterate_pgf_geometricMeasure_zero, hm]; norm_num [Finset.sum_range_succ]
  · rw [iterate_pgf_geometricMeasure_zero, hm]; norm_num [Finset.sum_range_succ]
  · rw [extinctionProb_geometric hp0]; norm_num [p]

/-- Sharpness of `hp : p ≠ 0` in `extinctionProb_geometric`: at `p = 0`, Mathlib sets
`geometricMeasure 0 = dirac 0` (so extinction probability is `1`), while `0 / max 0 (1 - 0) = 0`. -/
example :
    (geometricMeasure 0).extinctionProb ≠ (0 : ℝ) / max (0 : ℝ) (1 - 0) := by
  norm_num [extinctionProb_geometric_zero]

/-- Sharpness of `h : m ≠ 1 ∨ α ≠ 0` in `extinctionProb_of_fractionalLinear`: `dirac 1` has
fractional-linear PGF with `m = 1, α = 0`, yet its extinction probability is `0 ≠ 1`. -/
example :
    (∀ t ∈ Icc (0 : ℝ) 1,
        pgf id (dirac 1 : Measure ℕ) t = 1 - 1 * (1 - t) / (1 + 0 * (1 - t))) ∧
      (dirac 1 : Measure ℕ).extinctionProb ≠ 1 - max 0 ((1 : ℝ) - 1) / 0 := by
  refine ⟨fun t _ => by simp, ?_⟩
  norm_num [extinctionProb_dirac_one]

/-- Sharpness of `hp : p ≠ unitInterval.half` in `iterate_pgf_geometricMeasure_zero_of_ne_half`:
at `p = 1 / 2` and `n = 1`, `f 0 = 1 / 2`, whereas `(1 ^ 1 - 1) / (1 ^ 2 - 1) = 0`. -/
example :
    (pgf id (geometricMeasure unitInterval.half))^[1] 0 ≠
      (((1 - (unitInterval.half : ℝ)) / unitInterval.half) ^ 1 - 1) /
        (((1 - (unitInterval.half : ℝ)) / unitInterval.half) ^ 2 - 1) := by
  rw [iterate_pgf_geometricMeasure_half_zero, unitInterval.coe_half]
  norm_num

/-- Sharpness of `hD` in `iterate_eq_one_sub_of_fractionalLinear`: for `m = 1, α = -1, s = 0` and
`n = 2`, the denominator at `k = 1` vanishes, giving `f^[2] 0 = 1 ≠ 2`. -/
example :
    let f : ℝ → ℝ := fun t => 1 - 1 * (1 - t) / (1 + (-1) * (1 - t))
    f^[2] 0 ≠ 1 - (1 : ℝ) ^ 2 * (1 - 0) /
      (1 + (-1) * (∑ k ∈ range 2, (1 : ℝ) ^ k) * (1 - 0)) := by
  intro f
  norm_num [f, Function.iterate_succ_apply', Finset.sum_range_succ]

/-- Sharpness of `hpos` in `IsGaltonWatson.hasLaw_sub_one_cond_pos_geometric`: at `p = 1` and
`n = 1`, the survival event has measure `0`, so the conditioned measure is `0` and cannot carry a
geometric probability law. -/
example :
    let μ := markovChainLaw (dirac 1) (geometricMeasure 1).gwKernel
    ¬ HasLaw (fun x : ℕ → ℕ => x 1 - 1)
        (geometricMeasure (Set.projIcc 0 1 zero_le_one
          (∑ k ∈ range 2, ((1 - ((1 : unitInterval) : ℝ)) / (1 : unitInterval)) ^ k)⁻¹))
        (ProbabilityTheory.cond μ {x | 0 < x 1}) := by
  intro μ hlaw
  have hzero : μ {x | 0 < x 1} = 0 :=
    (isGaltonWatson_coord (ν := geometricMeasure 1)).measure_pos_eq_zero_geometric_iff.mpr
      ⟨one_ne_zero, Or.inr rfl⟩
  have hprob := hlaw.isProbabilityMeasure
  rw [ProbabilityTheory.cond_eq_zero_of_meas_eq_zero hzero] at hprob
  exact absurd hprob.measure_univ (by simp)

end MeasureTheory.Measure
