/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Geometric
public import TauCeti.Probability.GaltonWatson.Extinction
public import TauCeti.MeasureTheory.Measure.AtomMixture
public import TauCeti.Probability.Distributions.Geometric.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Algebra.Order.Ring.GeomSum
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.ConditionalProbability
import TauCeti.Topology.UnitInterval.Basic
import TauCeti.Topology.UnitInterval.Half

/-!
# The geometric and fractional-linear Galton–Watson processes

For an offspring law `ν` whose generating function `f = pgf id ν` has the fractional-linear form
`f s = 1 - m (1 - s) / (1 + α (1 - s))`, every iterate `f^[n]` remains fractional-linear:

  `f^[n] s = 1 - m ^ n (1 - s) / (1 + α Sₙ (1 - s))`,  `Sₙ = 1 + m + ⋯ + m ^ (n - 1)`.

The geometric offspring law `geometricMeasure p` on `ℕ` (failures before the first success, of mean
`m = (1 - p) / p` and generating function `f s = (1 + m (1 - s))⁻¹` on `[-1, 1]`) is the case
`α = m`. For `p ≠ 0`, the same function is `p / (1 - (1 - p) s)`.
Here `1 + m Sₙ = Sₙ₊₁`, so the probability of extinction by
generation `n` is `P(Z n = 0) = Sₙ / Sₙ₊₁` for every `p ∈ [0, 1]` (including `p = 0`, where
`geometricMeasure 0 = dirac 0` and `(1 - 0) / 0 = 0`), the survival probability is
`P(Z n > 0) = m ^ n / Sₙ₊₁`, and for `p ≠ 0` the extinction probability is
`p / max p (1 - p)` (`1` for `p ≥ 1 / 2`, and `p / (1 - p) = 1 / m` for `0 < p < 1 / 2`).

Inverting the generating function of generation `n` identifies `((ν.gwKernel ^ n) 1)` as a
zero-modified shifted geometric law: conditioned on survival `{0 < Z n}`, the excess `Z n - 1` has
exact geometric law of success probability `(1 + α Sₙ)⁻¹` (so `Sₙ₊₁⁻¹` for geometric offspring,
and `(n + 1)⁻¹` in the critical case `p = 1 / 2`).

## Main results

* `TauCeti.iterate_eq_one_sub_of_fractionalLinear`: `n`-th iterate of a
  fractional-linear map fixing `1` over an arbitrary field.
* `TauCeti.Probability.iterate_pgf_of_fractionalLinear`,
  `TauCeti.Probability.iterate_pgf_zero_of_fractionalLinear`: `n`-th iterate of a fractional-linear
  offspring generating function on `[-1, 1]` and at `0`.
* `TauCeti.Probability.pgf_geometricMeasure_eq_one_sub`,
  `TauCeti.Probability.pgf_geometricMeasure_eq_inv`,
  `TauCeti.Probability.iterate_pgf_geometricMeasure`,
  `TauCeti.Probability.iterate_pgf_zero_geometricMeasure`: closed-form generating function and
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

* `MeasureTheory.Measure.IsGaltonWatson.cond_measureReal_gt_of_fractionalLinear`:
  conditional tail probability for a fractional-linear generating function, specialized in
  `cond_measureReal_gt_geometric` and `cond_measureReal_gt_geometric_half`.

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

/-- Evaluating the fractional-linear identity at one gives normalization. -/
private theorem prob_of_pgf_eq_fractionalLinear {ν : Measure ℕ} {m α : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) :
    IsProbabilityMeasure ν := by
  apply isProbabilityMeasure_iff_real.mpr
  simpa only [pgf_one, sub_self, mul_zero, zero_div, sub_zero] using hf 1 ⟨zero_le_one, le_rfl⟩

/-- Monotonicity and convexity of a probability-generating function on `[0, 1]` force `0 ≤ m` and
`0 ≤ m * α` whenever `pgf id ν` is fractional-linear with parameters `m, α` on `[0, 1]`. -/
private theorem nonneg_of_pgf_eq_fractionalLinear {ν : Measure ℕ}
    {m α : ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) :
    0 ≤ m ∧ 0 ≤ m * α := by
  have := prob_of_pgf_eq_fractionalLinear hf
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

/-- The PGF determines its fractional-linear extension to the entire closed unit interval
around zero by analytic uniqueness in the interior and continuity at the endpoints. -/
private theorem pgf_eq_fractionalLinear_of_mem_Icc {ν : Measure ℕ} {m α : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) :
    EqOn (pgf id ν) (fun t ↦ 1 - m * (1 - t) / (1 + α * (1 - t))) (Icc (-1 : ℝ) 1) := by
  have := prob_of_pgf_eq_fractionalLinear hf
  obtain ⟨hm, hmα⟩ := nonneg_of_pgf_eq_fractionalLinear hf
  have ha : AnalyticOnNhd ℝ (fun t ↦ 1 - m * (1 - t) / (1 + α * (1 - t)))
      (Icc (-1 : ℝ) 1) := by
    rcases hm.eq_or_lt with rfl | hm
    · simpa using (analyticOnNhd_const (𝕜 := ℝ) (v := (1 : ℝ)) (s := Icc (-1 : ℝ) 1))
    have hα := nonneg_of_mul_nonneg_right hmα hm
    refine analyticOnNhd_const.sub ((analyticOnNhd_const.mul
      (analyticOnNhd_const.sub analyticOnNhd_id)).div
      (analyticOnNhd_const.add (analyticOnNhd_const.mul
        (analyticOnNhd_const.sub analyticOnNhd_id))) ?_)
    exact fun t ht ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg hα (sub_nonneg.mpr ht.2)))
  have hi := (analyticOnNhd_pgf ν).eqOn_of_preconnected_of_eventuallyEq
    (ha.mono Ioo_subset_Icc_self) isPreconnected_Ioo
    (show (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 by constructor <;> norm_num)
    (Filter.eventuallyEq_of_mem (Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)) fun x hx ↦ hf x hx)
  exact hi.of_subset_closure (continuousOn_pgf ν) ha.continuousOn Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)])

/-- If the generating function of a probability measure `ν` on `ℕ` has the fractional-linear form
`1 - m * (1 - t) / (1 + α * (1 - t))` on `[0, 1]`, then its `n`-th iterate on `[-1, 1]` is
`1 - m ^ n * (1 - s) / (1 + α * (∑ k ∈ range n, m ^ k) * (1 - s))`. -/
theorem iterate_pgf_of_fractionalLinear {ν : Measure ℕ} {m α : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t)))
    (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    (pgf id ν)^[n] s = 1 - m ^ n * (1 - s) / (1 + α * (∑ k ∈ range n, m ^ k) * (1 - s)) := by
  have := prob_of_pgf_eq_fractionalLinear hf
  have hmaps : MapsTo (pgf id ν) (Icc (-1 : ℝ) 1) (Icc (-1 : ℝ) 1) := fun t ht =>
    abs_le.mp <| by simpa only [probReal_univ] using abs_pgf_le (μ := ν) id (abs_le.mpr ht)
  have hfS := pgf_eq_fractionalLinear_of_mem_Icc hf
  obtain ⟨hm, hmα⟩ := nonneg_of_pgf_eq_fractionalLinear hf
  rcases hm.eq_or_lt with rfl | hm_pos
  · cases n with
    | zero => simp
    | succ n =>
      rw [Function.iterate_succ_apply', hfS (hmaps.iterate n (abs_le.mp hs))]
      simp
  · have hα : 0 ≤ α := nonneg_of_mul_nonneg_right hmα hm_pos
    refine iterate_eq_one_sub_of_fractionalLinear hmaps (fun _ ht ↦ hfS ht) n
      (abs_le.mp hs) fun k _ => ne_of_gt ?_
    have hsum : 0 ≤ ∑ i ∈ range k, m ^ i := Finset.sum_nonneg fun i _ => pow_nonneg hm i
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (mul_nonneg hα hsum) (sub_nonneg.mpr (abs_le.mp hs).2))

/-- If the generating function of a probability measure `ν` on `ℕ` has the fractional-linear form
`1 - m * (1 - t) / (1 + α * (1 - t))` on `[0, 1]`, then its `n`-th iterate at `0` is
`1 - m ^ n / (1 + α * ∑ k ∈ range n, m ^ k)`. -/
theorem iterate_pgf_zero_of_fractionalLinear {ν : Measure ℕ} {m α : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) (n : ℕ) :
    (pgf id ν)^[n] 0 = 1 - m ^ n / (1 + α * ∑ k ∈ range n, m ^ k) := by
  simpa using iterate_pgf_of_fractionalLinear hf n (by norm_num : |(0 : ℝ)| ≤ 1)

/-! ### Generating function and iterates of the geometric offspring law -/

/-- The ratio `(1 - p) / p` is nonnegative for every `p` in `[0, 1]`. -/
private theorem geometricRatio_nonneg (p : unitInterval) : 0 ≤ (1 - (p : ℝ)) / p :=
  div_nonneg (sub_nonneg.mpr (unitInterval.le_one p)) (unitInterval.nonneg p)

/-- The mean `(1 - p) / p` of `geometricMeasure unitInterval.half` equals `1`. -/
private theorem geometricRatio_half :
    (1 - (unitInterval.half : ℝ)) / (unitInterval.half : ℝ) = 1 := by
  rw [unitInterval.coe_half]; norm_num

/-- Closed-form `n`-th iterate of the probability-generating function of `geometricMeasure p` on
`[-1, 1]`, for every `p` in the unit interval. -/
theorem iterate_pgf_geometricMeasure (p : unitInterval) (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    (pgf id (geometricMeasure p))^[n] s =
      1 - ((1 - (p : ℝ)) / p) ^ n * (1 - s) /
        (1 + ((1 - (p : ℝ)) / p) * (∑ k ∈ range n, ((1 - (p : ℝ)) / p) ^ k) * (1 - s)) :=
  iterate_pgf_of_fractionalLinear
    (fun _ ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)) n hs

/-- For the geometric offspring law of mean `m = (1 - p) / p`, the `n`-th iterate of its generating
function at `0` is `(1 + m + ⋯ + m ^ (n - 1)) / (1 + m + ⋯ + m ^ n)`, for every `p` in the unit
interval (including `p = 0`, where `geometricMeasure 0 = dirac 0` and `m = 0`). -/
theorem iterate_pgf_zero_geometricMeasure (p : unitInterval) (n : ℕ) :
    (pgf id (geometricMeasure p))^[n] 0 =
      (∑ k ∈ range n, ((1 - (p : ℝ)) / p) ^ k) /
        ∑ k ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ k := by
  set m : ℝ := (1 - (p : ℝ)) / p
  have hden : 0 < ∑ k ∈ range (n + 1), m ^ k :=
    geom_sum_pos (geometricRatio_nonneg p) n.succ_ne_zero
  rw [iterate_pgf_zero_of_fractionalLinear (m := m) (α := m)
    (fun t ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ⟨by linarith [ht.left], ht.right⟩)),
    add_comm 1, ← geom_sum_succ, one_sub_div hden.ne', Finset.sum_range_succ,
    add_sub_cancel_right]

/-- In the critical geometric case `p = 1 / 2` (mean `1`), the `n`-th iterate of the generating
function on `[-1, 1]` is `1 - (1 - s) / (1 + n * (1 - s))`. -/
theorem iterate_pgf_geometricMeasure_half (n : ℕ) {s : ℝ} (hs : |s| ≤ 1) :
    (pgf id (geometricMeasure unitInterval.half))^[n] s =
      1 - (1 - s) / (1 + (n : ℝ) * (1 - s)) := by
  rw [iterate_pgf_geometricMeasure unitInterval.half n hs, geometricRatio_half]
  simp

/-- In the critical geometric case `p = 1 / 2`, the `n`-th iterate of the generating function at
`0` is `n / (n + 1)`. -/
theorem iterate_pgf_zero_geometricMeasure_half (n : ℕ) :
    (pgf id (geometricMeasure unitInterval.half))^[n] 0 = (n : ℝ) / ((n : ℝ) + 1) := by
  rw [iterate_pgf_zero_geometricMeasure, geometricRatio_half]
  simp

/-- Away from the critical parameter `p = 1 / 2`, the `n`-th iterate of the geometric generating
function at `0` simplifies to `(m ^ n - 1) / (m ^ (n + 1) - 1)` with `m = (1 - p) / p`. -/
theorem iterate_pgf_zero_geometricMeasure_of_ne_half {p : unitInterval}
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
  rw [iterate_pgf_zero_geometricMeasure, geom_sum_eq hm1, geom_sum_eq hm1]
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
      refine Set.Icc.coe_eq_one.mp ?_
      exact le_antisymm (unitInterval.le_one p) (by linarith)
  · rintro (rfl | rfl) <;> norm_num

/-- Any fixed point of a fractional-linear generating function satisfies
`s = 1` or `1 + α * (1 - s) = m`. -/
private theorem eq_one_or_of_pgf_fractionalLinear_eq_self {ν : Measure ℕ}
    {m α s : ℝ} (hf : pgf id ν s = 1 - m * (1 - s) / (1 + α * (1 - s)))
    (hfs : pgf id ν s = s) : s = 1 ∨ 1 + α * (1 - s) = m := by
  rw [hf] at hfs
  by_cases hd : 1 + α * (1 - s) = 0
  · left
    rw [hd, div_zero, sub_zero] at hfs
    exact hfs.symm
  have hmul : (1 - s) * (1 + α * (1 - s) - m) = 0 := by
    have : m * (1 - s) / (1 + α * (1 - s)) = 1 - s := by linarith
    rw [div_eq_iff hd] at this
    linarith
  exact (mul_eq_zero.mp hmul).imp (fun h1 => by linarith) (fun h2 => by linarith)

/-- Supercritical case `1 < m` of `extinctionProb_of_fractionalLinear`. -/
private theorem extinctionProb_of_fractionalLinear_of_one_lt {ν : Measure ℕ}
    [IsProbabilityMeasure ν] {m α : ℝ} (hm1 : 1 < m)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) :
    ν.extinctionProb = 1 - (m - 1) / α := by
  have hα := nonneg_of_mul_nonneg_right (nonneg_of_pgf_eq_fractionalLinear hf).2
    (zero_lt_one.trans hm1)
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
  rcases eq_one_or_of_pgf_fractionalLinear_eq_self (hf _ ⟨hs0, hs1⟩) hfs with rfl | h2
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
          rcases eq_one_or_of_pgf_fractionalLinear_eq_self (hf _ ⟨hs0, hs1⟩) hfs with rfl | h2
          · exact le_rfl
          · by_contra! hlt; rcases hstrict with hmlt | hαpos <;> nlinarith⟩
      rw [hq, max_eq_left (by linarith)]; simp
    · push Not at hm1
      rw [extinctionProb_of_fractionalLinear_of_one_lt hm1 hf, max_eq_right (by linarith)]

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


/-- For positive survival probability the denominator is at least one. This also handles
generation zero when the parameter multiplying the numerator vanishes. -/
private theorem one_le_denom_of_pow_ne_zero {ν : Measure ℕ} {m α : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t)))
    {n : ℕ} (hne : m ^ n ≠ 0) : 1 ≤ 1 + α * ∑ i ∈ range n, m ^ i := by
  rcases n with _ | n
  · simp
  obtain ⟨hm, hmα⟩ := nonneg_of_pgf_eq_fractionalLinear hf
  have hm0 : 0 < m := hm.lt_of_ne (by rintro rfl; simp at hne)
  exact le_add_of_nonneg_right (mul_nonneg (nonneg_of_mul_nonneg_right hmα hm0)
    (Finset.sum_nonneg fun _ _ => pow_nonneg hm _))

/-- Generating function of the atom mixture of a unit-shifted geometric law and zero. -/
private theorem pgf_zeroModifiedGeometric (w : unitInterval) {D : ℝ}
    (hD : 1 ≤ D) {s : ℝ} (hs : |s| ≤ 1) :
    pgf id (((geometricMeasure (Set.projIcc 0 1 zero_le_one D⁻¹)).map (· + 1)).atomMixture 0 w) s =
      1 - (1 - (w : ℝ)) * D * (1 - s) / (1 + (D - 1) * (1 - s)) := by
  set r : unitInterval := Set.projIcc 0 1 zero_le_one D⁻¹
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  have hpgf_shift : ∫ k : ℕ, s ^ k ∂((geometricMeasure r).map (· + 1)) =
      s / (1 + (D - 1) * (1 - s)) := by
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp_rw [pow_succ']
    rw [integral_const_mul, show (∫ a : ℕ, s ^ a ∂geometricMeasure r) =
      pgf id (geometricMeasure r) s by simp only [pgf_def, id_eq],
      pgf_geometricMeasure_eq_inv r hs, unitInterval.coe_projIcc_inv hD,
      show (1 - D⁻¹) / D⁻¹ = D - 1 by field_simp [hDpos.ne'], div_eq_mul_inv]
  have hshift : Integrable (fun k : ℕ => s ^ k) ((geometricMeasure r).map (· + 1)) :=
    integrable_pow_of_abs_le_one aemeasurable_id hs
  rw [pgf_def]
  simp only [id_eq]
  rw [integral_atomMixture _ _ _ _ hshift, pow_zero, hpgf_shift, smul_eq_mul, smul_eq_mul]
  have hden : 0 < 1 + (D - 1) * (1 - s) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sub_nonneg.mpr hD) (sub_nonneg.mpr (abs_le.mp hs).2))
  field_simp
  ring

/-- **Exact `n`-th generation law for fractional-linear offspring.** If `pgf id ν` equals
`1 - m * (1 - t) / (1 + α * (1 - t))` on `[0, 1]`, then the law `(ν.gwKernel ^ n) 1` of generation
`n` is a zero-modified shifted geometric distribution: mass `1 - m ^ n / D` at `0`, and mass
`m ^ n / D` on the shifted geometric law `(geometricMeasure (projIcc 0 1 _ D⁻¹)).map (· + 1)`,
where `D = 1 + α * ∑ k ∈ range n, m ^ k`. -/
theorem gwKernel_pow_apply_of_fractionalLinear {ν : Measure ℕ} {m α : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) (n : ℕ) :
    (ν.gwKernel ^ n) 1 =
      ((geometricMeasure (Set.projIcc 0 1 zero_le_one
        (1 + α * ∑ k ∈ range n, m ^ k)⁻¹)).map (· + 1)).atomMixture 0
        (Set.projIcc 0 1 zero_le_one ((pgf id ν)^[n] 0)) := by
  have := prob_of_pgf_eq_fractionalLinear hf
  rw [Set.projIcc_of_mem zero_le_one (iterate_pgf_zero_mem_Icc ν n)]
  by_cases hmn : m ^ n = 0
  · have hw : (pgf id ν)^[n] 0 = 1 := by
      rw [iterate_pgf_zero_of_fractionalLinear hf, hmn, zero_div, sub_zero]
    rw [show (⟨_, iterate_pgf_zero_mem_Icc ν n⟩ : unitInterval) = 1 from Set.Icc.coe_eq_one.mp hw,
      atomMixture_one]
    apply Measure.eq_dirac_of_measure_singleton_eq_one
    rw [← ofReal_measureReal, gwKernel_pow_apply_real_singleton_zero, pow_one, hw,
      ENNReal.ofReal_one]
  have hD := one_le_denom_of_pow_ne_zero hf hmn
  refine measure_eq_of_pgf_eqOn fun s hs => ?_
  have hs' : |s| ≤ 1 := abs_le.mpr ⟨hs.left.le, hs.right.le⟩
  rw [pgf_gwKernel_pow_apply n 1 hs', pow_one, iterate_pgf_of_fractionalLinear hf n hs',
    pgf_zeroModifiedGeometric _ hD hs']
  simp only [iterate_pgf_zero_of_fractionalLinear hf, sub_sub_cancel,
    div_mul_cancel₀ _ (zero_lt_one.trans_le hD).ne', add_sub_cancel_left]

/-- **Exact `n`-th generation law for geometric offspring.** Generation `n` of a Galton–Watson
process with geometric offspring law of mean `m = (1 - p) / p` has mass `Sₙ / Sₙ₊₁` at `0` and
mass `m ^ n / Sₙ₊₁` on the shifted geometric law of success probability `Sₙ₊₁⁻¹`, where
`Sⱼ = ∑ k ∈ range j, m ^ k`. -/
theorem gwKernel_pow_apply_geometricMeasure (p : unitInterval) (n : ℕ) :
    ((geometricMeasure p).gwKernel ^ n) 1 =
      ((geometricMeasure (Set.projIcc 0 1 zero_le_one
        (∑ k ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ k)⁻¹)).map (· + 1)).atomMixture 0
        (Set.projIcc 0 1 zero_le_one ((∑ k ∈ range n, ((1 - (p : ℝ)) / p) ^ k) /
          ∑ k ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ k)) := by
  rw [gwKernel_pow_apply_of_fractionalLinear (m := (1 - (p : ℝ)) / p) (α := (1 - (p : ℝ)) / p)
    (fun _ ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)),
    add_comm 1, ← geom_sum_succ, iterate_pgf_zero_geometricMeasure]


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
generating function on `[0, 1]`. -/
theorem IsGaltonWatson.measureReal_eq_succ_of_fractionalLinear {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (h : IsGaltonWatson ν Z μ) {m α : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) (n k : ℕ) :
    μ.real {ω | Z n ω = k + 1} =
      m ^ n / (1 + α * ∑ i ∈ range n, m ^ i) ^ 2 *
        (α * (∑ i ∈ range n, m ^ i) / (1 + α * ∑ i ∈ range n, m ^ i)) ^ k := by
  rw [(h.hasLaw n).measureReal_eq (measurableSet_singleton (k + 1)),
    gwKernel_pow_apply_of_fractionalLinear hf, show {j : ℕ | j = k + 1} = {k + 1} from
      Set.ofPred_eq_eq_singleton, atomMixture_real_singleton_of_ne _ (Nat.succ_ne_zero k).symm,
    Set.projIcc_of_mem zero_le_one (iterate_pgf_zero_mem_Icc ν n)]
  simp only [iterate_pgf_zero_of_fractionalLinear hf, sub_sub_cancel]
  by_cases hmn : m ^ n = 0
  · simp [hmn]
  set D : ℝ := 1 + α * ∑ i ∈ range n, m ^ i
  have hD : 1 ≤ D := one_le_denom_of_pow_ne_zero hf hmn
  have hDpos := zero_lt_one.trans_le hD
  have hpre : (· + 1 : ℕ → ℕ) ⁻¹' {k + 1} = {k} := by ext j; simp
  rw [map_measureReal_apply (measurable_of_countable _) .of_discrete, hpre,
    geometricMeasure_real_singleton (projIcc_eq_zero.not.mpr
      (not_le.mpr (inv_pos.mpr hDpos))), unitInterval.coe_projIcc_inv hD,
    show 1 - D⁻¹ = α * (∑ i ∈ range n, m ^ i) / D by
      rw [show α * (∑ i ∈ range n, m ^ i) = D - 1 by simp [D]]
      field_simp]
  ring_nf

/-- **Conditional survival law for fractional-linear offspring.** Conditioned on surviving to
generation `n`, the excess `Z n - 1` of a Galton–Watson process with fractional-linear offspring
generating function on `[0, 1]` has the exact geometric law of success probability
`(1 + α * ∑ k ∈ range n, m ^ k)⁻¹`. -/
theorem IsGaltonWatson.hasLaw_sub_one_cond_pos_of_fractionalLinear {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (h : IsGaltonWatson ν Z μ) {m α : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t))) (n : ℕ)
    (hpos : μ {ω | 0 < Z n ω} ≠ 0) :
    HasLaw (fun ω => Z n ω - 1)
      (geometricMeasure (Set.projIcc 0 1 zero_le_one (1 + α * ∑ k ∈ range n, m ^ k)⁻¹))
      (ProbabilityTheory.cond μ {ω | 0 < Z n ω}) := by
  set s : Set Ω := {ω | 0 < Z n ω}
  have hnull : NullMeasurableSet s μ :=
    (h.hasLaw n).aemeasurable.nullMeasurableSet_preimage (s := Set.Ioi 0) .of_discrete
  have hae : AEMeasurable (fun ω => Z n ω - 1) (ProbabilityTheory.cond μ s) :=
    (Measurable.of_discrete (f := fun k : ℕ => k - 1)).comp_aemeasurable
      ((h.hasLaw n).aemeasurable.mono_ac cond_absolutelyContinuous)
  refine ⟨hae, Measure.ext_of_singleton fun k => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hae (measurableSet_singleton k),
    ProbabilityTheory.cond_apply₀ hnull]
  have hinter : s ∩ (fun ω => Z n ω - 1) ⁻¹' {k} = {ω | Z n ω = k + 1} := by
    ext ω
    simp only [mem_inter_iff, Set.mem_preimage, mem_singleton_iff, s, mem_ofPred_eq]
    omega
  have := h.isProbabilityMeasure
  rw [hinter, (h.hasLaw n).measure_eq (measurableSet_singleton (k + 1)),
    gwKernel_pow_apply_of_fractionalLinear hf, show {j : ℕ | j = k + 1} = {k + 1} from
      Set.ofPred_eq_eq_singleton, atomMixture_singleton_of_ne _ (Nat.succ_ne_zero k).symm,
    Set.projIcc_of_mem zero_le_one (iterate_pgf_zero_mem_Icc ν n),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton (k + 1)),
    show (· + 1 : ℕ → ℕ) ⁻¹' {k + 1} = {k} by ext j; simp]
  simp only [← h.measure_pos n, ← mul_assoc, ENNReal.inv_mul_cancel hpos (measure_ne_top _ _),
    one_mul, s]

/-- Conditional on survival, the tail beyond `k` is the `k`-th power of the failure probability
of the shifted geometric law. This includes generation zero. -/
theorem IsGaltonWatson.cond_measureReal_gt_of_fractionalLinear {ν : Measure ℕ}
    [IsProbabilityMeasure ν] (h : IsGaltonWatson ν Z μ) {m α : ℝ}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, pgf id ν t = 1 - m * (1 - t) / (1 + α * (1 - t)))
    (n k : ℕ) (hpos : μ {ω | 0 < Z n ω} ≠ 0) :
    (ProbabilityTheory.cond μ {ω | 0 < Z n ω}).real {ω | k < Z n ω} =
      (α * (∑ i ∈ range n, m ^ i) / (1 + α * ∑ i ∈ range n, m ^ i)) ^ k := by
  have hmn : m ^ n ≠ 0 := by
    intro hz
    apply hpos
    rw [h.measure_pos, iterate_pgf_zero_of_fractionalLinear hf, hz]
    simp
  set D : ℝ := 1 + α * ∑ i ∈ range n, m ^ i
  have hD : 1 ≤ D := one_le_denom_of_pow_ne_zero hf hmn
  have hDpos := zero_lt_one.trans_le hD
  have hnull : NullMeasurableSet {ω | 0 < Z n ω} μ :=
    (h.hasLaw n).aemeasurable.nullMeasurableSet_preimage (s := Set.Ioi 0) .of_discrete
  have heq : (ProbabilityTheory.cond μ {ω | 0 < Z n ω}) {ω | k < Z n ω} =
      (ProbabilityTheory.cond μ {ω | 0 < Z n ω}) {ω | k ≤ Z n ω - 1} := by
    rw [ProbabilityTheory.cond_apply₀ hnull, ProbabilityTheory.cond_apply₀ hnull]
    congr 2
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq]
    omega
  rw [measureReal_def, heq, ← measureReal_def,
    (h.hasLaw_sub_one_cond_pos_of_fractionalLinear hf n hpos).measureReal_eq
      (p := fun j => k ≤ j) .of_discrete,
    geometricMeasure_real_Ici (projIcc_eq_zero.not.mpr (not_le.mpr (inv_pos.mpr hDpos))),
    unitInterval.coe_projIcc_inv hD]
  congr 1
  rw [show α * (∑ i ∈ range n, m ^ i) = D - 1 by simp [D]]
  field_simp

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
  rw [h.measureReal_eq_zero, iterate_pgf_zero_geometricMeasure]

/-- For the geometric offspring law of mean `m = (1 - p) / p`, the probability of surviving to
generation `n` is `m ^ n / (1 + m + ⋯ + m ^ n)`. -/
theorem IsGaltonWatson.measureReal_pos_geometric {p : unitInterval}
    (h : IsGaltonWatson (geometricMeasure p) Z μ) (n : ℕ) :
    μ.real {ω | 0 < Z n ω} =
      ((1 - (p : ℝ)) / p) ^ n / ∑ k ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ k := by
  rw [h.measureReal_pos_of_fractionalLinear (m := (1 - (p : ℝ)) / p) (α := (1 - (p : ℝ)) / p)
    (fun t ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ⟨by linarith [ht.left], ht.right⟩)),
    add_comm 1, ← geom_sum_succ]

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
    (fun _ ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)),
    add_comm 1, ← geom_sum_succ]

/-- Away from the critical parameter `p = 1 / 2`, a Galton–Watson process with geometric offspring
has died out by generation `n` with probability `(m ^ n - 1) / (m ^ (n + 1) - 1)`, where
`m = (1 - p) / p`. -/
theorem IsGaltonWatson.measureReal_eq_zero_geometric_of_ne_half {p : unitInterval}
    (h : IsGaltonWatson (geometricMeasure p) Z μ) (hp : p ≠ unitInterval.half) (n : ℕ) :
    μ.real {ω | Z n ω = 0} =
      (((1 - (p : ℝ)) / p) ^ n - 1) / (((1 - (p : ℝ)) / p) ^ (n + 1) - 1) := by
  rw [h.measureReal_eq_zero, iterate_pgf_zero_geometricMeasure_of_ne_half hp]

/-- In the critical geometric case `p = 1 / 2`, a Galton–Watson process has died out by generation
`n` with probability `n / (n + 1)`. -/
theorem IsGaltonWatson.measureReal_eq_zero_geometric_half
    (h : IsGaltonWatson (geometricMeasure unitInterval.half) Z μ) (n : ℕ) :
    μ.real {ω | Z n ω = 0} = (n : ℝ) / ((n : ℝ) + 1) := by
  rw [h.measureReal_eq_zero, iterate_pgf_zero_geometricMeasure_half]

/-- In the critical geometric case `p = 1 / 2`, a Galton–Watson process survives to generation `n`
with probability `1 / (n + 1)`. -/
theorem IsGaltonWatson.measureReal_pos_geometric_half
    (h : IsGaltonWatson (geometricMeasure unitInterval.half) Z μ) (n : ℕ) :
    μ.real {ω | 0 < Z n ω} = 1 / ((n : ℝ) + 1) := by
  rw [h.measureReal_pos, iterate_pgf_zero_geometricMeasure_half]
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
  have hlaw := h.hasLaw_sub_one_cond_pos_of_fractionalLinear (m := (1 - (p : ℝ)) / p)
    (α := (1 - (p : ℝ)) / p)
    (fun _ ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)) n hpos
  rwa [add_comm 1, ← geom_sum_succ] at hlaw

/-- Tail of the generation size for geometric offspring, conditional on survival. -/
theorem IsGaltonWatson.cond_measureReal_gt_geometric {p : unitInterval}
    (h : IsGaltonWatson (geometricMeasure p) Z μ) (n k : ℕ) (hpos : μ {ω | 0 < Z n ω} ≠ 0) :
    (ProbabilityTheory.cond μ {ω | 0 < Z n ω}).real {ω | k < Z n ω} =
      (((1 - (p : ℝ)) / p) * (∑ i ∈ range n, ((1 - (p : ℝ)) / p) ^ i) /
        ∑ i ∈ range (n + 1), ((1 - (p : ℝ)) / p) ^ i) ^ k := by
  rw [h.cond_measureReal_gt_of_fractionalLinear (m := (1 - (p : ℝ)) / p) (α := (1 - (p : ℝ)) / p)
    (fun _ ht => pgf_geometricMeasure_eq_one_sub p (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩))
    n k hpos, add_comm 1, ← geom_sum_succ]

/-- In the critical geometric case `p = 1 / 2`, conditioned on surviving to generation `n`, the
excess `Z n - 1` has the exact geometric law of success probability `(n + 1)⁻¹`. -/
theorem IsGaltonWatson.hasLaw_sub_one_cond_pos_geometric_half
    (h : IsGaltonWatson (geometricMeasure unitInterval.half) Z μ) (n : ℕ) :
    HasLaw (fun ω => Z n ω - 1)
      (geometricMeasure (Set.projIcc 0 1 zero_le_one ((n : ℝ) + 1)⁻¹))
      (ProbabilityTheory.cond μ {ω | 0 < Z n ω}) := by
  have hpos : μ {ω | 0 < Z n ω} ≠ 0 := by
    simp [h.measure_pos_eq_zero_geometric_iff, unitInterval.half_ne_zero, unitInterval.half_ne_one]
  have hlaw := h.hasLaw_sub_one_cond_pos_geometric n hpos
  rw [geometricRatio_half] at hlaw
  simpa using hlaw

/-- In the critical geometric case `p = 1 / 2`, conditioned on surviving to generation `n`, the
generation size exceeds `k` with exact geometric tail probability `(n / (n + 1)) ^ k`. -/
theorem IsGaltonWatson.cond_measureReal_gt_geometric_half
    (h : IsGaltonWatson (geometricMeasure unitInterval.half) Z μ) (n k : ℕ) :
    (ProbabilityTheory.cond μ {ω | 0 < Z n ω}).real {ω | k < Z n ω} =
      ((n : ℝ) / ((n : ℝ) + 1)) ^ k := by
  have hpos : μ {ω | 0 < Z n ω} ≠ 0 := by
    simp [h.measure_pos_eq_zero_geometric_iff, unitInterval.half_ne_zero, unitInterval.half_ne_one]
  rw [h.cond_measureReal_gt_geometric n k hpos, geometricRatio_half]
  simp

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
  · rw [iterate_pgf_zero_geometricMeasure, hm]; norm_num [Finset.sum_range_succ]
  · rw [iterate_pgf_zero_geometricMeasure, hm]; norm_num [Finset.sum_range_succ]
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

/-- Sharpness of `hp : p ≠ unitInterval.half` in `iterate_pgf_zero_geometricMeasure_of_ne_half`:
at `p = 1 / 2` and `n = 1`, `f 0 = 1 / 2`, whereas `(1 ^ 1 - 1) / (1 ^ 2 - 1) = 0`. -/
example :
    (pgf id (geometricMeasure unitInterval.half))^[1] 0 ≠
      (((1 - (unitInterval.half : ℝ)) / unitInterval.half) ^ 1 - 1) /
        (((1 - (unitInterval.half : ℝ)) / unitInterval.half) ^ 2 - 1) := by
  rw [iterate_pgf_zero_geometricMeasure_half, unitInterval.coe_half]
  norm_num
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
