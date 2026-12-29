/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.Renormalisation.AnnulusCrossing
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecificLimits.ENNReal
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.PointProcess.Poisson.Tail

/-!
# Finite moments of the subcritical cluster in the Poisson Boolean model

Let `D`, `|C|` and `#C` be the diameter, the volume and the number of balls of the cluster of the
origin in the Poisson Boolean model on `ℝ^d` with intensity `γ` and radius law `ν`. This file proves
that, for `s > 0`, the moments `E D ^ s`, `E |C| ^ (s / d)` and `E #C ^ (s / d)` are finite when
`ν` has a finite moment of order `d + s` and `γ` is annulus-subcritical, that is, the probability of
crossing the annulus between the spheres of radii `r` and `2 r` tends to `0`. No rate is assumed:
the moment of the radius alone decides how fast the size of the cluster decays.

The order `d + s` is the natural one. The probability that one ball of radius at least `r` covers
the origin is of the order of the tail moment `∫_{[r, ∞)} ρ ^ d ν(dρ)`, whose own moment of order
`s` is the moment of `ν` of order `d + s`.

The argument sums over the scales `10 ^ n`. The renormalisation probability `π` satisfies
`π(10 α) ≤ K π(α) ^ 2 + C ε(α)`, with `ε` the tail moment of `ν`. Once `π` is small the quadratic
term contracts faster than any power of the scale grows, so `∑ 10 ^ (s n) π(10 ^ n)` converges as
soon as `∑ 10 ^ (s n) ε(10 ^ n)` does, which is the moment condition on `ν`. The first sum bounds
`E D ^ s`. The volume of the cluster is at most a constant times `D ^ d`. The number of balls is
large only if `D` is, or if a ball about the origin holds many more centres than its mean, which is
exponentially unlikely.

## Main results

* `MeasureTheory.Measure.tsum_rpow_pow_mul_radiusTail_lt_top`: the tail moments of `ν` of order `d`
  are summable over the scales against the power `s`, when `ν` has a finite moment of order `d + s`.
* `MeasureTheory.Measure.tsum_rpow_pow_mul_renormProb_lt_top`: so are the renormalisation
  probabilities, when they tend to `0`.
* `MeasureTheory.Measure.clusterVolume_le_clusterDiam_pow_mul`: the volume of the cluster is at most
  that of a ball whose radius is the diameter of the cluster.
* `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_clusterDiam_rpow_lt_top`: the moment of the
  diameter is finite when the renormalisation probabilities tend to `0`.
* `TauCeti.Probability.lintegral_clusterVolume_rpow_lt_top`,
  `TauCeti.Probability.IsPoissonRandomMeasure.lintegral_clusterBallCount_rpow_lt_top`: a finite
  moment of the diameter gives finite moments of the volume and of the number of balls.
* `TauCeti.lintegral_clusterDiam_rpow_lt_top_of_mem_annulusSubcriticalSet`,
  `TauCeti.lintegral_clusterVolume_rpow_lt_top_of_mem_annulusSubcriticalSet`,
  `TauCeti.lintegral_clusterBallCount_rpow_lt_top_of_mem_annulusSubcriticalSet`: the three moments
  are finite at every annulus-subcritical intensity.

## References

* J.-B. Gouéré, *Subcritical regimes in the Poisson Boolean model of continuum percolation*,
  Ann. Probab. 36 (2008), 1209–1220: Theorem 2.2 and Lemmas 3.7 and 3.8, for the diameter.
* J.-B. Gouéré and M. Théret, *Equivalence of some subcritical properties in continuum
  percolation*, arXiv:1803.00793: Theorem 2 and Theorem 8, for the three moments.
-/

public section

open MeasureTheory Measure Metric Module Set Filter Topology TauCeti.Probability

open scoped ENNReal NNReal

/-! ### Summability over the scales -/

namespace MeasureTheory.Measure

/-- **The tail moments summed over the scales.** If `ν` has a finite moment of order `d + s`, then
`∑ b ^ (s n) ε(b ^ n)` converges for every `b > 1`, where `ε(α) = ∫_{[α, ∞)} ρ ^ d ν(dρ)`. -/
theorem tsum_rpow_pow_mul_radiusTail_lt_top {ν : Measure ℝ} {d : ℕ} {s b : ℝ} (hs : 0 < s)
    (hb : 1 < b) (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν ≠ ∞) :
    ∑' n : ℕ, (ENNReal.ofReal b ^ s) ^ n * ν.radiusTail d (b ^ n) < ∞ := by
  -- The tail moment is the tail of the measure with density `ρ ^ d`.
  let κ : Measure ℝ := ν.withDensity fun ρ ↦ ENNReal.ofReal ρ ^ d
  have hb' : 1 < ENNReal.ofReal b := ENNReal.one_lt_ofReal.2 hb
  have hterm (n : ℕ) : ν.radiusTail d (b ^ n) ≤
      κ (univ ∩ {ρ | ENNReal.ofReal b ^ n < 2 * ENNReal.ofReal ρ}) := by
    rw [radiusTail_def, ← withDensity_apply _ measurableSet_Ici, univ_inter]
    refine measure_mono fun ρ hρ ↦ ?_
    have hn : ENNReal.ofReal b ^ n ≤ ENNReal.ofReal ρ := by
      rw [← ENNReal.ofReal_pow (by positivity)]
      exact ENNReal.ofReal_le_ofReal hρ
    have hpos : ENNReal.ofReal ρ ≠ 0 :=
      ((pos_iff_ne_zero.2 (pow_ne_zero n (one_pos.trans hb').ne')).trans_le hn).ne'
    calc ENNReal.ofReal b ^ n ≤ ENNReal.ofReal ρ := hn
      _ < 2 * ENNReal.ofReal ρ := by
        rw [two_mul]
        exact ENNReal.lt_add_right ENNReal.ofReal_ne_top hpos
  have hint : ∫⁻ ρ in univ, (2 * ENNReal.ofReal ρ) ^ s ∂κ =
      2 ^ s * ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν := by
    rw [setLIntegral_univ, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr fun ρ ↦ ?_
    rw [Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ hs.le,
      ENNReal.rpow_add_of_nonneg _ _ d.cast_nonneg hs.le, ENNReal.rpow_natCast]
    ring
  refine (tsum_le_tsum fun n ↦ mul_le_mul_right (hterm n) _).trans_lt <|
    (TauCeti.tsum_mul_measure_inter_le_setLIntegral_rpow (by fun_prop) hs hb').trans_lt ?_
  rw [hint]
  refine ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt
    (ENNReal.inv_lt_one.2 (ENNReal.one_lt_rpow hb' hs)))) (ENNReal.mul_lt_top ?_ hν.lt_top)
  exact ENNReal.rpow_lt_top_of_nonneg hs.le ENNReal.ofNat_ne_top

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The renormalisation probabilities summed over the scales.** If the renormalisation probability
`π` tends to `0` and `ν` has a finite moment of order `d + s`, then `∑ 10 ^ (s n) π(10 ^ n)`
converges, with no assumption on the rate at which `π` tends to `0`. -/
theorem tsum_rpow_pow_mul_renormProb_lt_top {m : Measure E} [m.IsAddHaarMeasure] {γ : ℝ≥0}
    {ν : Measure ℝ} [SigmaFinite ν] {s : ℝ} (hs : 0 < s)
    (hπ : Tendsto (m.renormProb γ ν) atTop (𝓝 0))
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) + s) ∂ν ≠ ∞) :
    ∑' n : ℕ, ((10 : ℝ≥0∞) ^ s) ^ n * m.renormProb γ ν (10 ^ n) < ∞ := by
  refine ENNReal.tsum_pow_mul_lt_top_of_le_mul_sq_add (K := 3381 ^ finrank ℝ E)
    (b := fun n ↦ γ * m (ball 0 100) * ν.radiusTail (finrank ℝ E) (10 ^ n))
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofNat_ne_top)
    (fun n ↦ renormProb_ne_top m γ ν _)
    (hπ.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))) (fun n ↦ ?_) ?_
  · rw [pow_succ']
    exact renormProb_ten_mul_le m γ ν (10 ^ n)
  · simp_rw [mul_left_comm (((10 : ℝ≥0∞) ^ s) ^ _), ENNReal.tsum_mul_left]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne) ?_
    simpa using (tsum_rpow_pow_mul_radiusTail_lt_top hs (b := 10) (by norm_num) hν).ne

/-- The volume of the cluster of the origin is at most that of a ball whose radius is the diameter
of the cluster. -/
theorem clusterVolume_le_clusterDiam_pow_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    (μ : Measure (E × ℝ)) :
    μ.clusterVolume ≤ μ.clusterDiam ^ finrank ℝ E * volume (ball (0 : E) 1) := by
  rw [clusterVolume_def]
  rcases eq_or_ne μ.clusterDiam ∞ with hD | hD
  · have : Nontrivial E := by
      by_contra hE
      rw [not_nontrivial_iff_subsingleton] at hE
      simp [clusterDiam_def, ediam_subsingleton subsingleton_of_subsingleton] at hD
    rw [hD, ENNReal.top_pow finrank_pos.ne', ENNReal.top_mul (measure_ball_pos _ _ one_pos).ne']
    exact le_top
  · refine (measure_mono (originCluster_subset_closedBall hD)).trans_eq ?_
    rw [addHaar_closedBall _ _ ENNReal.toReal_nonneg, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hD]

end MeasureTheory.Measure

/-! ### The moments of the cluster in a Poisson Boolean model -/

namespace TauCeti.Probability

variable {γ : ℝ≥0} {ν : Measure ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : ℝ}

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
  {N : Ω → Measure (E × ℝ)}

/-- **Moments of the diameter.** In a Poisson Boolean model in dimension `d` whose renormalisation
probability tends to `0`, the diameter of the cluster of the origin has a finite moment of order
`s > 0` when the radius law has a finite moment of order `d + s`. -/
theorem IsPoissonRandomMeasure.lintegral_clusterDiam_rpow_lt_top [SigmaFinite ν]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (hs : 0 < s)
    (hπ : Tendsto (m.renormProb γ ν) atTop (𝓝 0))
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((finrank ℝ E : ℝ) + s) ∂ν ≠ ∞) :
    ∫⁻ ω, (N ω).clusterDiam ^ s ∂P < ∞ := by
  have := h.isProbabilityMeasure
  have hD : Measurable fun ω ↦ (N ω).clusterDiam := measurable_clusterDiam.comp h.measurable
  -- The layer-cake bound for `D / 18` at the heights `10 ^ n`.
  have hterm (n : ℕ) : P (univ ∩ {ω | (10 : ℝ≥0∞) ^ n < (N ω).clusterDiam / 18}) ≤
      m.renormProb γ ν (10 ^ n) +
        γ * m (ball 0 10) * ν.radiusTail (finrank ℝ E) (10 ^ n) := by
    refine (measure_mono fun ω hω ↦ ?_).trans (h.measure_le_clusterDiam_le (by positivity))
    have := (ENNReal.lt_div_iff_mul_lt (.inl (by norm_num)) (.inl (by norm_num))).1 hω.2
    rw [mem_ofPred_eq, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat, mul_comm]
    exact this.le
  have hsum : ∑' n : ℕ, ((10 : ℝ≥0∞) ^ s) ^ n *
      P (univ ∩ {ω | (10 : ℝ≥0∞) ^ n < (N ω).clusterDiam / 18}) < ∞ := by
    refine (tsum_le_tsum fun n ↦ mul_le_mul_right (hterm n) _).trans_lt ?_
    simp_rw [mul_add, mul_left_comm (((10 : ℝ≥0∞) ^ s) ^ _), tsum_add,
      ENNReal.tsum_mul_left]
    refine ENNReal.add_lt_top.2 ⟨tsum_rpow_pow_mul_renormProb_lt_top hs hπ hν,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top measure_ball_lt_top) ?_⟩
    simpa using tsum_rpow_pow_mul_radiusTail_lt_top hs (b := 10) (by norm_num) hν
  have h18 : ∫⁻ ω, ((N ω).clusterDiam / 18) ^ s ∂P < ∞ := by
    rw [← setLIntegral_univ]
    refine (TauCeti.setLIntegral_rpow_le_add_mul_tsum (N := 10) (hD.div_const 18).aemeasurable hs
      (by norm_num)).trans_lt (ENNReal.add_lt_top.2 ⟨measure_lt_top P _, ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hs.le ENNReal.ofNat_ne_top) hsum⟩)
  simp_rw [ENNReal.div_rpow_of_nonneg _ _ hs.le, div_eq_mul_inv] at h18
  rw [lintegral_mul_const _ (by fun_prop)] at h18
  exact ENNReal.lt_top_of_mul_ne_top_left h18.ne (ENNReal.inv_ne_zero.2
    (ENNReal.rpow_ne_top_of_nonneg hs.le ENNReal.ofNat_ne_top))

/-- The doubly exponential decay `2 ^ (-(2 ^ d) ^ n)` is summable against `2 ^ (s n)`. -/
private theorem tsum_rpow_pow_mul_two_rpow_neg_lt_top (hs : 0 < s) {d : ℕ} (hd : d ≠ 0) :
    ∑' n : ℕ, ((2 : ℝ≥0∞) ^ s) ^ n * 2 ^ (-((2 : ℝ) ^ d) ^ n) < ∞ := by
  obtain ⟨B, _, hB⟩ := TauCeti.exists_rpow_mul_exp_neg_mul_le (σ := s + 1) (c := Real.log 2)
    (by positivity) (Real.log_pos one_lt_two)
  have hle (n : ℕ) : ((2 : ℝ≥0∞) ^ s) ^ n * 2 ^ (-((2 : ℝ) ^ d) ^ n) ≤
      ENNReal.ofReal (B * (1 / 2) ^ n) := by
    have hx : (0 : ℝ) < 2 ^ n := by positivity
    have hreal : ((2 : ℝ≥0∞) ^ s) ^ n * 2 ^ (-((2 : ℝ) ^ d) ^ n) =
        ENNReal.ofReal (((2 : ℝ) ^ n) ^ s * 2 ^ (-((2 : ℝ) ^ d) ^ n)) := by
      rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos hx,
        ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
        ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        mul_comm s]
    rw [hreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : (2 : ℝ) ^ n ≤ (2 ^ d) ^ n := by
      gcongr
      exact le_self_pow₀ one_le_two hd
    calc ((2 : ℝ) ^ n) ^ s * 2 ^ (-((2 : ℝ) ^ d) ^ n)
        ≤ ((2 : ℝ) ^ n) ^ s * 2 ^ (-(2 : ℝ) ^ n) := by gcongr; exact one_le_two
      _ = ((2 : ℝ) ^ n) ^ (s + 1) * Real.exp (-(Real.log 2 * 2 ^ n)) * (1 / 2) ^ n := by
          rw [Real.rpow_add_one hx.ne', Real.rpow_def_of_pos two_pos, one_div, inv_pow, mul_neg]
          field_simp
      _ ≤ B * (1 / 2) ^ n := by gcongr; exact hB _ hx.le
  refine (tsum_le_tsum hle).trans_lt ?_
  exact ((summable_geometric_two.mul_left B).tsum_ofReal_lt_top)

/-- In a Poisson Boolean model with a finite radius law, on a space of positive dimension `d`, there
is `c > 0` such that `ball 0 (c * 2 ^ n)` contains at least `(2 ^ d) ^ n` centres with probability
at most `2 ^ (-(2 ^ d) ^ n)`, for every `n`. -/
private theorem IsPoissonRandomMeasure.exists_measure_le_apply_ball_le [IsFiniteMeasure ν]
    [Nontrivial E] (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, P {ω | (2 ^ finrank ℝ E : ℝ≥0∞) ^ n ≤
      N ω (ball 0 (c * 2 ^ n) ×ˢ univ)} ≤ 2 ^ (-((2 : ℝ) ^ finrank ℝ E) ^ n) := by
  set d := finrank ℝ E
  have hd : d ≠ 0 := finrank_pos.ne'
  -- `a` is the mean number of centres in the unit ball.
  have hfin : (γ : ℝ≥0∞) * m (ball 0 1) * ν univ ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_ball_lt_top.ne) (measure_ne_top ν _)
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0, (a : ℝ≥0∞) = γ * m (ball 0 1) * ν univ :=
    ⟨_, ENNReal.coe_toNNReal hfin⟩
  have hc1 : (6 * (a : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [a.coe_nonneg])
  refine ⟨(6 * a + 1)⁻¹, by positivity, fun n ↦ ?_⟩
  have hmass : (γ • m.prod ν) (ball 0 ((6 * (a : ℝ) + 1)⁻¹ * 2 ^ n) ×ˢ univ) =
      ENNReal.ofReal (((6 * (a : ℝ) + 1)⁻¹ * 2 ^ n) ^ d * a) := by
    rw [smul_apply, prod_prod, addHaar_ball m 0 (by positivity), ENNReal.smul_def, smul_eq_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal, ha]
    ring
  have hR : 6 * (γ • m.prod ν) (ball 0 ((6 * (a : ℝ) + 1)⁻¹ * 2 ^ n) ×ˢ univ) ≤
      ENNReal.ofReal (((2 : ℝ) ^ d) ^ n) := by
    rw [hmass, ← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 6 * (((6 * (a : ℝ) + 1)⁻¹ * 2 ^ n) ^ d * a)
        = (6 * (a : ℝ) + 1)⁻¹ ^ d * (6 * a) * ((2 : ℝ) ^ d) ^ n := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm n d]
          ring
      _ ≤ (6 * (a : ℝ) + 1)⁻¹ * (6 * a) * ((2 : ℝ) ^ d) ^ n := by
          gcongr
          exact pow_le_of_le_one (by positivity) hc1 hd
      _ ≤ 1 * ((2 : ℝ) ^ d) ^ n := by
          gcongr
          rw [inv_mul_le_one₀ (by positivity)]
          linarith
      _ = _ := one_mul _
  have key := h.measure_ofReal_le_apply_le_two_rpow_neg hR
  rwa [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat] at key

/-- In a Poisson Boolean model with a finite radius law, on a space of positive dimension `d`, the
cluster of the origin has more than `(2 ^ d) ^ n` balls only if its diameter is at least of the
order of `2 ^ n`, up to an event of probability at most `2 ^ (-(2 ^ d) ^ n)`. -/
private theorem IsPoissonRandomMeasure.exists_measure_lt_clusterBallCount_le [IsFiniteMeasure ν]
    [Nontrivial E] (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) :
    ∃ a : ℝ≥0∞, a ≠ ∞ ∧ ∀ n : ℕ, P {ω | (2 ^ finrank ℝ E : ℝ≥0∞) ^ n < (N ω).clusterBallCount} ≤
      P {ω | (2 : ℝ≥0∞) ^ n < a * (N ω).clusterDiam} +
        2 ^ (-((2 : ℝ) ^ finrank ℝ E) ^ n) := by
  obtain ⟨c, hc, hN⟩ := h.exists_measure_le_apply_ball_le
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  refine ⟨2 * (ENNReal.ofReal c)⁻¹, ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.inv_ne_top.2 hc0), fun n ↦ (measure_mono fun ω hω ↦ ?_).trans
      ((measure_union_le _ _).trans (add_le_add_right (hN n) _))⟩
  -- If the ball of radius `c * 2 ^ n` has few centres, it cannot contain the cluster.
  refine or_iff_not_imp_right.2 fun hω' ↦ ?_
  have hcD : ENNReal.ofReal (c * 2 ^ n) ≤ (N ω).clusterDiam := by
    by_contra! hlt
    refine hω' (mem_ofPred_eq ▸ hω.le.trans ?_)
    rw [clusterBallCount_def, prod_univ]
    exact measure_mono (preimage_mono ((originCluster_subset_closedBall hlt.ne_top).trans
      (closedBall_subset_ball (ENNReal.toReal_lt_of_lt_ofReal hlt))))
  calc (2 : ℝ≥0∞) ^ n < 2 * 2 ^ n := by
        rw [two_mul]
        exact ENNReal.lt_add_right (by simp) (by simp)
    _ = 2 * (ENNReal.ofReal c)⁻¹ * ENNReal.ofReal (c * 2 ^ n) := by
        rw [ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
          mul_assoc, ← mul_assoc _⁻¹, ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_mul]
    _ ≤ 2 * (ENNReal.ofReal c)⁻¹ * (N ω).clusterDiam := by gcongr

/-- **Moments of the number of balls.** In a Poisson Boolean model in dimension `d` with a finite
radius law, if the diameter of the cluster of the origin has a finite moment of order `s > 0`, then
the number of balls centred in the cluster has a finite moment of order `s / d`. -/
theorem IsPoissonRandomMeasure.lintegral_clusterBallCount_rpow_lt_top [IsFiniteMeasure ν]
    (h : IsPoissonRandomMeasure P N (γ • m.prod ν)) (hs : 0 < s)
    (hD : ∫⁻ ω, (N ω).clusterDiam ^ s ∂P ≠ ∞) :
    ∫⁻ ω, (N ω).clusterBallCount ^ (s / finrank ℝ E) ∂P < ∞ := by
  have := h.isProbabilityMeasure
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [finrank_zero_of_subsingleton]
  have hd : finrank ℝ E ≠ 0 := finrank_pos.ne'
  have hC : Measurable fun ω ↦ (N ω).clusterBallCount :=
    measurable_clusterBallCount.comp h.measurable
  have hDm : Measurable fun ω ↦ (N ω).clusterDiam := measurable_clusterDiam.comp h.measurable
  obtain ⟨a, ha, hterm⟩ := h.exists_measure_lt_clusterBallCount_le
  have hDsum : ∑' n : ℕ, ((2 : ℝ≥0∞) ^ s) ^ n *
      P {ω | (2 : ℝ≥0∞) ^ n < a * (N ω).clusterDiam} < ∞ := by
    have := TauCeti.tsum_mul_measure_inter_le_setLIntegral_rpow (μ := P) (S := univ)
      (hDm.const_mul a).aemeasurable hs ENNReal.one_lt_two
    simp_rw [setLIntegral_univ, univ_inter, ENNReal.mul_rpow_of_nonneg _ _ hs.le] at this
    rw [lintegral_const_mul _ (by fun_prop)] at this
    exact this.trans_lt <| ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (tsub_pos_of_lt
      (ENNReal.inv_lt_one.2 (ENNReal.one_lt_rpow ENNReal.one_lt_two hs))))
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hs.le ha) hD.lt_top)
  -- The layer-cake bound at the heights `(2 ^ d) ^ n`, whose powers `s / d` are `(2 ^ s) ^ n`.
  have key := TauCeti.setLIntegral_rpow_le_add_mul_tsum (μ := P) (S := univ) (N := 2 ^ finrank ℝ E)
    (p := s / finrank ℝ E) hC.aemeasurable (by positivity) (one_lt_pow₀ ENNReal.one_lt_two hd)
  rw [← ENNReal.rpow_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hd)] at key
  simp_rw [setLIntegral_univ, univ_inter] at key
  refine key.trans_lt (ENNReal.add_lt_top.2 ⟨measure_lt_top P _, ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg hs.le ENNReal.ofNat_ne_top)
    ((tsum_le_tsum fun n ↦ mul_le_mul_right (hterm n) _).trans_lt ?_)⟩)
  simp_rw [mul_add, tsum_add]
  exact ENNReal.add_lt_top.2 ⟨hDsum, tsum_rpow_pow_mul_two_rpow_neg_lt_top hs hd⟩

end NormedSpace

/-- **Moments of the volume.** For a random configuration of balls in a real normed space of
dimension `d`, of any law, if the diameter of the cluster of the origin has a finite moment of order
`s > 0`, then its volume has a finite moment of order `s / d`. -/
theorem lintegral_clusterVolume_rpow_lt_top {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    [IsFiniteMeasure P] {N : Ω → Measure (E × ℝ)} (hs : 0 < s)
    (hD : ∫⁻ ω, (N ω).clusterDiam ^ s ∂P ≠ ∞) :
    ∫⁻ ω, (N ω).clusterVolume ^ (s / finrank ℝ E) ∂P < ∞ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [finrank_zero_of_subsingleton]
  have hd : (finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have hp : 0 ≤ s / finrank ℝ E := by positivity
  have hle (ω : Ω) : (N ω).clusterVolume ^ (s / finrank ℝ E) ≤
      volume (ball (0 : E) 1) ^ (s / finrank ℝ E) * (N ω).clusterDiam ^ s := by
    refine (ENNReal.rpow_le_rpow (clusterVolume_le_clusterDiam_pow_mul (N ω)) hp).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp, ← ENNReal.rpow_natCast_mul, mul_div_cancel₀ _ hd,
      mul_comm]
  have hv : volume (ball (0 : E) 1) ^ (s / finrank ℝ E) < ∞ :=
    ENNReal.rpow_lt_top_of_nonneg hp measure_ball_lt_top.ne
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul' _ _ hv.ne]
  exact ENNReal.mul_lt_top hv hD.lt_top

end TauCeti.Probability

/-! ### The moments at an annulus-subcritical intensity -/

namespace TauCeti

variable {d : ℕ} {γ : ℝ≥0} {ν : Measure ℝ} {s : ℝ}

/-- **Moments of the diameter in the subcritical phase.** At an annulus-subcritical intensity the
diameter of the cluster of the origin has a finite moment of order `s > 0`, when the radius law has
a finite moment of order `d + s`. -/
theorem lintegral_clusterDiam_rpow_lt_top_of_mem_annulusSubcriticalSet [SigmaFinite ν]
    (hγ : γ ∈ annulusSubcriticalSet d ν) (hs : 0 < s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν ≠ ∞) :
    ∫⁻ μ, μ.clusterDiam ^ s ∂booleanLaw d γ ν < ∞ :=
  (isPoissonRandomMeasure_booleanLaw d γ ν).lintegral_clusterDiam_rpow_lt_top hs
    (tendsto_renormProb_of_mem_annulusSubcriticalSet hγ) (by simpa using hν)

/-- **Moments of the volume in the subcritical phase.** At an annulus-subcritical intensity the
volume of the cluster of the origin has a finite moment of order `s / d`, for `s > 0`, when the
radius law has a finite moment of order `d + s`. -/
theorem lintegral_clusterVolume_rpow_lt_top_of_mem_annulusSubcriticalSet [SigmaFinite ν]
    (hγ : γ ∈ annulusSubcriticalSet d ν) (hs : 0 < s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν ≠ ∞) :
    ∫⁻ μ, μ.clusterVolume ^ (s / d) ∂booleanLaw d γ ν < ∞ := by
  simpa using lintegral_clusterVolume_rpow_lt_top (N := id) hs
    (lintegral_clusterDiam_rpow_lt_top_of_mem_annulusSubcriticalSet hγ hs hν).ne

/-- **Moments of the number of balls in the subcritical phase.** At an annulus-subcritical intensity
the number of balls centred in the cluster of the origin has a finite moment of order `s / d`, for
`s > 0`, when the radius law is finite and has a finite moment of order `d + s`. -/
theorem lintegral_clusterBallCount_rpow_lt_top_of_mem_annulusSubcriticalSet [IsFiniteMeasure ν]
    (hγ : γ ∈ annulusSubcriticalSet d ν) (hs : 0 < s)
    (hν : ∫⁻ ρ, ENNReal.ofReal ρ ^ ((d : ℝ) + s) ∂ν ≠ ∞) :
    ∫⁻ μ, μ.clusterBallCount ^ (s / d) ∂booleanLaw d γ ν < ∞ := by
  simpa using (isPoissonRandomMeasure_booleanLaw d γ ν).lintegral_clusterBallCount_rpow_lt_top hs
    (lintegral_clusterDiam_rpow_lt_top_of_mem_annulusSubcriticalSet hγ hs hν).ne

end TauCeti
