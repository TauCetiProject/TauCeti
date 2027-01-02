/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Boundedness in probability along a filter, and the algebra of convergence in probability

`TauCeti.TendstoInProbability μ X l c` says that the maps `X i : Ω i → E`, on measure spaces
`(Ω i, μ i)` that vary with the index, converge in probability to the constant `c` along the
filter `l`. This file adds the companion notion of boundedness in probability,
`TauCeti.IsBoundedInProbabilityAlong μ X l`, and the algebra of the two notions. It applies these
results to solve linearized equations in probability. No measurability of the maps `X i` is assumed.
All sets are measured by the outer measure.

## Main definitions

* `TauCeti.IsBoundedInProbabilityAlong μ X l`: for every `ε > 0` there is `C > 0` with
  `μ i {ω | C < ‖X i ω‖} ≤ ε` eventually along `l`. The measure of the set is read by
  `Measure.real`, so the condition says nothing where that measure is infinite.

## Main results

* `TauCeti.TendstoInProbability.of_dist_le`: domination by a family that converges in probability.
* `TauCeti.tendstoInProbability_of_ae_dist_le`: almost sure bounds on the distances by constants
  that tend to `0`.
* `TauCeti.TendstoInProbability.continuousAt_comp`: continuous mapping at a constant.
* `TauCeti.TendstoInProbability.prodMk`, `TauCeti.TendstoInProbability.add`,
  `TauCeti.TendstoInProbability.const_smul`: pairs, sums and constant multiples.
* `TauCeti.isBoundedInProbabilityAlong_of_norm_le`,
  `TauCeti.TendstoInProbability.isBoundedInProbabilityAlong`: families with one bound on their
  norms, and families that converge in probability, are bounded in probability.
* `TauCeti.isBoundedInProbabilityAlong_of_ae_exists_forall_norm_le`: an almost surely bounded
  family of maps with almost everywhere measurable norms on one finite measure space is bounded
  in probability.
* `TauCeti.IsBoundedInProbabilityAlong.add`, `TauCeti.IsBoundedInProbabilityAlong.const_smul`:
  for finite measures, sums and constant scalar multiples preserve boundedness in probability.
* `TauCeti.IsBoundedInProbabilityAlong.tendstoInProbability_of_tendsto_measure_norm_le`:
  check convergence on each event `‖X i‖ ≤ C` when `X` is bounded in probability and the measures
  are finite.
* `TauCeti.IsBoundedInProbabilityAlong.smul_tendstoInProbability_zero`: for finite measures, a
  family bounded in probability times a family tending to `0` in probability tends to `0` in
  probability.
* `TauCeti.TendstoInProbability.clm_apply_of_isBoundedInProbabilityAlong`: for finite measures,
  continuous semilinear maps that tend to `0` in probability, applied to vectors bounded in
  probability, give vectors that tend to `0` in probability.
* `TauCeti.IsBoundedInProbabilityAlong.tendstoInProbability_sub_of_crossing`:
  for finite measures, if `Y` is bounded in probability and, for every interval `[s, t]` with
  `s < t`, the events that `X i` and `Y i` lie on opposite sides of it have vanishing measure,
  then `X i - Y i` tends to `0` in probability
  (Ghosh's crossing argument).
* `TauCeti.isBoundedInProbabilityAlong_of_inv_one_add_norm_smul` and
  `ContinuousLinearEquiv.tendstoInProbability_add_symm_of_inv_one_add_norm_smul` solve a linearized
  equation for finite measures. If `‖x‖ ≤ K₀ * ‖V x‖` for all `x`, `G` is bounded in probability and
  `(1 + ‖u‖)⁻¹ (V u + G) → 0` in probability, then `u` is bounded in probability.
  If `V` is a continuous linear equivalence, then also `u + V⁻¹ G → 0` in probability.
* `TauCeti.tendstoInProbability_pi_iff`, `TauCeti.tendstoInProbability_piLp_iff`: in a finite
  product, and in `PiLp` such as `EuclideanSpace ℝ (Fin k)`, convergence in probability is
  coordinatewise.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998: §2.2,
  pp. 12–13.
* J. K. Ghosh, "A new proof of the Bahadur representation of quantiles and an application",
  *Annals of Mathematical Statistics* 42 (1971), 1957–1961: the crossing argument.

The crossing criterion is adapted from B. Braams, `lean-CKSD`
(<https://github.com/bjbraams/lean-CKSD>), `CKSD/Asymptotics/Quantiles.lean`,
`tendstoInMeasure_sub_of_crossing`.
-/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace TauCeti

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
  {l : Filter ι}

/-- **Domination.** If `Y i → b` in probability and, eventually along `l`, almost surely `X i` is
at most as far from `a` as `Y i` is from `b`, then `X i → a` in probability. -/
theorem TendstoInProbability.of_dist_le {E F : Type*} [Dist E] [Dist F] {X : ∀ i, Ω i → E}
    {Y : ∀ i, Ω i → F} {a : E} {b : F} (hY : TendstoInProbability μ Y l b)
    (h : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, dist (X i ω) a ≤ dist (Y i ω) b) :
    TendstoInProbability μ X l a :=
  tendstoInProbability_iff_dist.2 fun ε hε ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendstoInProbability_iff_dist.1 hY ε hε) (.of_forall fun _ ↦ bot_le)
      (h.mono fun _ hi ↦ measure_mono_ae (hi.mono fun _ hω hε ↦ hε.trans hω))

/-- **Deterministic bounds.** If, eventually along `l`, almost surely `X i` is at distance at most
`r i` from `c`, where the constants `r i` tend to `0`, then `X i → c` in probability. -/
theorem tendstoInProbability_of_ae_dist_le {E : Type*} [Dist E] {X : ∀ i, Ω i → E}
    {c : E} {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (h : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, dist (X i ω) c ≤ r i) : TendstoInProbability μ X l c := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [hr.eventually_lt_const hε, h] with i hi hX
  exact (measure_eq_zero_iff_ae_notMem.2 (hX.mono fun ω hω ↦ (hω.trans_lt hi).not_ge)).symm

section TendstoInProbability

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- **Continuous mapping at a constant.** If `X i → c` in probability and `g` is continuous at
`c`, then `g (X i) → g c` in probability. -/
theorem TendstoInProbability.continuousAt_comp {X : ∀ i, Ω i → E} {c : E} {g : E → F}
    (h : TendstoInProbability μ X l c) (hg : ContinuousAt g c) :
    TendstoInProbability μ (fun i ω ↦ g (X i ω)) l (g c) := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hgδ⟩ := Metric.continuousAt_iff.1 hg ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInProbability_iff_dist.1 h δ hδ) (fun _ ↦ bot_le)
    fun i ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact le_of_not_gt fun hlt ↦ absurd (hgδ hlt) (not_lt.2 hω)

/-- If `X i → a` and `Y i → b` in probability, then `(X i, Y i) → (a, b)` in probability. -/
theorem TendstoInProbability.prodMk {X : ∀ i, Ω i → E} {Y : ∀ i, Ω i → F} {a : E} {b : F}
    (hX : TendstoInProbability μ X l a) (hY : TendstoInProbability μ Y l b) :
    TendstoInProbability μ (fun i ω ↦ (X i ω, Y i ω)) l (a, b) := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  have h := (tendstoInProbability_iff_dist.1 hX ε hε).add (tendstoInProbability_iff_dist.1 hY ε hε)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ bot_le)
    fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_union_le _ _)
  simp only [Set.mem_ofPred_eq, Prod.dist_eq, le_max_iff] at hω
  exact hω

end TendstoInProbability

/-- If `X i → a` and `Y i → b` in probability, then `X i + Y i → a + b` in probability. -/
theorem TendstoInProbability.add {E : Type*} [PseudoMetricSpace E] [Add E] [ContinuousAdd E]
    {X Y : ∀ i, Ω i → E}
    {a b : E} (hX : TendstoInProbability μ X l a) (hY : TendstoInProbability μ Y l b) :
    TendstoInProbability μ (fun i ω ↦ X i ω + Y i ω) l (a + b) :=
  (hX.prodMk hY).continuousAt_comp (g := fun p : E × E ↦ p.1 + p.2) continuous_add.continuousAt

/-- If `X i → a` in probability, then `c • X i → c • a` in probability. -/
theorem TendstoInProbability.const_smul {𝕜 E : Type*} [PseudoMetricSpace E] [SMul 𝕜 E]
    [ContinuousConstSMul 𝕜 E] {X : ∀ i, Ω i → E} {a : E} (hX : TendstoInProbability μ X l a)
    (c : 𝕜) : TendstoInProbability μ (fun i ω ↦ c • X i ω) l (c • a) :=
  hX.continuousAt_comp (continuous_const_smul c).continuousAt

/-- Boundedness in probability along a filter, on measure spaces that vary with the index: for
every `ε > 0` there is a bound `C > 0` such that `μ i {ω | C < ‖X i ω‖} ≤ ε` eventually along
`l`. The sets are measured by the outer measure, so no measurability of `X i` is required; the
measure is read by `Measure.real`, which is `0` where it is infinite. -/
def IsBoundedInProbabilityAlong (μ : ∀ i, Measure (Ω i)) {E : Type*} [SeminormedAddCommGroup E]
    (X : ∀ i, Ω i → E) (l : Filter ι) : Prop :=
  ∀ ε > 0, ∃ C > 0, ∀ᶠ i in l, (μ i).real {ω | C < ‖X i ω‖} ≤ ε

/-- Unfolding `IsBoundedInProbabilityAlong`. -/
theorem isBoundedInProbabilityAlong_iff {E : Type*} [SeminormedAddCommGroup E] {X : ∀ i, Ω i → E} :
    IsBoundedInProbabilityAlong μ X l ↔
      ∀ ε > 0, ∃ C > 0, ∀ᶠ i in l, (μ i).real {ω | C < ‖X i ω‖} ≤ ε :=
  Iff.rfl

/-- Boundedness in probability along a filter passes to every finer filter. -/
theorem IsBoundedInProbabilityAlong.mono_left {E : Type*} [SeminormedAddCommGroup E]
    {X : ∀ i, Ω i → E} {l' : Filter ι} (h : IsBoundedInProbabilityAlong μ X l) (hl : l' ≤ l) :
    IsBoundedInProbabilityAlong μ X l' := fun ε hε ↦
  let ⟨C, hC, hev⟩ := h ε hε
  ⟨C, hC, hev.filter_mono hl⟩

/-- For finite measures, boundedness in probability passes to a family whose norms are
eventually almost everywhere bounded by those of the original family. -/
theorem IsBoundedInProbabilityAlong.mono {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [∀ i, IsFiniteMeasure (μ i)]
    {X : ∀ i, Ω i → E} {Y : ∀ i, Ω i → F} (h : IsBoundedInProbabilityAlong μ X l)
    (hle : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, ‖Y i ω‖ ≤ ‖X i ω‖) :
    IsBoundedInProbabilityAlong μ Y l := by
  intro ε hε
  obtain ⟨C, hC, hev⟩ := h ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, hle] with i hi hle
  apply le_trans ?_ hi
  simp only [measureReal_def]
  apply ENNReal.toReal_mono (measure_ne_top (μ i) _)
  exact measure_mono_ae (hle.mono fun ω hω htail ↦ htail.trans_le hω)

/-- For finite measures, the sum of two families bounded in probability is bounded in
probability. -/
theorem IsBoundedInProbabilityAlong.add {E : Type*} [SeminormedAddCommGroup E]
    [∀ i, IsFiniteMeasure (μ i)] {X Y : ∀ i, Ω i → E}
    (hX : IsBoundedInProbabilityAlong μ X l) (hY : IsBoundedInProbabilityAlong μ Y l) :
    IsBoundedInProbabilityAlong μ (fun i ω ↦ X i ω + Y i ω) l := by
  intro ε hε
  obtain ⟨C₁, hC₁, hX⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨C₂, hC₂, hY⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, ?_⟩
  filter_upwards [hX, hY] with i hiX hiY
  have hsub : {ω | C₁ + C₂ < ‖X i ω + Y i ω‖} ⊆
      {ω | C₁ < ‖X i ω‖} ∪ {ω | C₂ < ‖Y i ω‖} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hcon
    linarith [norm_add_le (X i ω) (Y i ω)]
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

/-- For finite measures, a constant scalar multiple of a family bounded in probability is
bounded in probability. -/
theorem IsBoundedInProbabilityAlong.const_smul {𝕜 E : Type*} [SeminormedAddGroup 𝕜]
    [SeminormedAddCommGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]
    [∀ i, IsFiniteMeasure (μ i)] {X : ∀ i, Ω i → E}
    (hX : IsBoundedInProbabilityAlong μ X l) (c : 𝕜) :
    IsBoundedInProbabilityAlong μ (fun i ω ↦ c • X i ω) l := by
  intro ε hε
  obtain ⟨C, hC, hev⟩ := hX ε hε
  refine ⟨(‖c‖ + 1) * C, mul_pos (by positivity) hC, ?_⟩
  filter_upwards [hev] with i hi
  refine (measureReal_mono ?_).trans hi
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra! hcon
  have hle := (norm_smul_le c (X i ω)).trans
    (mul_le_mul_of_nonneg_left hcon (norm_nonneg c))
  nlinarith

/-- A family whose norms are eventually almost everywhere bounded by one constant is bounded
in probability. -/
theorem isBoundedInProbabilityAlong_of_norm_le {E : Type*} [SeminormedAddCommGroup E]
    {X : ∀ i, Ω i → E} {C : ℝ}
    (h : ∀ᶠ i in l, ∀ᵐ ω ∂μ i, ‖X i ω‖ ≤ C) : IsBoundedInProbabilityAlong μ X l := by
  intro ε hε
  refine ⟨|C| + 1, by positivity, ?_⟩
  filter_upwards [h] with i hi
  have hzero : μ i {ω | |C| + 1 < ‖X i ω‖} = 0 := by
    apply measure_eq_zero_iff_ae_notMem.2
    filter_upwards [hi] with ω hω
    exact not_lt_of_ge (hω.trans (by linarith [le_abs_self C]))
  rw [measureReal_def, hzero, ENNReal.toReal_zero]
  exact hε.le

/-- A family of maps with almost everywhere measurable norms on one finite measure space that is
almost surely bounded, with a random bound, is bounded in probability along every filter. The
index set may be uncountable. -/
theorem isBoundedInProbabilityAlong_of_ae_exists_forall_norm_le {α E : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] [SeminormedAddCommGroup E] {X : ι → α → E}
    (hX : ∀ i, AEMeasurable (fun ω ↦ ‖X i ω‖) ν) (h : ∀ᵐ ω ∂ν, ∃ M, ∀ i, ‖X i ω‖ ≤ M) :
    IsBoundedInProbabilityAlong (fun _ ↦ ν) X l := by
  -- It suffices to find one bound for every index.
  refine IsBoundedInProbabilityAlong.mono_left (fun ε hε ↦ ?_) le_top
  simp only [eventually_top]
  by_contra! hcon
  -- Otherwise some `X (t n)` exceeds `n + 1` with probability greater than `ε`, for each `n`.
  choose t ht using fun n : ℕ ↦ hcon (n + 1) (by positivity)
  -- `B n`: some `X (t m)` exceeds `n` in norm. These events decrease to a null set.
  let B (n : ℕ) : Set α := ⋃ m, {ω | (n : ℝ) < ‖X (t m) ω‖}
  have hB : Antitone B := fun n m hnm ω hω ↦ by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hω
    exact Set.mem_iUnion.2 ⟨i, Set.mem_ofPred.2 ((Nat.cast_le.2 hnm).trans_lt hi)⟩
  have hnull : ν (⋂ n, B n) = 0 := by
    refine measure_mono_null (fun ω hω ↦ Set.mem_ofPred.2 fun ⟨M, hM⟩ ↦ ?_) (ae_iff.1 h)
    obtain ⟨n, hn⟩ := exists_nat_gt M
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (Set.mem_iInter.1 hω n)
    exact (hM _).not_gt (hn.trans (Set.mem_ofPred.1 hi))
  have hlim := tendsto_measure_iInter_atTop (fun n ↦ .iUnion fun m ↦
    nullMeasurableSet_lt aemeasurable_const (hX (t m))) hB ⟨0, measure_ne_top ν _⟩
  rw [hnull] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  refine (ht n).not_ge (ENNReal.toReal_le_of_le_ofReal hε.le ?_)
  exact (measure_mono fun ω hω ↦ Set.mem_iUnion.2
    ⟨n, Set.mem_ofPred.2 ((lt_add_one (n : ℝ)).trans hω)⟩).trans hn.le

/-- A family that converges in probability to a constant is bounded in probability. -/
theorem TendstoInProbability.isBoundedInProbabilityAlong {E : Type*} [SeminormedAddCommGroup E]
    {X : ∀ i, Ω i → E} {c : E} (h : TendstoInProbability μ X l c) :
    IsBoundedInProbabilityAlong μ X l := by
  intro ε hε
  refine ⟨‖c‖ + 1, by positivity, ?_⟩
  filter_upwards [(tendstoInProbability_iff_dist.1 h 1 one_pos).eventually_le_const
    (ENNReal.ofReal_pos.2 hε)] with i hi
  rw [measureReal_def]
  refine ENNReal.toReal_le_of_le_ofReal hε.le ((measure_mono fun ω hω ↦ ?_).trans hi)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [norm_le_norm_add_norm_sub' (X i ω) c, dist_eq_norm (X i ω) c]

/-- For finite measures, if `X` is bounded in probability, convergence of `Y` to `c` in probability
can be checked on the events `‖X i‖ ≤ C` for each fixed `C > 0`. -/
theorem IsBoundedInProbabilityAlong.tendstoInProbability_of_tendsto_measure_norm_le {E F : Type*}
    [SeminormedAddCommGroup E] [PseudoMetricSpace F] [∀ i, IsFiniteMeasure (μ i)]
    {X : ∀ i, Ω i → E} {Y : ∀ i, Ω i → F} {c : F} (hX : IsBoundedInProbabilityAlong μ X l)
    (h : ∀ ε > 0, ∀ C > 0,
      Tendsto (fun i ↦ μ i {ω | ‖X i ω‖ ≤ C ∧ ε ≤ dist (Y i ω) c}) l (𝓝 0)) :
    TendstoInProbability μ Y l c := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  rcases eq_or_ne δ ∞ with rfl | hδtop
  · exact .of_forall fun _ ↦ le_top
  have hη : 0 < δ.toReal / 2 := half_pos (ENNReal.toReal_pos hδ.ne' hδtop)
  obtain ⟨C, hC, hXC⟩ := hX _ hη
  filter_upwards [hXC, (h ε hε C hC).eventually_le_const (ENNReal.ofReal_pos.2 hη)] with i hXi hi
  calc μ i {ω | ε ≤ dist (Y i ω) c}
      ≤ μ i {ω | C < ‖X i ω‖} + μ i {ω | ‖X i ω‖ ≤ C ∧ ε ≤ dist (Y i ω) c} :=
        (measure_mono fun ω hω ↦ or_iff_not_imp_left.2 fun hn ↦ ⟨le_of_not_gt hn, hω⟩).trans
          (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (δ.toReal / 2) + ENNReal.ofReal (δ.toReal / 2) := by
        gcongr
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal hXi
    _ = δ := by
        rw [← ENNReal.ofReal_add hη.le hη.le, add_halves, ENNReal.ofReal_toReal hδtop]

/-- **`O_P(1) · o_P(1) = o_P(1)`.** For finite measures, if `X i` is bounded in probability and
`Y i → 0` in probability, then `X i • Y i → 0` in probability. -/
theorem IsBoundedInProbabilityAlong.smul_tendstoInProbability_zero {𝕜 E : Type*}
    [SeminormedAddCommGroup 𝕜] [SeminormedAddGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]
    [∀ i, IsFiniteMeasure (μ i)]
    {X : ∀ i, Ω i → 𝕜} {Y : ∀ i, Ω i → E} (hX : IsBoundedInProbabilityAlong μ X l)
    (hY : TendstoInProbability μ Y l 0) :
    TendstoInProbability μ (fun i ω ↦ X i ω • Y i ω) l 0 := by
  refine hX.tendstoInProbability_of_tendsto_measure_norm_le fun ε hε C hC ↦ ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendstoInProbability_iff_dist.1 hY (ε / C) (div_pos hε hC)) (fun _ ↦ bot_le)
    fun i ↦ measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, div_le_iff₀' hC] at hω ⊢
  exact hω.2.trans ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hω.1 (norm_nonneg _)))

/-- For finite measures, if the continuous semilinear maps `T i` tend to `0` in probability in
operator norm and the vectors `X i` are bounded in probability, then `T i (X i) → 0` in
probability. -/
theorem TendstoInProbability.clm_apply_of_isBoundedInProbabilityAlong {𝕜 𝕜₂ E F : Type*}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜₂] {σ : 𝕜 →+* 𝕜₂} [RingHomIsometric σ]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [SeminormedAddCommGroup F] [NormedSpace 𝕜₂ F]
    [∀ i, IsFiniteMeasure (μ i)]
    {T : ∀ i, Ω i → E →SL[σ] F} {X : ∀ i, Ω i → E} (hT : TendstoInProbability μ T l 0)
    (hX : IsBoundedInProbabilityAlong μ X l) :
    TendstoInProbability μ (fun i ω ↦ T i ω (X i ω)) l 0 := by
  have hT' := hT.continuousAt_comp continuous_norm.continuousAt
  rw [norm_zero] at hT'
  have hX' : IsBoundedInProbabilityAlong μ (fun i ω ↦ ‖X i ω‖) l :=
    hX.mono (.of_forall fun _ ↦ .of_forall fun _ ↦ (norm_norm _).le)
  refine (hX'.smul_tendstoInProbability_zero hT').of_dist_le (.of_forall fun i ↦ .of_forall
    fun ω ↦ ?_)
  simpa only [dist_zero_right, smul_eq_mul, norm_mul, norm_norm, mul_comm] using
    (T i ω).le_opNorm (X i ω)

/-- If `|y| ≤ C` and `|x - y| ≥ 2 η`, then `x` and `y` are separated by two neighbouring points of
the grid `-C + k η`, where the index `k` is at most `⌊2 C / η⌋`. -/
private theorem exists_crossing_of_two_mul_le_abs_sub {C η x y : ℝ} (hη : 0 < η) (hy : |y| ≤ C)
    (hxy : 2 * η ≤ |x - y|) :
    ∃ k ∈ Finset.range (⌊2 * C / η⌋₊ + 1), (x ≤ -C + (k - 1) * η ∧ -C + k * η ≤ y) ∨
      (y ≤ -C + (k + 1) * η ∧ -C + (k + 2) * η ≤ x) := by
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have h0 : 0 ≤ (y + C) / η := div_nonneg (by linarith) hη.le
  have h1 := (le_div_iff₀ hη).1 (Nat.floor_le h0)
  have h2 := (div_lt_iff₀ hη).1 (Nat.lt_floor_add_one ((y + C) / η))
  refine ⟨⌊(y + C) / η⌋₊, Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono ?_)), ?_⟩
  · gcongr
    linarith
  · rcases le_abs.1 hxy with h | h
    · exact .inr ⟨by linarith, by linarith⟩
    · exact .inl ⟨by linarith, by linarith⟩

/-- **Crossing criterion** for convergence in probability of a difference. Let the real functions
`Y i` be bounded in probability on finite measure spaces that may vary with `i`. If for all
`s < t` the measures of the crossing events `{X i ≤ s, t ≤ Y i}` and `{Y i ≤ s, t ≤ X i}` tend to
`0`, then `X i - Y i → 0` in probability. No measurability is required, and nothing is assumed on
the boundedness of `X i`. -/
theorem IsBoundedInProbabilityAlong.tendstoInProbability_sub_of_crossing
    [∀ i, IsFiniteMeasure (μ i)] {X Y : ∀ i, Ω i → ℝ} (hY : IsBoundedInProbabilityAlong μ Y l)
    (hXY : ∀ s t, s < t → Tendsto (fun i ↦ μ i {ω | X i ω ≤ s ∧ t ≤ Y i ω}) l (𝓝 0))
    (hYX : ∀ s t, s < t → Tendsto (fun i ↦ μ i {ω | Y i ω ≤ s ∧ t ≤ X i ω}) l (𝓝 0)) :
    TendstoInProbability μ (fun i ω ↦ X i ω - Y i ω) l 0 := by
  refine hY.tendstoInProbability_of_tendsto_measure_norm_le fun ε hε C _ ↦ ?_
  have hη : 0 < ε / 2 := half_pos hε
  -- Cover `[-C, C]` by finitely many intervals of length `ε / 2`.
  let s := Finset.range (⌊2 * C / (ε / 2)⌋₊ + 1)
  let A : ℕ → ∀ i, Set (Ω i) := fun k i ↦
    {ω | X i ω ≤ -C + (k - 1) * (ε / 2) ∧ -C + k * (ε / 2) ≤ Y i ω}
  let B : ℕ → ∀ i, Set (Ω i) := fun k i ↦
    {ω | Y i ω ≤ -C + (k + 1) * (ε / 2) ∧ -C + (k + 2) * (ε / 2) ≤ X i ω}
  have hsum : Tendsto (fun i ↦ ∑ k ∈ s, (μ i (A k i) + μ i (B k i))) l (𝓝 0) := by
    simpa only [add_zero, Finset.sum_const_zero] using tendsto_finsetSum s fun k _ ↦
      (hXY (-C + (k - 1) * (ε / 2)) (-C + k * (ε / 2)) (by linarith)).add
        (hYX (-C + (k + 1) * (ε / 2)) (-C + (k + 2) * (ε / 2)) (by linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun i ↦ ?_
  have hcover : {ω | ‖Y i ω‖ ≤ C ∧ ε ≤ dist (X i ω - Y i ω) 0} ⊆
      ⋃ k ∈ s, (A k i ∪ B k i) := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion₂, dist_zero_right,
      Real.norm_eq_abs] at hω ⊢
    obtain ⟨k, hk, h⟩ := exists_crossing_of_two_mul_le_abs_sub hη hω.1
      (by rw [mul_div_cancel₀ ε two_ne_zero]; exact hω.2)
    exact ⟨k, hk, h⟩
  exact (measure_mono hcover).trans <| (measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun _ _ ↦ measure_union_le _ _)

/-- **Coordinatewise convergence in probability.** A family of random elements of a finite
product of pseudometric spaces, with the sup metric, converges in probability to `c` exactly when
each coordinate converges in probability to the matching coordinate of `c`. -/
theorem tendstoInProbability_pi_iff {κ : Type*} [Fintype κ] {E : κ → Type*}
    [∀ j, PseudoMetricSpace (E j)] {X : ∀ i, Ω i → ∀ j, E j} {c : ∀ j, E j} :
    TendstoInProbability μ X l c ↔ ∀ j, TendstoInProbability μ (fun i ω ↦ X i ω j) l (c j) := by
  refine ⟨fun h j ↦ h.continuousAt_comp (continuous_apply j).continuousAt, fun h ↦ ?_⟩
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ?_
  have hsum := tendsto_finsetSum Finset.univ fun j _ ↦ tendstoInProbability_iff_dist.1 (h j) ε hε
  rw [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ ↦ bot_le)
    fun i ↦ (measure_mono fun ω hω ↦ ?_).trans (measure_iUnion_fintype_le _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
  by_contra! hlt
  exact (not_lt.2 hω) ((dist_pi_lt_iff hε).2 hlt)

/-- **Coordinatewise convergence in probability in `PiLp`**, for instance in
`EuclideanSpace ℝ (Fin k) = PiLp 2 (fun _ ↦ ℝ)`: a family of random vectors converges in
probability to `c` exactly when each coordinate converges in probability to the matching
coordinate of `c`. -/
theorem tendstoInProbability_piLp_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {κ : Type*} [Fintype κ]
    {E : κ → Type*} [∀ j, PseudoMetricSpace (E j)] {X : ∀ i, Ω i → PiLp p E} {c : PiLp p E} :
    TendstoInProbability μ X l c ↔ ∀ j, TendstoInProbability μ (fun i ω ↦ X i ω j) l (c j) := by
  refine Iff.trans ⟨fun h ↦ h.continuousAt_comp (PiLp.continuous_ofLp p E).continuousAt,
    fun h ↦ ?_⟩ tendstoInProbability_pi_iff
  simpa only [WithLp.toLp_ofLp] using h.continuousAt_comp (PiLp.continuous_toLp p E).continuousAt

section Linearization

open scoped NNReal

variable [∀ i, IsFiniteMeasure (μ i)]
  {E F : Type*} [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]
  {u : ∀ i, Ω i → E} {G : ∀ i, Ω i → F}

/-- If `V u + G = o_P(1 + ‖u‖)` with `‖x‖ ≤ K₀ * ‖V x‖` for all `x` and `G` bounded
in probability, then `u` is bounded in probability. -/
theorem isBoundedInProbabilityAlong_of_inv_one_add_norm_smul
    (V : E → F) {K₀ : ℝ≥0} (hV : ∀ x, ‖x‖ ≤ K₀ * ‖V x‖)
    (hG : IsBoundedInProbabilityAlong μ G l)
    (h : TendstoInProbability μ (fun i ω ↦ (1 + ‖u i ω‖)⁻¹ • (V (u i ω) + G i ω)) l 0) :
    IsBoundedInProbabilityAlong μ u l := by
  refine isBoundedInProbabilityAlong_iff.2 fun ε hε ↦ ?_
  obtain ⟨C, hC, hGC⟩ := isBoundedInProbabilityAlong_iff.1 hG (ε / 2) (half_pos hε)
  set K := (K₀ : ℝ) + 1
  have hK : 0 < K := by positivity
  have hev := (tendstoInProbability_iff_dist.1 h (2 * K)⁻¹ (by positivity)).eventually_le_const
    (ENNReal.ofReal_pos.2 (half_pos hε))
  refine ⟨1 + 2 * K * C, by positivity, ?_⟩
  filter_upwards [hGC, hev] with i h₁ h₂
  calc (μ i).real {ω | 1 + 2 * K * C < ‖u i ω‖}
      ≤ (μ i).real ({ω | C < ‖G i ω‖} ∪
          {ω | (2 * K)⁻¹ ≤ dist ((1 + ‖u i ω‖)⁻¹ • (V (u i ω) + G i ω)) 0}) := by
        refine measureReal_mono fun ω hω ↦ ?_
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le, dist_zero_right,
          norm_smul, norm_inv] at hnot hω
        obtain ⟨hg, hs⟩ := hnot
        have hpos : 0 < 1 + ‖u i ω‖ := by positivity
        rw [Real.norm_of_nonneg hpos.le, inv_mul_lt_iff₀ hpos, ← div_eq_mul_inv,
          lt_div_iff₀ (by positivity)] at hs
        have hu : ‖u i ω‖ ≤ K * (‖V (u i ω) + G i ω‖ + ‖G i ω‖) := by
          refine (hV (u i ω)).trans ?_
          gcongr
          · exact le_add_of_nonneg_right zero_le_one
          · exact norm_le_add_norm_add _ _
        nlinarith [mul_le_mul_of_nonneg_left hg hK.le]
    _ ≤ ε / 2 + ε / 2 := (measureReal_union_le _ _).trans
        (add_le_add h₁ (ENNReal.toReal_le_of_le_ofReal (half_pos hε).le h₂))
    _ = ε := add_halves ε

variable [NormedSpace ℝ E]

/-- **Solving a linearized equation.** Let `V` be an invertible continuous linear map and let `G` be
bounded in probability. If `(1 + ‖u‖)⁻¹ (V u + G) → 0` in probability, then `u + V⁻¹ G → 0` in
probability. The hypotheses also imply boundedness in probability of `u`. -/
theorem _root_.ContinuousLinearEquiv.tendstoInProbability_add_symm_of_inv_one_add_norm_smul
    (V : E ≃L[ℝ] F)
    (hG : IsBoundedInProbabilityAlong μ G l)
    (h : TendstoInProbability μ (fun i ω ↦ (1 + ‖u i ω‖)⁻¹ • (V (u i ω) + G i ω)) l 0) :
    TendstoInProbability μ (fun i ω ↦ u i ω + V.symm (G i ω)) l 0 := by
  have hu := isBoundedInProbabilityAlong_of_inv_one_add_norm_smul V
    ((V : E →L[ℝ] F).bound_of_antilipschitz
      (V.symm.lipschitzWith.to_rightInverse V.left_inv)) hG h
  have hu' : IsBoundedInProbabilityAlong μ (fun i ω ↦ 1 + ‖u i ω‖) l :=
    (isBoundedInProbabilityAlong_of_norm_le (C := 1) (.of_forall fun _ ↦ .of_forall fun _ ↦
      norm_one.le)).add (hu.mono (.of_forall fun _ ↦ .of_forall fun _ ↦ (norm_norm _).le))
  have hVu := (hu'.smul_tendstoInProbability_zero h).continuousAt_comp
    V.symm.continuous.continuousAt
  rw [map_zero] at hVu
  refine hVu.of_dist_le (.of_forall fun i ↦ .of_forall fun ω ↦ le_of_eq ?_)
  rw [smul_inv_smul₀ (by positivity), map_add, V.symm_apply_apply]

end Linearization

end TauCeti
