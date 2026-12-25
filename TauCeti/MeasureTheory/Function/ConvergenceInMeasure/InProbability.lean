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
`TauCeti.IsBoundedInProbabilityAlong μ X l`, and the algebra of the two notions. No
measurability of the maps `X i` is assumed: all sets are measured by the outer measure.

## Main definitions

* `TauCeti.IsBoundedInProbabilityAlong μ X l`: for every `ε > 0` there is `C > 0` with
  `μ i {ω | C < ‖X i ω‖} ≤ ε` eventually along `l`. The measure of the set is read by
  `Measure.real`, so the condition says nothing where that measure is infinite.

## Main results

* `TauCeti.TendstoInProbability.of_dist_le`: domination by a family that converges in probability.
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
* `TauCeti.IsBoundedInProbabilityAlong.smul_tendstoInProbability_zero`: for finite measures, a
  family bounded in probability times a family tending to `0` in probability tends to `0` in
  probability.
* `TauCeti.tendstoInProbability_pi_iff`, `TauCeti.tendstoInProbability_piLp_iff`: in a finite
  product, and in `PiLp` such as `EuclideanSpace ℝ (Fin k)`, convergence in probability is
  coordinatewise.

## References

* A. W. van der Vaart, *Asymptotic Statistics*, Cambridge University Press, 1998: §2.2,
  pp. 12–13.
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

/-- **`O_P(1) · o_P(1) = o_P(1)`.** For finite measures, if `X i` is bounded in probability and
`Y i → 0` in probability, then `X i • Y i → 0` in probability. -/
theorem IsBoundedInProbabilityAlong.smul_tendstoInProbability_zero {𝕜 E : Type*}
    [SeminormedAddCommGroup 𝕜] [SeminormedAddGroup E] [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E]
    [∀ i, IsFiniteMeasure (μ i)]
    {X : ∀ i, Ω i → 𝕜} {Y : ∀ i, Ω i → E} (hX : IsBoundedInProbabilityAlong μ X l)
    (hY : TendstoInProbability μ Y l 0) :
    TendstoInProbability μ (fun i ω ↦ X i ω • Y i ω) l 0 := by
  refine tendstoInProbability_iff_dist.2 fun ε hε ↦ ENNReal.tendsto_nhds_zero.2 fun δ hδ ↦ ?_
  rcases eq_or_ne δ ∞ with rfl | hδtop
  · exact .of_forall fun _ ↦ le_top
  have hη : 0 < δ.toReal / 2 := half_pos (ENNReal.toReal_pos hδ.ne' hδtop)
  obtain ⟨C, hC, hXC⟩ := hX _ hη
  filter_upwards [hXC, (tendstoInProbability_iff_dist.1 hY (ε / C)
    (div_pos hε hC)).eventually_le_const (ENNReal.ofReal_pos.2 hη)] with i hXi hYi
  have hsub : {ω | ε ≤ dist (X i ω • Y i ω) 0} ⊆
      {ω | C < ‖X i ω‖} ∪ {ω | ε / C ≤ dist (Y i ω) 0} := fun ω hω ↦ by
    simp only [Set.mem_union, Set.mem_ofPred_eq, dist_zero_right] at hω ⊢
    by_contra! hcon
    have h1 : ‖X i ω • Y i ω‖ ≤ C * ‖Y i ω‖ :=
      (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right hcon.1 (norm_nonneg _))
    have h2 : C * ‖Y i ω‖ < ε := by
      rw [lt_div_iff₀' hC] at hcon
      exact hcon.2
    linarith
  calc μ i {ω | ε ≤ dist (X i ω • Y i ω) 0}
      ≤ μ i {ω | C < ‖X i ω‖} + μ i {ω | ε / C ≤ dist (Y i ω) 0} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (δ.toReal / 2) + ENNReal.ofReal (δ.toReal / 2) := by
        gcongr
        rw [← ofReal_measureReal]
        exact ENNReal.ofReal_le_ofReal hXi
    _ = δ := by
        rw [← ENNReal.ofReal_add hη.le hη.le, add_halves, ENNReal.ofReal_toReal hδtop]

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

end TauCeti
