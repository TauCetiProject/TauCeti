/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Ergodic.Action.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Basic
public import TauCeti.Dynamics.Entropy.Pressure.Flow.LowerGibbs
public import TauCeti.Dynamics.Expansive.Flow.Basic
public import TauCeti.Dynamics.Flow.BowenProperty
import TauCeti.Dynamics.Entropy.Pressure.Equilibrium.Basic
import TauCeti.Dynamics.Entropy.Pressure.Flow.Bowen.Property
import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Convex
import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Expansive
import TauCeti.Dynamics.Entropy.Pressure.Gibbs.Unique
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Iterate
import TauCeti.Dynamics.Expansive.Flow.Entropy
import TauCeti.Dynamics.TopologicalEntropy.AdaptedLabel

/-!
# Uniqueness of equilibrium states of expansive flows with a lower Gibbs measure

Let `g` be a Bowen–Walters expansive flow on a compact metric space, `F` a continuous potential with
the flow Bowen property, and `μ` a flow-invariant probability with the lower Gibbs property for `F`
at arbitrarily small scales. Bowen's argument shows that the free energy `h_ν(g¹) + ∫ F dν` of every
flow-invariant probability `ν` singular to `μ` is strictly less than the pressure `P(F)`.
Consequently every equilibrium state of `F` is absolutely continuous with respect to `μ`, and if
`μ` is ergodic for the flow it is the unique equilibrium state. Only the lower Gibbs bound is
used.

## Main results

* `IsExpansiveFlow.measureEntropy_add_integral_lt_flowTopologicalPressure_of_mutuallySingular`:
  Bowen's inequality for flow-invariant probabilities singular to `μ`.
* `IsExpansiveFlow.absolutelyContinuous_of_isFlowEquilibriumState`: equilibrium states are
  absolutely continuous with respect to `μ`.
* `IsExpansiveFlow.isFlowEquilibriumState_iff_eq`,
  `IsExpansiveFlow.existsUnique_isFlowEquilibriumState`: if `μ` is ergodic for the flow,
  it is the unique equilibrium state.

The argument runs for the time-one map `g¹` with the dynamical pseudometric
`Flow.dynamicalPseudoMetricSpace g 1`, for which the Bowen balls of `g¹` over `n ≥ 1` steps are the
Bowen balls of the flow over the time `n`. It is the argument for expansive homeomorphisms,
`TauCeti.measureEntropy_add_integral_lt_topologicalPressure_of_forall_exists_label`, except that
orbits that stay close are only close up to a short shift along the flow. The sets that separate
`ν` from `μ` are therefore taken invariant under the flow
(`Flow.exists_measurableSet_forall_preimage_eq_of_mutuallySingular`), so that they contain the
short orbit segments that contain the two-sided Bowen balls of an expansive flow
(`TauCeti.IsExpansiveFlow.exists_twoSidedBowenBall_subset`).

## References

* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974),
  193–202, the proof of uniqueness in Theorem 1.
* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803, §4.
-/

public section

open Dynamics Flow MeasureTheory Set Real
open scoped ENNReal

namespace TauCeti

variable {X : Type*} [MetricSpace X] {g : Flow ℝ X} {F : C(X, ℝ)}

/-- Two points whose images under the time-one map stay `ε`-close for the dynamical distance over
the horizon `1` during `n ≥ 1` steps stay `ε`-close under the flow during the time `n`. -/
private theorem dist_apply_lt_of_forall_dynamicalDistance_lt {ε : ℝ} (hε : 0 < ε) {n : ℕ}
    (hn : 0 < n) {y z : X} (h : ∀ k < n, g.dynamicalDistance 1 ((g 1)^[k] y) ((g 1)^[k] z) < ε) :
    ∀ s ∈ Icc (0 : ℝ) n, dist (g s y) (g s z) < ε := by
  have hyz : (y, z) ∈ dynEntourage (g 1) (g.flowBowenEntourage {p | dist p.1 p.2 < ε} 1) n :=
    mem_dynEntourage.2 fun k hk ↦ (g.mem_flowBowenEntourage_iff_dynamicalDistance_lt hε).2 (h k hk)
  rw [g.dynEntourage_flowBowenEntourage_eq _ hn, mul_one] at hyz
  exact g.mem_flowBowenEntourage_iff.1 hyz

/-- Suppose that every point `δ`-close under the flow during `[-m, m]` to a point of `K` lies in
`U`. If the fibers of a label stay `δ`-close under the flow during `[0, n]`, with `2 m ≤ n`, then
some union of fibers lies between `g m ⁻¹' K` and `g m ⁻¹' U`. -/
private theorem exists_finset_preimage_subset {K U : Set X} {δ : ℝ} {m n : ℕ} (hmn : 2 * m ≤ n)
    (hm : ∀ x ∈ K, ∀ y, (∀ s ∈ Icc (-(m : ℝ)) m, dist (g s x) (g s y) ≤ δ) → y ∈ U)
    {ι : Type*} [Finite ι] (ℓ : X → ι)
    (hℓ : ∀ y z, ℓ y = ℓ z → ∀ s ∈ Icc (0 : ℝ) n, dist (g s y) (g s z) ≤ δ) :
    ∃ J : Finset ι, g m ⁻¹' K ⊆ ℓ ⁻¹' J ∧ ℓ ⁻¹' J ⊆ g m ⁻¹' U := by
  -- Take the fibers that meet `g m ⁻¹' K`.
  refine ⟨(toFinite (ℓ '' (g m ⁻¹' K))).toFinset, ?_⟩
  rw [Finite.coe_toFinset]
  refine ⟨subset_preimage_image _ _, fun y hy ↦ ?_⟩
  obtain ⟨z, hz, hzy⟩ := hy
  refine hm _ hz _ fun s hs ↦ ?_
  rw [← g.map_add, ← g.map_add]
  have hmn' : (2 * m : ℝ) ≤ n := by exact_mod_cast hmn
  exact hℓ z y hzy _ ⟨by linarith [hs.1], by linarith [hs.2]⟩

variable [MeasurableSpace X]

/-- The lower Gibbs bound of a flow, at integer times, as a lower Gibbs bound for the time-one map
and the time-one potential, with Bowen balls of the dynamical distance over the horizon `1`. -/
private theorem inv_mul_exp_le_measureReal_ball_dynEntourage_of_hasLowerGibbsProperty
    {μ : ProbabilityMeasure X} {r K : ℝ} (h : HasLowerGibbsProperty g F μ r K) (hr : 0 < r)
    (x : X) {n : ℕ} (hn : 1 ≤ n) :
    K⁻¹ * exp (-(n * (topologicalPressure (g 1) (flowTimeOnePotential g F)).toReal) +
        birkhoffSum (g 1) (flowTimeOnePotential g F) n x) ≤
      (μ : Measure X).real
        ((dynEntourage (g 1) {p | g.dynamicalDistance 1 p.1 p.2 < r} n).ball x) := by
  have hU : {p : X × X | g.dynamicalDistance 1 p.1 p.2 < r} =
      g.flowBowenEntourage {p | dist p.1 p.2 < r} 1 := by
    ext p
    exact (g.mem_flowBowenEntourage_iff_dynamicalDistance_lt hr).symm
  have hball := h.inv_le x n (Nat.cast_nonneg n)
  rw [hU, g.dynEntourage_flowBowenEntourage_eq _ (by omega), mul_one,
    birkhoffSum_flowTimeOnePotential, ← flowTopologicalPressure_def]
  set b := n * (flowTopologicalPressure g F).toReal - ∫ s in (0 : ℝ)..n, F (g s x)
  calc K⁻¹ * exp (-(n * (flowTopologicalPressure g F).toReal) + ∫ s in (0 : ℝ)..n, F (g s x))
      = K⁻¹ * exp (-b) := by congr 2; ring
    _ ≤ _ * exp b * exp (-b) := mul_le_mul_of_nonneg_right hball (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

/-- For a flow-invariant probability `ν` and a label `ℓ` computing the entropy of the time-`n` map,
`n h_ν(g 1) ≤ H_ν(ℓ)`. -/
private theorem natCast_mul_measureEntropy_le_countablePartitionEntropy {ν : ProbabilityMeasure X}
    (hν : ν ∈ flowInvariantProbabilities g) {n N : ℕ} {ℓ : X → Fin N}
    (h : measureEntropy (ν : Measure X) (g n) = partitionEntropyRate (ν : Measure X) (g n) ℓ) :
    n * measureEntropy (ν : Measure X) (g 1) ≤ countablePartitionEntropy (ν : Measure X) ℓ := by
  have hgn : g n = (g 1)^[n] := by rw [← g.map_nsmul, nsmul_one]
  rw [← measureEntropy_iterate (mem_flowInvariantProbabilities.1 hν 1), ← hgn, h]
  exact partitionEntropyRate_le _ _ _

variable [CompactSpace X] [BorelSpace X]

/-- Let `ν` and `μ` be mutually singular flow-invariant probabilities, and `δ` a radius whose
two-sided Bowen balls lie in the orbit segments over `[-1, 1]`. For every `c > 0` there are a
measurable set `K` of `ν`-mass at least `1 / 2`, a measurable set `U` of `μ`-mass at most `c`, and a
time `m` such that every point `δ`-close during `[-m, m]` to a point of `K` lies in `U`. -/
private theorem exists_forall_mem_of_mutuallySingular {μ ν : ProbabilityMeasure X}
    (hμ : μ ∈ flowInvariantProbabilities g) (hν : ν ∈ flowInvariantProbabilities g)
    (hνμ : (ν : Measure X) ⟂ₘ μ) {δ : ℝ}
    (hδ : ∀ x, g.twoSidedBowenBall x δ ⊆ (fun u ↦ g u x) '' Icc (-1) 1) {c : ℝ} (hc : 0 < c) :
    ∃ (K U : Set X) (m : ℕ), MeasurableSet K ∧ MeasurableSet U ∧
      2⁻¹ ≤ (ν : Measure X).real K ∧ (μ : Measure X).real U ≤ c ∧
      ∀ x ∈ K, ∀ y, (∀ s ∈ Icc (-(m : ℝ)) m, dist (g s x) (g s y) ≤ δ) → y ∈ U := by
  -- A flow-invariant set `Nᶜ` of full `ν`-mass and zero `μ`-mass, and a compact `K ⊆ Nᶜ`.
  obtain ⟨N, hN, hNinv, hνN, hμN⟩ := g.exists_measurableSet_forall_preimage_eq_of_mutuallySingular
    (mem_flowInvariantProbabilities.1 hν) (mem_flowInvariantProbabilities.1 hμ) hνμ
  obtain ⟨K, hKN, hKc, hνK⟩ := hN.compl.exists_isCompact_lt_add (μ := (ν : Measure X))
    (measure_ne_top _ _) (ε := 2⁻¹) (by norm_num)
  -- The orbit segments over `[-1, 1]` through `K` form a compact `μ`-null set, inside an open `U`
  -- of `μ`-mass less than `c`.
  have hL : IsCompact ((fun p : ℝ × X ↦ g p.1 p.2) '' (Icc (-1) 1 ×ˢ K)) :=
    (isCompact_Icc.prod hKc).image (g.continuous continuous_fst continuous_snd)
  have hLN : (fun p : ℝ × X ↦ g p.1 p.2) '' (Icc (-1) 1 ×ˢ K) ⊆ Nᶜ := by
    rintro _ ⟨p, hp, rfl⟩
    have h := hKN hp.2
    rwa [← hNinv p.1] at h
  obtain ⟨U, hLU, hUo, hμU⟩ := hL.exists_isOpen_lt_of_lt (μ := (μ : Measure X))
    (ENNReal.ofReal c) ((measure_mono_null hLN hμN).trans_lt (ENNReal.ofReal_pos.2 hc))
  obtain ⟨m, hm⟩ := g.exists_forall_mem_of_twoSidedBowenBall_subset hKc hUo fun x hx y hy ↦ by
    obtain ⟨u, hu, rfl⟩ := hδ x hy
    exact hLU ⟨(u, x), ⟨hu, hx⟩, rfl⟩
  refine ⟨K, U, m, hKc.isClosed.measurableSet, hUo.measurableSet, ?_,
    ENNReal.toReal_le_of_le_ofReal hc.le hμU.le, hm⟩
  rw [measure_compl hN (measure_ne_top _ _), hνN, measure_univ, tsub_zero,
    ← ENNReal.inv_two_add_inv_two, ENNReal.add_lt_add_iff_right (by simp)] at hνK
  simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top _ K) hνK.le

/-- Bowen's inequality for the time-one map of an expansive flow and the time-one potential. -/
private theorem measureEntropy_add_integral_lt_topologicalPressure_timeOne (hg : IsExpansiveFlow g)
    (hF : HasFlowBowenProperty g F) {μ : ProbabilityMeasure X}
    (hμ : ∀ δ > 0, ∃ ε < δ, ∃ K, HasLowerGibbsProperty g F μ ε K) {ν : ProbabilityMeasure X}
    (hν : ν ∈ flowInvariantProbabilities g) (hνμ : (ν : Measure X) ⟂ₘ μ) :
    (measureEntropy (ν : Measure X) (g 1) : EReal) +
        ∫ x, flowTimeOnePotential g F x ∂(ν : Measure X) <
      topologicalPressure (g 1) (flowTimeOnePotential g F) := by
  have hνT := mem_flowInvariantProbabilities.1 hν
  -- The scales: partitions computing entropy, two-sided Bowen balls in orbit segments, the Bowen
  -- property, and a lower Gibbs bound at a scale `r` below all of them.
  obtain ⟨εE, hεE, hE⟩ := hg.exists_measureEntropy_eq_partitionEntropyRate
  obtain ⟨δ, hδ, hδsub⟩ := hg.exists_twoSidedBowenBall_subset one_pos
  obtain ⟨εB, hεB, KB, -, hB⟩ := (@hasBowenProperty_iff X (g.dynamicalPseudoMetricSpace 1) _ _).1
    hF.hasBowenProperty_flowTimeOnePotential
  obtain ⟨r, hrlt, KG, hG⟩ := hμ (min (min εE δ) εB / 4) (by positivity)
  have hr : 0 < r := hG.scale_pos
  have hrE : 4 * r ≤ εE := by linarith [min_le_left (min εE δ) εB, min_le_left εE δ]
  have hrδ : 4 * r ≤ δ := by linarith [min_le_left (min εE δ) εB, min_le_right εE δ]
  have hrB : 2 * r ≤ εB := by linarith [min_le_right (min εE δ) εB]
  -- Bowen's argument for the time-one map, with the dynamical pseudometric over the horizon `1`.
  have key := @measureEntropy_add_integral_lt_topologicalPressure_of_forall_exists_label X
    (g.dynamicalPseudoMetricSpace 1) _ _ _ (g 1) ⟨_, continuous_flowTimeOnePotential g F⟩ μ ν _ _
    (hνT 1) (hg.coverEntropy_lt_top 1) r KB KG hG.const_pos
  simp only [g.dist_dynamicalPseudoMetricSpace 1, abs_one, ContinuousMap.coe_mk] at key hB
  refine key (fun n x y hxy ↦ hB n fun j hj ↦ (hxy j hj).trans hrB)
    (fun x n hn ↦ inv_mul_exp_le_measureReal_ball_dynEntourage_of_hasLowerGibbsProperty hG hr x hn)
    fun c hc ↦ ?_
  obtain ⟨K, U, m, hKm, hUm, hνK, hμU, hm⟩ :=
    exists_forall_mem_of_mutuallySingular hG.mem_flowInvariantProbabilities hν hνμ hδsub hc
  -- An adapted label of length `n = 2 m + 1`; its fibers stay `4 r`-close under the flow.
  set n := 2 * m + 1 with hn
  obtain ⟨N, x, ℓ, hℓ, hsub, hmem⟩ := @exists_measurable_label_ball_dynEntourage X
    (g.dynamicalPseudoMetricSpace 1) (g 1) _ _ _ (g.continuous_toFun 1) r hr n
  have hclose (y z : X) (hyz : ℓ y = ℓ z) : ∀ s ∈ Icc (0 : ℝ) n, dist (g s y) (g s z) < 4 * r := by
    refine dist_apply_lt_of_forall_dynamicalDistance_lt (by positivity) (by omega) fun k hk ↦ ?_
    have := @dist_iterate_lt_of_label_eq X (g.dynamicalPseudoMetricSpace 1) (g 1) _ r n x ℓ hmem
      y z hyz k hk
    simpa only [g.dist_dynamicalPseudoMetricSpace 1, abs_one] using this
  simp only [g.dist_dynamicalPseudoMetricSpace 1, abs_one] at hsub hmem
  obtain ⟨J, hKJ, hJU⟩ := exists_finset_preimage_subset (by omega : 2 * m ≤ n) hm ℓ
    fun y z hyz s hs ↦ (hclose y z hyz s hs).le.trans hrδ
  refine ⟨n, by omega, N, x, ℓ, hℓ, natCast_mul_measureEntropy_le_countablePartitionEntropy hν
    (hE n _ (hνT n) ℓ hℓ (countablePartitionEntropy_ne_top _ _) fun y z hyz ↦ ?_), hsub, hmem, J,
    ?_, ?_⟩
  · rw [Nat.abs_cast]
    exact (g.dynamicalDistance_le_iff (by positivity)).2 fun s hs ↦
      (hclose y z hyz s hs).le.trans hrE
  · rw [← (hνT m).measureReal_preimage hKm.nullMeasurableSet] at hνK
    exact hνK.trans (measureReal_mono hKJ)
  · rw [← (mem_flowInvariantProbabilities.1 hG.mem_flowInvariantProbabilities
      m).measureReal_preimage hUm.nullMeasurableSet] at hμU
    exact (measureReal_mono hJU).trans hμU

/-- **Bowen's inequality for singular measures of expansive flows.** Let `g` be a Bowen–Walters
expansive flow on a compact metric space, `F` a continuous potential with the flow Bowen property,
and `μ` a probability with the lower Gibbs property for `F` at arbitrarily small scales. Every
flow-invariant probability `ν` singular to `μ` has free energy `h_ν(g¹) + ∫ F dν` strictly below
the pressure of `F`. In particular `ν` is not an equilibrium state of `F`. -/
theorem IsExpansiveFlow.measureEntropy_add_integral_lt_flowTopologicalPressure_of_mutuallySingular
    (hg : IsExpansiveFlow g) (hF : HasFlowBowenProperty g F) {μ : ProbabilityMeasure X}
    (hμ : ∀ δ > 0, ∃ ε < δ, ∃ K, HasLowerGibbsProperty g F μ ε K) {ν : ProbabilityMeasure X}
    (hν : ν ∈ flowInvariantProbabilities g) (hνμ : (ν : Measure X) ⟂ₘ μ) :
    (measureEntropy (ν : Measure X) (g 1) : EReal) + ∫ x, F x ∂(ν : Measure X) <
      flowTopologicalPressure g F := by
  -- Along a flow-invariant probability, the time-one potential has the integral of `F`.
  have hint := g.integral_flowAverage_eq_integral_intervalIntegral F ν
  rw [g.flowAverage_eq_self_of_mem hν] at hint
  rw [flowTopologicalPressure_def, hint, ← funext (flowTimeOnePotential_def g F)]
  exact measureEntropy_add_integral_lt_topologicalPressure_timeOne hg hF hμ hν hνμ

/-- **Equilibrium states of an expansive flow are absolutely continuous with respect to a lower
Gibbs measure.** Let `g` be a Bowen–Walters expansive flow on a compact metric space, `F` a
continuous potential with the flow Bowen property, and `μ` a probability with the lower Gibbs
property for `F` at arbitrarily small scales. Every equilibrium state of `F` is absolutely
continuous with respect to `μ`. -/
theorem IsExpansiveFlow.absolutelyContinuous_of_isFlowEquilibriumState (hg : IsExpansiveFlow g)
    (hF : HasFlowBowenProperty g F) {μ : ProbabilityMeasure X}
    (hμ : ∀ δ > 0, ∃ ε < δ, ∃ K, HasLowerGibbsProperty g F μ ε K) {ν : ProbabilityMeasure X}
    (hν : IsFlowEquilibriumState g F ν) : (ν : Measure X) ≪ μ := by
  obtain ⟨_, -, _, hG⟩ := hμ 1 one_pos
  exact hν.absolutelyContinuous_of_mutuallySingular_lt (hg.coverEntropy_lt_top 1)
    (mem_flowInvariantProbabilities.1 hG.mem_flowInvariantProbabilities) fun _ hρ hρμ ↦
      hg.measureEntropy_add_integral_lt_flowTopologicalPressure_of_mutuallySingular hF hμ hρ hρμ

/-- **An ergodic lower Gibbs measure is the only equilibrium state.** Let `g` be a Bowen–Walters
expansive flow on a compact metric space, `F` a continuous potential with the flow Bowen property,
and `μ` a probability ergodic for the flow with the lower Gibbs property for `F` at arbitrarily
small scales. Then the equilibrium states of `F` are exactly `μ`. -/
theorem IsExpansiveFlow.isFlowEquilibriumState_iff_eq (hg : IsExpansiveFlow g)
    (hF : HasFlowBowenProperty g F) {μ : ProbabilityMeasure X}
    (hμ : ∀ δ > 0, ∃ ε < δ, ∃ K, HasLowerGibbsProperty g F μ ε K)
    (hμe : @ErgodicVAdd ℝ X g.toAddAction.toVAdd _ (μ : Measure X)) {ν : ProbabilityMeasure X} :
    IsFlowEquilibriumState g F ν ↔ ν = μ :=
  have : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  isFlowEquilibriumState_iff_eq_of_ergodicVAdd hμe (hg.exists_isFlowEquilibriumState F)
    fun _ hη ↦ hg.absolutelyContinuous_of_isFlowEquilibriumState hF hμ hη

/-- **Uniqueness of the equilibrium state of an expansive flow.** For a Bowen–Walters expansive
flow on a compact metric space, a continuous potential with the flow Bowen property that has a
probability ergodic for the flow with the lower Gibbs property at arbitrarily small scales has
exactly one equilibrium state. -/
theorem IsExpansiveFlow.existsUnique_isFlowEquilibriumState (hg : IsExpansiveFlow g)
    (hF : HasFlowBowenProperty g F) {μ : ProbabilityMeasure X}
    (hμ : ∀ δ > 0, ∃ ε < δ, ∃ K, HasLowerGibbsProperty g F μ ε K)
    (hμe : @ErgodicVAdd ℝ X g.toAddAction.toVAdd _ (μ : Measure X)) :
    ∃! ν, IsFlowEquilibriumState g F ν :=
  ⟨μ, (hg.isFlowEquilibriumState_iff_eq hF hμ hμe).2 rfl,
    fun _ hν ↦ (hg.isFlowEquilibriumState_iff_eq hF hμ hμe).1 hν⟩

end TauCeti
