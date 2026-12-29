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
import Mathlib.Dynamics.Ergodic.RadonNikodym
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Compact
import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Convex
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Ergodic.MeasureEntropy.EntropyExpansive
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Flow.Basic
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
import TauCeti.Dynamics.Expansive.Flow.BowenBall
import TauCeti.Dynamics.Expansive.Flow.Entropy
import TauCeti.Dynamics.Flow.InvariantProbabilities.Extreme
import TauCeti.Dynamics.TopologicalEntropy.AdaptedLabel
import TauCeti.InformationTheory.LabelEntropy.Weighted
import TauCeti.InformationTheory.PartitionEntropy.Finite
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Flow equilibrium states are absolutely continuous with respect to a lower Gibbs measure

Let `g` be a Bowen–Walters expansive flow on a compact metric space `X`, `F` a continuous
potential with the flow Bowen property, and `μ` a flow-invariant probability satisfying the lower
Gibbs property at a small enough scale `r`. Bowen's argument, adapted to flows, shows that the free
energy `h_ν(g 1) + ∫ F dν` of every flow-invariant probability `ν` singular to `μ` is strictly
below the flow pressure `P_g(F)`
(`Flow.HasLowerGibbsProperty.measureEntropy_add_integral_lt_flowTopologicalPressure_of_mutuallySingular`,
with the expansive-flow wrappers in `TauCeti.IsExpansiveFlow`).

The proof follows the map argument of `TauCeti.Dynamics.Entropy.Pressure.Gibbs.Unique`, using
labels adapted to flow Bowen balls (`Flow.exists_measurable_label_ball_flowBowenEntourage`). By
entropy-expansiveness of the time-`n` map for `g.dynamicalPseudoMetricSpace n`, the entropy of
such a label is at least `n h_ν(g 1)`; the flow Bowen property controls the orbit integrals on each
atom; and the lower Gibbs bound controls the atom weights. Because `ν` and `μ` are flow-invariant
and mutually singular, a strictly flow-invariant measurable set separates them
(`Flow.exists_measurableSet_preimage_eq_of_mutuallySingular`). Its compact inner approximation `K`,
thickened along a compact set of times `K_t` containing the two-sided Bowen balls of radius `4 * r`,
stays null for `μ` and is covered by an open set `U` of arbitrarily small `μ`-mass. The
finite-time window of expansiveness then places the union of adapted-label atoms meeting `g m ⁻¹' K`
inside `g m ⁻¹' U`, and the weighted counting estimate
(`TauCeti.labelEntropy_add_integral_le_log_add_mul_log`) rules out attaining the pressure.

Consequently every flow equilibrium state is absolutely continuous with respect to `μ`
(`Flow.HasLowerGibbsProperty.absolutelyContinuous_of_isFlowEquilibriumState`), and a flow-ergodic
lower Gibbs measure is the unique equilibrium state of `F`
(`Flow.HasLowerGibbsProperty.isFlowEquilibriumState_iff_eq`,
`Flow.HasLowerGibbsProperty.existsUnique_isFlowEquilibriumState`).

## References

* R. Bowen, *Some systems with unique equilibrium states*, Math. Systems Theory 8 (1974),
  193–202, the uniqueness argument in Theorem 1.
* R. Bowen and D. Ruelle, *The ergodic theory of Axiom A flows*, Invent. Math. 29 (1975),
  181–202.
* V. Climenhaga and D. J. Thompson, *Unique equilibrium states for flows and homeomorphisms with
  non-uniform structure*, Adv. Math. 303 (2016), arXiv:1505.03803, §4.6.
-/

public section

open Dynamics MeasureTheory Set Real TauCeti
open scoped ENNReal

namespace Flow

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Two points with the same label, for a label whose fibers lie in the flow Bowen balls
`B_t(x i, 2 * r)`, have dynamical distance less than `4 * r` over `[0, t]`. -/
private theorem dynamicalDistance_lt_of_label_eq {g : Flow ℝ X} {r t : ℝ} (hr : 0 < r)
    {N : ℕ} {x : Fin N → X} {ℓ : X → Fin N}
    (hmem : ∀ y, y ∈ (g.flowBowenEntourage {p | dist p.1 p.2 < 2 * r} t).ball (x (ℓ y)))
    {y z : X} (hyz : ℓ y = ℓ z) : g.dynamicalDistance t y z < 4 * r := by
  have hy := (g.mem_flowBowenEntourage_iff_dynamicalDistance_lt (by positivity : 0 < 2 * r)).1
    (SetRel.mem_ball.1 (hmem y))
  have hz := (g.mem_flowBowenEntourage_iff_dynamicalDistance_lt (by positivity : 0 < 2 * r)).1
    (SetRel.mem_ball.1 (hmem z))
  rw [hyz] at hy
  rw [g.dynamicalDistance_comm t z (x (ℓ z))] at hz
  linarith [g.dynamicalDistance_triangle t y (x (ℓ z)) z]

omit [MeasurableSpace X] [BorelSpace X] in
/-- Under a compact orbit-segment bound on two-sided Bowen balls of positive radius, the time-one
map has finite topological entropy. -/
private theorem coverEntropy_one_lt_top {g : Flow ℝ X} {r : ℝ} {K_t : Set ℝ} (hr : 0 < r)
    (hKt : IsCompact K_t)
    (hsub_exp : ∀ x, g.twoSidedBowenBall x (4 * r) ⊆ (fun u ↦ g u x) '' K_t) :
    coverEntropy (g 1) univ < ⊤ := by
  have hexp := g.isEntropyExpansive_dynamicalPseudoMetricSpace hKt (by positivity) hsub_exp 1
  let := g.dynamicalPseudoMetricSpace 1
  exact hexp.coverEntropy_lt_top (g.continuous_toFun 1) (by positivity)

/-- Entropy lower bound along an adapted flow label: `n * h_ν(g 1) ≤ H_ν(ℓ)`. -/
private theorem natCast_mul_measureEntropy_le_labelEntropy {g : Flow ℝ X} {r : ℝ}
    {K_t : Set ℝ} (hr : 0 < r) (hKt : IsCompact K_t)
    (hsub_exp : ∀ x, g.twoSidedBowenBall x (4 * r) ⊆ (fun u ↦ g u x) '' K_t)
    {ν : ProbabilityMeasure X} (hν : ν ∈ flowInvariantProbabilities g)
    {n N : ℕ} {x : Fin N → X} {ℓ : X → Fin N} (hℓ : Measurable ℓ)
    (hmem : ∀ y, y ∈ (g.flowBowenEntourage {p | dist p.1 p.2 < 2 * r} n).ball (x (ℓ y))) :
    n * (measureEntropy (ν : Measure X) (g 1)).toReal ≤ labelEntropy (ν : Measure X) ℓ := by
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hexp := g.isEntropyExpansive_dynamicalPseudoMetricSpace hKt (by positivity) hsub_exp n
  have heq :
      measureEntropy (ν : Measure X) (g n) = partitionEntropyRate (ν : Measure X) (g n) ℓ := by
    have hdist := g.dist_dynamicalPseudoMetricSpace n
    let := g.dynamicalPseudoMetricSpace n
    exact hexp.measureEntropy_eq_partitionEntropyRate_of_finite
      (mem_flowInvariantProbabilities.1 hν n) (g.continuous_toFun n) hℓ fun y z hyz ↦
        (hdist y z).trans_le <| by
          rw [abs_of_nonneg hn₀]
          exact (dynamicalDistance_lt_of_label_eq hr hmem hyz).le
  have hH :
      n * measureEntropy (ν : Measure X) (g 1) ≤ countablePartitionEntropy (ν : Measure X) ℓ := by
    rw [show (n : ℝ≥0∞) * measureEntropy (ν : Measure X) (g 1) =
        measureEntropy (ν : Measure X) (g n) by
          rw [g.measureEntropy_flow hν n, abs_of_nonneg hn₀, ENNReal.ofReal_natCast], heq]
    exact partitionEntropyRate_le _ _ _
  have := ENNReal.toReal_mono (countablePartitionEntropy_ne_top (ν : Measure X) ℓ) hH
  rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_countablePartitionEntropy] at this

/-- Integral upper bound along an adapted flow label using the flow Bowen property. -/
private theorem natCast_mul_integral_le_integral_add {g : Flow ℝ X} {F : C(X, ℝ)}
    {r K_B P : ℝ} (hr : 0 < r)
    (hB : ∀ (t : ℝ) ⦃x y : X⦄, 0 ≤ t →
      (∀ s ∈ Icc 0 t, dist (g s x) (g s y) ≤ 2 * r) →
      |(∫ s in (0 : ℝ)..t, F (g s x)) - ∫ s in (0 : ℝ)..t, F (g s y)| ≤ K_B)
    {ν : ProbabilityMeasure X} (hν : ν ∈ flowInvariantProbabilities g)
    {n N : ℕ} {x : Fin N → X} {ℓ : X → Fin N} (hℓ : Measurable ℓ)
    (hmem : ∀ y, y ∈ (g.flowBowenEntourage {p | dist p.1 p.2 < 2 * r} n).ball (x (ℓ y))) :
    n * ∫ y, F y ∂(ν : Measure X) ≤
      ∫ y, ((∫ s in (0 : ℝ)..n, F (g s (x (ℓ y)))) - n * P) ∂(ν : Measure X) +
        n * P + K_B := by
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set a : Fin N → ℝ := fun i ↦ (∫ s in (0 : ℝ)..n, F (g s (x i))) - n * P
  have hF₁i : Integrable (flowTimeOnePotential g F) (ν : Measure X) :=
    (continuous_flowTimeOnePotential g F).integrable_of_compactSpace
  have hSn : Integrable (fun y ↦ ∫ s in (0 : ℝ)..n, F (g s y)) (ν : Measure X) :=
    (integrable_birkhoffSum (n := n) (mem_flowInvariantProbabilities.1 hν 1) hF₁i).congr
      (Filter.Eventually.of_forall fun y ↦ birkhoffSum_flowTimeOnePotential g F n y)
  have haint : Integrable (fun y ↦ a (ℓ y)) (ν : Measure X) :=
    Integrable.of_bound ((measurable_of_finite a).comp hℓ).aestronglyMeasurable
      (∑ i, ‖a i‖) (Filter.Eventually.of_forall fun y ↦
        Finset.single_le_sum (f := fun i ↦ ‖a i‖) (fun i _ ↦ norm_nonneg _)
          (Finset.mem_univ _))
  have hint_eq : ∫ y, (∫ s in (0 : ℝ)..n, F (g s y)) ∂(ν : Measure X) =
      n * ∫ y, F y ∂(ν : Measure X) := by
    have h₁ := (mem_flowInvariantProbabilities.1 hν 1).integral_birkhoffSum hF₁i (n := n)
    simp only [birkhoffSum_flowTimeOnePotential, nsmul_eq_mul] at h₁
    rw [h₁]
    simp_rw [flowTimeOnePotential_def]
    rw [← g.integral_flowAverage_eq_integral_intervalIntegral F ν,
      g.flowAverage_eq_self_of_mem hν]
  have hconst : ∫ y, (a (ℓ y) + n * P + K_B) ∂(ν : Measure X) =
      ∫ y, a (ℓ y) ∂(ν : Measure X) + n * P + K_B := by
    have h₁ : ∫ y, (a (ℓ y) + n * P + K_B) ∂(ν : Measure X) =
        ∫ y, (a (ℓ y) + n * P) ∂(ν : Measure X) + ∫ _, K_B ∂(ν : Measure X) :=
      integral_add (haint.add (integrable_const _)) (integrable_const _)
    have h₂ : ∫ y, (a (ℓ y) + n * P) ∂(ν : Measure X) =
        ∫ y, a (ℓ y) ∂(ν : Measure X) + ∫ _, (n * P : ℝ) ∂(ν : Measure X) :=
      integral_add haint (integrable_const _)
    rw [h₁, h₂]; simp
  rw [← hint_eq, ← hconst]
  refine integral_mono hSn ((haint.add (integrable_const _)).add (integrable_const _)) fun y ↦ ?_
  have hd := (g.mem_flowBowenEntourage_iff_dynamicalDistance_lt (by positivity : 0 < 2 * r)).1
    (SetRel.mem_ball.1 (hmem y))
  have hbound := hB n hn₀ fun s hs ↦ (g.dist_apply_le_dynamicalDistance hs _ _).trans hd.le
  simp only [a]
  linarith [(abs_le.1 hbound).2]

/-- **Bowen's estimate along an adapted flow label.** For a flow `g` whose two-sided Bowen balls
of radius `4 * r` lie in orbit segments over a compact time set `K_t`, a flow-invariant probability
`ν`, a lower Gibbs measure `μ` at scale `r` with constant `K_G`, a potential `F` with the flow
Bowen bound `K_B` at scale `2 * r`, an adapted label `ℓ` of horizon `n`, and a union `C` of fibers,
`n (h_ν(g 1) + ∫ F dν) ≤ n P_g(F) + K_B + log (2 K_G) + ν(C) log μ(C)`. -/
private theorem natCast_mul_measureEntropy_add_integral_le {g : Flow ℝ X} {F : C(X, ℝ)}
    {μ ν : ProbabilityMeasure X} {r K_G K_B : ℝ} {K_t : Set ℝ}
    (hμ : HasLowerGibbsProperty g F μ r K_G) (hKt : IsCompact K_t)
    (hsub_exp : ∀ x, g.twoSidedBowenBall x (4 * r) ⊆ (fun u ↦ g u x) '' K_t)
    (hB : ∀ (t : ℝ) ⦃x y : X⦄, 0 ≤ t →
      (∀ s ∈ Icc 0 t, dist (g s x) (g s y) ≤ 2 * r) →
      |(∫ s in (0 : ℝ)..t, F (g s x)) - ∫ s in (0 : ℝ)..t, F (g s y)| ≤ K_B)
    (hν : ν ∈ flowInvariantProbabilities g) {n N : ℕ} {x : Fin N → X} {ℓ : X → Fin N}
    (hℓ : Measurable ℓ)
    (hsub : ∀ i, (g.flowBowenEntourage {p | dist p.1 p.2 < r} n).ball (x i) ⊆ ℓ ⁻¹' {i})
    (hmem : ∀ y, y ∈ (g.flowBowenEntourage {p | dist p.1 p.2 < 2 * r} n).ball (x (ℓ y)))
    (J : Finset (Fin N)) :
    n * ((measureEntropy (ν : Measure X) (g 1)).toReal + ∫ y, F y ∂(ν : Measure X)) ≤
      n * (flowTopologicalPressure g F).toReal + K_B + log (2 * K_G) +
        (ν : Measure X).real (ℓ ⁻¹' J) * log ((μ : Measure X).real (ℓ ⁻¹' J)) := by
  have hr : 0 < r := hμ.scale_pos
  have hn₀ : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  set P := (flowTopologicalPressure g F).toReal
  have hHr := natCast_mul_measureEntropy_le_labelEntropy hr hKt hsub_exp hν hℓ hmem
  have hS := natCast_mul_integral_le_integral_add (P := P) hr hB hν hℓ hmem
  set a : Fin N → ℝ := fun i ↦ (∫ s in (0 : ℝ)..n, F (g s (x i))) - n * P
  have ha (i : Fin N) : exp (a i) ≤ K_G * (μ : Measure X).real (ℓ ⁻¹' {i}) := by
    have hinv := hμ.inv_le (x i) n hn₀
    have hexp_eq : exp (a i) = (exp (n * P - ∫ s in (0 : ℝ)..n, F (g s (x i))))⁻¹ := by
      rw [← exp_neg]; simp only [a]; congr 1; ring
    rw [hexp_eq, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hmul := (inv_le_iff_one_le_mul₀ hμ.const_pos).1 hinv
    refine hmul.trans ?_
    calc (μ : Measure X).real ((g.flowBowenEntourage {p | dist p.1 p.2 < r} n).ball (x i)) *
            exp (n * P - ∫ s in (0 : ℝ)..n, F (g s (x i))) * K_G
        ≤ (μ : Measure X).real (ℓ ⁻¹' {i}) *
            exp (n * P - ∫ s in (0 : ℝ)..n, F (g s (x i))) * K_G :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (measureReal_mono (hsub i)) (exp_pos _).le) hμ.const_pos.le
      _ = K_G * (μ : Measure X).real (ℓ ⁻¹' {i}) *
            exp (n * P - ∫ s in (0 : ℝ)..n, F (g s (x i))) := by ring
  have hcount := labelEntropy_add_integral_le_log_add_mul_log (ν := (ν : Measure X)) hℓ ha J
  linarith [hHr, hS, hcount]

omit [MeasurableSpace X] [BorelSpace X] in
/-- **Adapted-label atoms inside a flow-thickened open set.** Let `K` and `K_t` be compact sets
with `g(K_t × K) ⊆ U` for an open set `U`, and suppose the two-sided Bowen balls of radius
`4 * r` lie in orbit segments over `K_t`. Then for some `m : ℕ`, whenever a label's fibers lie in
flow Bowen balls of radius `2 * r` over `[0, 2 * m + 1]`, any point sharing its label with a point
of `g m ⁻¹' K` lies in `g m ⁻¹' U`. -/
private theorem exists_apply_mem_of_label_eq {g : Flow ℝ X} {K U : Set X} {K_t : Set ℝ}
    {r : ℝ} (hr : 0 < r) (hK : IsCompact K) (hKt : IsCompact K_t) (hU : IsOpen U)
    (hKU : (fun p : ℝ × X ↦ g p.1 p.2) '' (K_t ×ˢ K) ⊆ U)
    (hsub_exp : ∀ x, g.twoSidedBowenBall x (4 * r) ⊆ (fun u ↦ g u x) '' K_t) :
    ∃ m : ℕ, ∀ {N : ℕ} {x : Fin N → X} {ℓ : X → Fin N},
      (∀ y, y ∈ (g.flowBowenEntourage {p | dist p.1 p.2 < 2 * r}
          (2 * m + 1 : ℕ)).ball (x (ℓ y))) →
        ∀ y z, ℓ y = ℓ z → g m z ∈ K → g m y ∈ U := by
  have hS : IsCompact ((fun p : ℝ × X ↦ g p.1 p.2) '' (K_t ×ˢ K)) :=
    (hKt.prod hK).image g.cont'
  obtain ⟨ρ, hρ, hρU⟩ := hS.exists_thickening_subset_open hU hKU
  obtain ⟨m, hm⟩ := g.exists_forall_exists_mem_dist_lt_of_twoSidedBowenBall_subset hsub_exp hρ
  refine ⟨m, fun {N x ℓ} hmem y z hyz hz ↦ ?_⟩
  have hdist := dynamicalDistance_lt_of_label_eq hr hmem hyz
  obtain ⟨u, hu, huy⟩ := hm (g m z) (g m y) fun t ht ↦ by
    have ht' : t + m ∈ Icc (0 : ℝ) (2 * m + 1 : ℕ) := by
      push_cast; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [← g.map_add, ← g.map_add, dist_comm]
    exact (g.dist_apply_le_dynamicalDistance ht' y z).trans hdist.le
  exact hρU (Metric.mem_thickening_iff.2
    ⟨g u (g m z), ⟨(u, g m z), ⟨hu, hz⟩, rfl⟩, huy⟩)

/-- **Compact–open separation along a time set.** If `ν` and `μ` are flow-invariant
probabilities with `ν ⟂ₘ μ`, `K_t` is a set of times, and `ε > 0`, there are compact `K` and open
`U` with `g(K_t × K) ⊆ U`, `2⁻¹ ≤ ν.real K`, and `μ.real U ≤ ε`. -/
private theorem exists_isCompact_isOpen_of_mutuallySingular {g : Flow ℝ X}
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ flowInvariantProbabilities g)
    (hν : ν ∈ flowInvariantProbabilities g) (hνμ : (ν : Measure X) ⟂ₘ (μ : Measure X))
    (K_t : Set ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K U : Set X, IsCompact K ∧ IsOpen U ∧
      (fun p : ℝ × X ↦ g p.1 p.2) '' (K_t ×ˢ K) ⊆ U ∧
      (2 : ℝ)⁻¹ ≤ (ν : Measure X).real K ∧ (μ : Measure X).real U ≤ ε := by
  obtain ⟨A, hAm, hAinv, hνA, hμA⟩ := g.exists_measurableSet_preimage_eq_of_mutuallySingular
    (mem_flowInvariantProbabilities.1 hμ) (mem_flowInvariantProbabilities.1 hν) hνμ
  obtain ⟨K, hKA, hKc, hνK⟩ := hAm.exists_isCompact_lt_add (μ := (ν : Measure X))
    (measure_ne_top _ _) (by norm_num : (2⁻¹ : ℝ≥0∞) ≠ 0)
  have hsubA : (fun p : ℝ × X ↦ g p.1 p.2) '' (K_t ×ˢ K) ⊆ A := by
    rintro _ ⟨⟨u, x⟩, ⟨-, hx⟩, rfl⟩
    simpa only [← mem_preimage, hAinv u] using hKA hx
  obtain ⟨U, hSU, hUo, hμU⟩ :=
    ((fun p : ℝ × X ↦ g p.1 p.2) '' (K_t ×ˢ K)).exists_isOpen_lt_of_lt
      (μ := (μ : Measure X)) (ENNReal.ofReal ε)
      ((measure_mono_null hsubA hμA).trans_lt (ENNReal.ofReal_pos.2 hε))
  have hνA₁ : (ν : Measure X) A = 1 := by
    have := measure_add_measure_compl (μ := (ν : Measure X)) hAm
    rwa [hνA, add_zero, measure_univ] at this
  have hνK' : (2⁻¹ : ℝ≥0∞) ≤ (ν : Measure X) K := by
    rw [hνA₁, ← ENNReal.inv_two_add_inv_two, ENNReal.add_lt_add_iff_right (by simp)] at hνK
    exact hνK.le
  refine ⟨K, U, hKc, hUo, hSU, ?_, ENNReal.toReal_le_of_le_ofReal hε.le hμU.le⟩
  simpa only [measureReal_def, ENNReal.toReal_inv, ENNReal.toReal_ofNat] using
    ENNReal.toReal_mono (measure_ne_top (ν : Measure X) K) hνK'

namespace HasLowerGibbsProperty

/-- **Bowen's inequality for singular measures (flow form).** Let `g` be a continuous flow on a
compact metric space whose two-sided Bowen balls of radius `4 * r` lie in orbit segments over a
compact time set `K_t`, `F` a continuous potential satisfying the flow Bowen bound at scale `2 * r`,
and `μ` a lower Gibbs probability at scale `r`. Every flow-invariant probability `ν` singular to
`μ` has free energy strictly below the flow pressure `P_g(F)`. -/
theorem measureEntropy_add_integral_lt_flowTopologicalPressure_of_mutuallySingular
    {g : Flow ℝ X} {F : C(X, ℝ)} {μ ν : ProbabilityMeasure X} {r K_G K_B : ℝ} {K_t : Set ℝ}
    (hμ : HasLowerGibbsProperty g F μ r K_G) (hKt : IsCompact K_t)
    (hsub_exp : ∀ x, g.twoSidedBowenBall x (4 * r) ⊆ (fun u ↦ g u x) '' K_t)
    (hB : ∀ (t : ℝ) ⦃x y : X⦄, 0 ≤ t → (∀ s ∈ Icc 0 t, dist (g s x) (g s y) ≤ 2 * r) →
      |(∫ s in (0 : ℝ)..t, F (g s x)) - ∫ s in (0 : ℝ)..t, F (g s y)| ≤ K_B)
    (hν : ν ∈ flowInvariantProbabilities g) (hνμ : (ν : Measure X) ⟂ₘ (μ : Measure X)) :
    (measureEntropy (ν : Measure X) (g 1) : EReal) + ∫ x, F x ∂(ν : Measure X) <
      flowTopologicalPressure g F := by
  have hr : 0 < r := hμ.scale_pos
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (ν : Measure X)
  have hfin : coverEntropy (g 1) univ < ⊤ := coverEntropy_one_lt_top hr hKt hsub_exp
  have hG : flowTopologicalPressure g F = ((flowTopologicalPressure g F).toReal : EReal) := by
    rw [flowTopologicalPressure_def]
    exact (coe_toReal_topologicalPressure hfin
      ⟨flowTimeOnePotential g F, continuous_flowTimeOnePotential g F⟩).symm
  rw [← EReal.coe_ennreal_toReal
    (measureEntropy_ne_top_of_coverEntropy_lt_top
      (Flow.mem_flowInvariantProbabilities.1 hν 1) hfin),
    hG, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  refine lt_of_not_ge fun hle ↦ ?_
  have hK_B : 0 ≤ K_B := (abs_nonneg _).trans
    (hB 0 le_rfl (x := Classical.arbitrary X) (y := Classical.arbitrary X) fun _ _ ↦ by
      rw [dist_self]; positivity)
  set L := K_B + log (2 * K_G)
  have hL : 0 < L := by have := log_pos (by linarith [hμ.one_le] : (1 : ℝ) < 2 * K_G); linarith
  obtain ⟨K, U, hKc, hUo, hKU, hνK, hμU⟩ := exists_isCompact_isOpen_of_mutuallySingular
    hμ.mem_flowInvariantProbabilities hν hνμ K_t (exp_pos (-(2 * (L + 1))))
  obtain ⟨m, hm⟩ := exists_apply_mem_of_label_eq hr hKc hKt hUo hKU hsub_exp
  have hνKm : (2 : ℝ)⁻¹ ≤ (ν : Measure X).real (g m ⁻¹' K) := by
    rwa [(Flow.mem_flowInvariantProbabilities.1 hν m).measureReal_preimage
      hKc.measurableSet.nullMeasurableSet]
  obtain ⟨N, x, ℓ, hℓ, hsub, hmem⟩ :=
    g.exists_measurable_label_ball_flowBowenEntourage hr (Nat.cast_nonneg (2 * m + 1))
  classical
  set J : Finset (Fin N) := Finset.univ.filter fun i ↦ ∃ z, g m z ∈ K ∧ ℓ z = i
  have hKC : g m ⁻¹' K ⊆ ℓ ⁻¹' J := fun z hz ↦ by simpa [J] using ⟨z, hz, rfl⟩
  have hCU : ℓ ⁻¹' J ⊆ g m ⁻¹' U := fun y hy ↦ by
    obtain ⟨z, hz, hzy⟩ := (Finset.mem_filter.1 (Finset.mem_coe.1 (mem_preimage.1 hy))).2
    exact hm hmem y z hzy.symm hz
  have hνC : (2 : ℝ)⁻¹ ≤ (ν : Measure X).real (ℓ ⁻¹' J) := hνKm.trans (measureReal_mono hKC)
  have hμC : (μ : Measure X).real (ℓ ⁻¹' J) ≤ exp (-(2 * (L + 1))) := by
    refine (measureReal_mono hCU).trans ?_
    rwa [(Flow.mem_flowInvariantProbabilities.1 hμ.mem_flowInvariantProbabilities m)
      |>.measureReal_preimage hUo.measurableSet.nullMeasurableSet]
  have hμC₀ : 0 < (μ : Measure X).real (ℓ ⁻¹' J) := by
    obtain ⟨y, hy⟩ : (g m ⁻¹' K).Nonempty := nonempty_of_measure_ne_zero fun h0 ↦ by
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hνKm; norm_num at hνKm
    exact (hμ.measureReal_ball_flowBowenEntourage_pos (x (ℓ y)) (Nat.cast_nonneg _)).trans_le
      (measureReal_mono ((hsub _).trans (preimage_mono (singleton_subset_iff.2 (hKC hy)))))
  have key := natCast_mul_measureEntropy_add_integral_le hμ hKt hsub_exp hB hν hℓ hsub hmem J
  have hlog : log ((μ : Measure X).real (ℓ ⁻¹' J)) ≤ -(2 * (L + 1)) := by
    simpa using log_le_log hμC₀ hμC
  have hn : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hle hn]

/-- **Flow equilibrium states are absolutely continuous with respect to a lower Gibbs measure.** -/
theorem absolutelyContinuous_of_isFlowEquilibriumState
    {g : Flow ℝ X} {F : C(X, ℝ)} {μ ν : ProbabilityMeasure X} {r K_G K_B : ℝ} {K_t : Set ℝ}
    (hμ : HasLowerGibbsProperty g F μ r K_G) (hKt : IsCompact K_t)
    (hsub_exp : ∀ x, g.twoSidedBowenBall x (4 * r) ⊆ (fun u ↦ g u x) '' K_t)
    (hB : ∀ (t : ℝ) ⦃x y : X⦄, 0 ≤ t → (∀ s ∈ Icc 0 t, dist (g s x) (g s y) ≤ 2 * r) →
      |(∫ s in (0 : ℝ)..t, F (g s x)) - ∫ s in (0 : ℝ)..t, F (g s y)| ≤ K_B)
    (hν : IsFlowEquilibriumState g F ν) : (ν : Measure X) ≪ (μ : Measure X) := by
  have hr : 0 < r := hμ.scale_pos
  have hfin : coverEntropy (g 1) univ < ⊤ := coverEntropy_one_lt_top hr hKt hsub_exp
  set νs := (ν : Measure X).singularPart (μ : Measure X)
  have hdec : (ν : Measure X) = νs + (μ : Measure X).withDensity ((ν : Measure X).rnDeriv μ) :=
    Measure.haveLebesgueDecomposition_add _ _
  refine (eq_or_ne νs 0).elim (fun hs0 ↦ by
    rw [hdec, hs0, zero_add]; exact withDensity_absolutelyContinuous _ _) fun hs0 ↦ ?_
  have hνs_inv (t : ℝ) : MeasurePreserving (g t) νs νs :=
    (Flow.mem_flowInvariantProbabilities.1 hν.mem_flowInvariantProbabilities t).singularPart
      (Flow.mem_flowInvariantProbabilities.1 hμ.mem_flowInvariantProbabilities t)
  have : NeZero νs := ⟨hs0⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ProbabilityMeasure X, (ρ : Measure X) = (νs univ)⁻¹ • νs :=
    ⟨⟨_, inferInstance⟩, rfl⟩
  have hρe := hν.of_eq_add hfin hνs_inv hdec hρ
  have hsing : (ρ : Measure X) ⟂ₘ (μ : Measure X) :=
    hρ ▸ (Measure.mutuallySingular_singularPart _ _).smul _
  exact ((hμ.measureEntropy_add_integral_lt_flowTopologicalPressure_of_mutuallySingular
    hKt hsub_exp hB hρe.mem_flowInvariantProbabilities hsing).ne hρe.pressure_eq.symm).elim

/-- **A flow-ergodic lower Gibbs measure is the only equilibrium state.** -/
theorem isFlowEquilibriumState_iff_eq
    {g : Flow ℝ X} {F : C(X, ℝ)} {μ ν : ProbabilityMeasure X} {r K_G K_B : ℝ} {K_t : Set ℝ}
    (hμ : HasLowerGibbsProperty g F μ r K_G) (hKt : IsCompact K_t)
    (hsub_exp : ∀ x, g.twoSidedBowenBall x (4 * r) ⊆ (fun u ↦ g u x) '' K_t)
    (hB : ∀ (t : ℝ) ⦃x y : X⦄, 0 ≤ t → (∀ s ∈ Icc 0 t, dist (g s x) (g s y) ≤ 2 * r) →
      |(∫ s in (0 : ℝ)..t, F (g s x)) - ∫ s in (0 : ℝ)..t, F (g s y)| ≤ K_B)
    (hμe : @ErgodicVAdd ℝ X g.toAddAction.toVAdd _ (μ : Measure X)) :
    IsFlowEquilibriumState g F ν ↔ ν = μ := by
  have hX : Nonempty X := nonempty_of_isProbabilityMeasure (μ : Measure X)
  have heq {η : ProbabilityMeasure X} (hη : IsFlowEquilibriumState g F η) : η = μ :=
    g.eq_of_absolutelyContinuous hμe hη.mem_flowInvariantProbabilities
      (hμ.absolutelyContinuous_of_isFlowEquilibriumState hKt hsub_exp hB hη)
  refine ⟨heq, fun hνμ ↦ ?_⟩
  have hr : 0 < r := hμ.scale_pos
  have husc : UpperSemicontinuousOn
      (fun η : ProbabilityMeasure X ↦ (measureEntropy (η : Measure X) (g 1) : EReal))
      (flowInvariantProbabilities g) := by
    have hexp := g.isEntropyExpansive_dynamicalPseudoMetricSpace hKt (by positivity) hsub_exp 1
    let := g.dynamicalPseudoMetricSpace 1
    exact (hexp.upperSemicontinuousOn_measureEntropy (by positivity) (g.continuous_toFun 1)).mono
      (flowInvariantProbabilities_subset_invariantProbabilities g 1)
  obtain ⟨η, hη⟩ := Flow.exists_isFlowEquilibriumState F husc
  rw [hνμ, ← heq hη]
  exact hη

/-- **Uniqueness of the flow equilibrium state** for a flow-ergodic lower Gibbs measure. -/
theorem existsUnique_isFlowEquilibriumState
    {g : Flow ℝ X} {F : C(X, ℝ)} {μ : ProbabilityMeasure X} {r K_G K_B : ℝ} {K_t : Set ℝ}
    (hμ : HasLowerGibbsProperty g F μ r K_G) (hKt : IsCompact K_t)
    (hsub_exp : ∀ x, g.twoSidedBowenBall x (4 * r) ⊆ (fun u ↦ g u x) '' K_t)
    (hB : ∀ (t : ℝ) ⦃x y : X⦄, 0 ≤ t → (∀ s ∈ Icc 0 t, dist (g s x) (g s y) ≤ 2 * r) →
      |(∫ s in (0 : ℝ)..t, F (g s x)) - ∫ s in (0 : ℝ)..t, F (g s y)| ≤ K_B)
    (hμe : @ErgodicVAdd ℝ X g.toAddAction.toVAdd _ (μ : Measure X)) :
    ∃! ν, IsFlowEquilibriumState g F ν :=
  ⟨μ, (hμ.isFlowEquilibriumState_iff_eq hKt hsub_exp hB hμe).2 rfl,
    fun _ hν ↦ (hμ.isFlowEquilibriumState_iff_eq hKt hsub_exp hB hμe).1 hν⟩

end HasLowerGibbsProperty

end Flow

namespace TauCeti.IsExpansiveFlow

open Flow

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {g : Flow ℝ X} {F : C(X, ℝ)}

/-- **Every equilibrium state of an expansive flow is absolutely continuous with respect to a
small-scale lower Gibbs measure.** -/
theorem exists_pos_forall_absolutelyContinuous_of_hasLowerGibbsProperty
    (h : IsExpansiveFlow g) (hF : HasFlowBowenProperty g F) :
    ∃ r₀ > 0, ∀ ⦃r K : ℝ⦄ ⦃μ : ProbabilityMeasure X⦄, r ≤ r₀ →
      HasLowerGibbsProperty g F μ r K → ∀ ⦃ν : ProbabilityMeasure X⦄,
      IsFlowEquilibriumState g F ν → (ν : Measure X) ≪ (μ : Measure X) := by
  obtain ⟨ε₁, hε₁, hsub⟩ := h.exists_twoSidedBowenBall_subset one_pos
  obtain ⟨ε₂, hε₂, K_B, -, hB⟩ := hasFlowBowenProperty_iff.1 hF
  refine ⟨min (ε₁ / 4) (ε₂ / 2), by positivity, fun r K μ hr hμ ν hν ↦ ?_⟩
  refine hμ.absolutelyContinuous_of_isFlowEquilibriumState isCompact_Icc
    (fun x ↦ (g.twoSidedBowenBall_mono x (by linarith [min_le_left (ε₁ / 4) (ε₂ / 2)])).trans
      (hsub x))
    (fun t x y ht hxy ↦ hB ht fun s hs ↦
      (hxy s hs).trans (by linarith [min_le_right (ε₁ / 4) (ε₂ / 2)])) hν

/-- **A flow-ergodic small-scale lower Gibbs measure of an expansive flow is the unique equilibrium
state.** -/
theorem exists_pos_forall_isFlowEquilibriumState_iff_eq
    (h : IsExpansiveFlow g) (hF : HasFlowBowenProperty g F) :
    ∃ r₀ > 0, ∀ ⦃r K : ℝ⦄ ⦃μ : ProbabilityMeasure X⦄, r ≤ r₀ →
      HasLowerGibbsProperty g F μ r K →
      @ErgodicVAdd ℝ X g.toAddAction.toVAdd _ (μ : Measure X) →
      ∀ ⦃ν : ProbabilityMeasure X⦄, IsFlowEquilibriumState g F ν ↔ ν = μ := by
  obtain ⟨ε₁, hε₁, hsub⟩ := h.exists_twoSidedBowenBall_subset one_pos
  obtain ⟨ε₂, hε₂, K_B, -, hB⟩ := hasFlowBowenProperty_iff.1 hF
  refine ⟨min (ε₁ / 4) (ε₂ / 2), by positivity, fun r K μ hr hμ hμe ν ↦ ?_⟩
  refine hμ.isFlowEquilibriumState_iff_eq isCompact_Icc
    (fun x ↦ (g.twoSidedBowenBall_mono x (by linarith [min_le_left (ε₁ / 4) (ε₂ / 2)])).trans
      (hsub x))
    (fun t x y ht hxy ↦ hB ht fun s hs ↦
      (hxy s hs).trans (by linarith [min_le_right (ε₁ / 4) (ε₂ / 2)])) hμe

/-- A flow-ergodic probability with the lower Gibbs property at arbitrarily small scales is the
only equilibrium state of a Bowen potential for an expansive flow. -/
theorem isFlowEquilibriumState_iff_eq_of_forall_exists_hasLowerGibbsProperty
    (h : IsExpansiveFlow g) (hF : HasFlowBowenProperty g F) {μ ν : ProbabilityMeasure X}
    (hμ : ∀ δ > 0, ∃ ε < δ, ∃ K, HasLowerGibbsProperty g F μ ε K)
    (hμe : @ErgodicVAdd ℝ X g.toAddAction.toVAdd _ (μ : Measure X)) :
    IsFlowEquilibriumState g F ν ↔ ν = μ := by
  obtain ⟨r₀, hr₀, huniq⟩ := h.exists_pos_forall_isFlowEquilibriumState_iff_eq hF
  obtain ⟨r, hr, K, hK⟩ := hμ r₀ hr₀
  exact huniq hr.le hK hμe (ν := ν)

/-- **Uniqueness of the equilibrium state** for an expansive flow and a flow-ergodic probability
with the lower Gibbs property at arbitrarily small scales. -/
theorem existsUnique_isFlowEquilibriumState_of_forall_exists_hasLowerGibbsProperty
    (h : IsExpansiveFlow g) (hF : HasFlowBowenProperty g F) {μ : ProbabilityMeasure X}
    (hμ : ∀ δ > 0, ∃ ε < δ, ∃ K, HasLowerGibbsProperty g F μ ε K)
    (hμe : @ErgodicVAdd ℝ X g.toAddAction.toVAdd _ (μ : Measure X)) :
    ∃! ν, IsFlowEquilibriumState g F ν :=
  ⟨μ, (h.isFlowEquilibriumState_iff_eq_of_forall_exists_hasLowerGibbsProperty hF hμ hμe).2 rfl,
    fun _ hν ↦
      (h.isFlowEquilibriumState_iff_eq_of_forall_exists_hasLowerGibbsProperty hF hμ hμe).1 hν⟩

end TauCeti.IsExpansiveFlow
