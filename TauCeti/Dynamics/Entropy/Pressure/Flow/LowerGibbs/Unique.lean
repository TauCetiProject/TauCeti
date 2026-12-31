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
import TauCeti.Data.Set.Finite
import TauCeti.Dynamics.BirkhoffSum.Integrable
import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Compact
import TauCeti.Dynamics.Entropy.Pressure.Flow.Equilibrium.Convex
import TauCeti.Dynamics.Entropy.Pressure.Perturbation
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Goodwyn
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
with the expansive-flow wrapper
`TauCeti.IsExpansiveFlow.exists_pos_forall_measureEntropy_add_integral_lt_flowTopologicalPressure_of_mutuallySingular`).

The proof follows the map argument of `TauCeti.Dynamics.Entropy.Pressure.Gibbs.Unique`, using
labels adapted to flow Bowen balls (`Flow.exists_measurable_label_ball_flowBowenEntourage`). By
entropy-expansiveness of the time-`n` map for `g.dynamicalPseudoMetricSpace n`, the entropy of
such a label is at least `n h_ν(g 1)`; the flow Bowen property controls the orbit integrals on each
atom; and the lower Gibbs bound controls the atom weights. Because `ν` and `μ` are flow-invariant
and mutually singular, a strictly flow-invariant measurable set separates them
(`Flow.exists_measurableSet_preimage_eq_of_mutuallySingular`,
`Flow.exists_isCompact_isOpen_of_mutuallySingular`). Its compact inner approximation `K`,
thickened along a compact set of times `K_t` such that each two-sided Bowen ball
`g.twoSidedBowenBall x (4 * r)` lies in the orbit segment `(fun u ↦ g u x) '' K_t`,
stays null for `μ` and is covered by an open set `U` of arbitrarily small `μ`-mass. The
finite-time window of expansiveness then places the union of adapted-label atoms meeting `g m ⁻¹' K`
inside `g m ⁻¹' U`, and the weighted counting estimate
(`TauCeti.labelEntropy_add_integral_le_log_add_mul_log`) rules out attaining the pressure.

Consequently every flow equilibrium state is absolutely continuous with respect to `μ`
(`Flow.HasLowerGibbsProperty.absolutelyContinuous_of_isFlowEquilibriumState`), and a flow-ergodic
lower Gibbs measure is the unique equilibrium state of `F`
(`Flow.HasLowerGibbsProperty.isFlowEquilibriumState_iff_eq`,
`Flow.HasLowerGibbsProperty.existsUnique_isFlowEquilibriumState`, with the expansive-flow wrappers
in `TauCeti.IsExpansiveFlow`).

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

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Integral upper bound along an adapted flow label using the flow Bowen property. -/
private theorem natCast_mul_integral_le_integral_add {g : Flow ℝ X} {F : C(X, ℝ)}
    {r K_B P : ℝ}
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
  have hint_eq : ∫ y, (∫ s in (0 : ℝ)..n, F (g s y)) ∂(ν : Measure X) =
      n * ∫ y, F y ∂(ν : Measure X) := by
    have h₁ := (mem_flowInvariantProbabilities.1 hν 1).integral_birkhoffSum hF₁i (n := n)
    simp only [birkhoffSum_flowTimeOnePotential, nsmul_eq_mul] at h₁
    rw [h₁]
    simp_rw [flowTimeOnePotential_def]
    rw [← g.integral_flowAverage_eq_integral_intervalIntegral F ν,
      g.flowAverage_eq_self_of_mem hν]
  have hle := integral_le_integral_comp_add_mul hℓ.aemeasurable hSn a (n * P + K_B) <|
    Filter.Eventually.of_forall fun y ↦ by
      have hbound := hB n hn₀ fun s hs ↦
        (Flow.mem_ball_flowBowenEntourage_dist_lt.1 (hmem y) s hs).le
      simp only [a]
      linarith [(abs_le.1 hbound).2]
  rw [probReal_univ, one_mul] at hle
  linarith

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
  have hHr :
      n * (measureEntropy (ν : Measure X) (g 1)).toReal ≤ labelEntropy (ν : Measure X) ℓ := by
    have hH :=
      g.ofReal_abs_mul_measureEntropy_le_countablePartitionEntropy_of_twoSidedBowenBall_subset
        hKt hsub_exp hν n hℓ fun y z hyz ↦ by
          rw [abs_of_nonneg hn₀]
          exact (dynamicalDistance_lt_of_label_eq hr hmem hyz).le
    rw [abs_of_nonneg hn₀, ENNReal.ofReal_natCast] at hH
    have := ENNReal.toReal_mono (countablePartitionEntropy_ne_top (ν : Measure X) ℓ) hH
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_countablePartitionEntropy] at this
  have hS := natCast_mul_integral_le_integral_add (P := P) hB hν hℓ hmem
  set a : Fin N → ℝ := fun i ↦ (∫ s in (0 : ℝ)..n, F (g s (x i))) - n * P
  have ha (i : Fin N) : exp (a i) ≤ K_G * (μ : Measure X).real (ℓ ⁻¹' {i}) := by
    have hinv := hμ.inv_le (x i) n hn₀
    rw [← neg_sub (∫ s in (0 : ℝ)..n, F (g s (x i))) (n * P), exp_neg,
      le_mul_inv_iff₀ (exp_pos _), inv_mul_le_iff₀ hμ.const_pos] at hinv
    exact hinv.trans (mul_le_mul_of_nonneg_left (measureReal_mono (hsub i)) hμ.const_pos.le)
  have hcount := labelEntropy_add_integral_le_log_add_mul_log (ν := (ν : Measure X)) hℓ ha J
  linarith [hHr, hS, hcount]

namespace HasLowerGibbsProperty

/-- **Bowen's inequality for singular measures (flow form).** Let `g` be a continuous flow on a
compact pseudometric space whose two-sided Bowen balls of radius `4 * r` lie in orbit segments
over a compact time set `K_t`, `F` a continuous potential satisfying the flow Bowen bound at scale
`2 * r`, and `μ` a lower Gibbs probability at scale `r`. Every flow-invariant probability `ν`
singular to `μ` has free energy strictly below the flow pressure `P_g(F)`. -/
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
  have hfin := g.coverEntropy_lt_top_of_twoSidedBowenBall_subset hKt (by positivity) hsub_exp 1
  have hG : flowTopologicalPressure g F = ((flowTopologicalPressure g F).toReal : EReal) := by
    rw [flowTopologicalPressure_def]
    exact (coe_toReal_topologicalPressure hfin ⟨_, continuous_flowTimeOnePotential g F⟩).symm
  rw [← EReal.coe_ennreal_toReal
    (measureEntropy_ne_top_of_coverEntropy_lt_top
      (Flow.mem_flowInvariantProbabilities.1 hν 1) hfin),
    hG, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  refine lt_of_not_ge fun hle ↦ ?_
  have hK_B : 0 ≤ K_B := (abs_nonneg _).trans
    (hB 0 le_rfl (x := Classical.arbitrary X) (y := Classical.arbitrary X) fun _ _ ↦ by
      simp; linarith)
  set L := K_B + log (2 * K_G)
  have hL : 0 < L := by have := log_pos (by linarith [hμ.one_le] : (1 : ℝ) < 2 * K_G); linarith
  obtain ⟨K, U, hKc, hUo, hKU, hνK, hμU⟩ := g.exists_isCompact_isOpen_of_mutuallySingular
    (fun t ↦ (Flow.mem_flowInvariantProbabilities.1 hμ.mem_flowInvariantProbabilities t)
      |>.quasiMeasurePreserving)
    (fun t ↦ (Flow.mem_flowInvariantProbabilities.1 hν t).quasiMeasurePreserving) hνμ K_t
    (r := 2⁻¹) (by rw [measure_univ]; norm_num) (ENNReal.ofReal_pos.2 (exp_pos (-(2 * (L + 1)))))
  obtain ⟨m, hm⟩ := g.exists_apply_mem_of_dynamicalDistance_le hKc hUo fun x hx y hy ↦
    let ⟨u, hu, hux⟩ := hsub_exp x hy; hux ▸ hKU ⟨(u, x), ⟨hu, hx⟩, rfl⟩
  have hνKm : (2 : ℝ)⁻¹ ≤ (ν : Measure X).real (g m ⁻¹' K) := by
    rw [measureReal_def, (Flow.mem_flowInvariantProbabilities.1 hν m).measure_preimage_emb
      (g.toHomeomorph m).measurableEmbedding]
    simpa using ENNReal.toReal_mono (measure_ne_top (ν : Measure X) K) hνK.le
  obtain ⟨N, x, ℓ, hℓ, hsub, hmem⟩ :=
    g.exists_measurable_label_ball_flowBowenEntourage hr (Nat.cast_nonneg (2 * m + 1))
  obtain ⟨J, hKJ, hJU⟩ :=
    (exists_finset_preimage_subset_iff (ℓ := ℓ) (A := g m ⁻¹' K) (B := g m ⁻¹' U)).2
      ⟨toFinite _, fun y z hyz ↦
        hm le_rfl (by push_cast; linarith) y z (dynamicalDistance_lt_of_label_eq hr hmem hyz).le⟩
  have hνC := hνKm.trans (measureReal_mono hKJ)
  have hμC : (μ : Measure X).real (ℓ ⁻¹' J) ≤ exp (-(2 * (L + 1))) :=
    (measureReal_mono hJU).trans <| by
      rw [(Flow.mem_flowInvariantProbabilities.1 hμ.mem_flowInvariantProbabilities m)
        |>.measureReal_preimage hUo.measurableSet.nullMeasurableSet]
      exact ENNReal.toReal_le_of_le_ofReal (exp_pos _).le hμU.le
  obtain ⟨z, hz⟩ :=
    nonempty_of_measureReal_ne_zero ((by norm_num : (0 : ℝ) < 2⁻¹).trans_le hνKm).ne'
  have hμC₀ : 0 < (μ : Measure X).real (ℓ ⁻¹' J) :=
    (hμ.measureReal_ball_flowBowenEntourage_pos (x (ℓ z)) (Nat.cast_nonneg _)).trans_le
      (measureReal_mono ((hsub (ℓ z)).trans (preimage_mono (singleton_subset_iff.2 (hKJ hz)))))
  have key := natCast_mul_measureEntropy_add_integral_le hμ hKt hsub_exp hB hν hℓ hsub hmem J
  have hlog := (log_le_log hμC₀ hμC).trans_eq (log_exp _)
  nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (2 * m + 1) : (0 : ℝ) ≤ _)]

end HasLowerGibbsProperty

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

namespace HasLowerGibbsProperty

/-- **Flow equilibrium states are absolutely continuous with respect to a lower Gibbs measure.**
Assumes the two-sided Bowen balls of radius `4 * r` lie in orbit segments over a compact time set
`K_t`, and that `F` satisfies the flow Bowen bound at scale `2 * r`. -/
theorem absolutelyContinuous_of_isFlowEquilibriumState
    {g : Flow ℝ X} {F : C(X, ℝ)} {μ ν : ProbabilityMeasure X} {r K_G K_B : ℝ} {K_t : Set ℝ}
    (hμ : HasLowerGibbsProperty g F μ r K_G) (hKt : IsCompact K_t)
    (hsub_exp : ∀ x, g.twoSidedBowenBall x (4 * r) ⊆ (fun u ↦ g u x) '' K_t)
    (hB : ∀ (t : ℝ) ⦃x y : X⦄, 0 ≤ t → (∀ s ∈ Icc 0 t, dist (g s x) (g s y) ≤ 2 * r) →
      |(∫ s in (0 : ℝ)..t, F (g s x)) - ∫ s in (0 : ℝ)..t, F (g s y)| ≤ K_B)
    (hν : IsFlowEquilibriumState g F ν) : (ν : Measure X) ≪ (μ : Measure X) := by
  refine (Measure.singularPart_eq_zero (ν : Measure X) (μ : Measure X)).1 ?_
  by_contra hs0
  have hr : 0 < r := hμ.scale_pos
  have hfin : coverEntropy (g 1) univ < ⊤ :=
    g.coverEntropy_lt_top_of_twoSidedBowenBall_subset hKt (by positivity) hsub_exp 1
  set νs := (ν : Measure X).singularPart (μ : Measure X)
  have hdec : (ν : Measure X) = νs + (μ : Measure X).withDensity ((ν : Measure X).rnDeriv μ) :=
    Measure.haveLebesgueDecomposition_add _ _
  have hνs_inv (t : ℝ) : MeasurePreserving (g t) νs νs :=
    (Flow.mem_flowInvariantProbabilities.1 hν.mem_flowInvariantProbabilities t).singularPart
      (Flow.mem_flowInvariantProbabilities.1 hμ.mem_flowInvariantProbabilities t)
  have : NeZero νs := ⟨hs0⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ProbabilityMeasure X, (ρ : Measure X) = (νs univ)⁻¹ • νs :=
    ⟨⟨_, inferInstance⟩, rfl⟩
  have hρe := hν.of_eq_add hfin hνs_inv hdec hρ
  have hsing : (ρ : Measure X) ⟂ₘ (μ : Measure X) :=
    hρ ▸ (Measure.mutuallySingular_singularPart _ _).smul _
  exact (hμ.measureEntropy_add_integral_lt_flowTopologicalPressure_of_mutuallySingular
    hKt hsub_exp hB hρe.mem_flowInvariantProbabilities hsing).ne hρe.pressure_eq.symm

/-- **A flow-ergodic lower Gibbs measure is the only equilibrium state.** Assumes the two-sided
Bowen balls of radius `4 * r` lie in orbit segments over a compact time set `K_t`, and that `F`
satisfies the flow Bowen bound at scale `2 * r`. -/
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
      (flowInvariantProbabilities g) :=
    (g.upperSemicontinuousOn_measureEntropy_of_twoSidedBowenBall_subset hKt (by positivity)
      hsub_exp 1).mono (flowInvariantProbabilities_subset_invariantProbabilities g 1)
  obtain ⟨η, hη⟩ := Flow.exists_isFlowEquilibriumState F husc
  rw [hνμ, ← heq hη]
  exact hη

/-- **Uniqueness of the flow equilibrium state** for a flow-ergodic lower Gibbs measure, assuming
the two-sided Bowen balls of radius `4 * r` lie in orbit segments over a compact time set `K_t` and
that `F` satisfies the flow Bowen bound at scale `2 * r`. -/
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

end Metric

end Flow

namespace TauCeti.IsExpansiveFlow

open Flow

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {g : Flow ℝ X} {F : C(X, ℝ)}

omit [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- A common small-scale cutoff supplying both the two-sided Bowen-ball orbit-segment inclusion at
radius `4 * r` and the flow Bowen bound at radius `2 * r`. -/
private theorem exists_scale_twoSidedBowenBall_and_bowen
    (h : IsExpansiveFlow g) (hF : HasFlowBowenProperty g F) :
    ∃ r₀ > 0, ∃ K_B : ℝ, ∀ ⦃r : ℝ⦄, r ≤ r₀ →
      (∀ x, g.twoSidedBowenBall x (4 * r) ⊆ (fun u ↦ g u x) '' Icc (-1) 1) ∧
      ∀ (t : ℝ) ⦃x y : X⦄, 0 ≤ t → (∀ s ∈ Icc 0 t, dist (g s x) (g s y) ≤ 2 * r) →
        |(∫ s in (0 : ℝ)..t, F (g s x)) - ∫ s in (0 : ℝ)..t, F (g s y)| ≤ K_B := by
  obtain ⟨ε₁, hε₁, hsub⟩ := h.exists_twoSidedBowenBall_subset one_pos
  obtain ⟨ε₂, hε₂, K_B, -, hB⟩ := hasFlowBowenProperty_iff.1 hF
  refine ⟨min (ε₁ / 4) (ε₂ / 2), by positivity, K_B, fun r hr ↦ ⟨?_, ?_⟩⟩
  · exact fun x ↦ (g.twoSidedBowenBall_mono x
      (by linarith [min_le_left (ε₁ / 4) (ε₂ / 2)])).trans (hsub x)
  · exact fun t x y ht hxy ↦ hB ht fun s hs ↦
      (hxy s hs).trans (by linarith [min_le_right (ε₁ / 4) (ε₂ / 2)])

/-- **Bowen's inequality for singular measures (expansive-flow form).** For a Bowen–Walters
expansive flow `g` on a compact pseudometric space and a continuous potential `F` with the flow
Bowen property, there is a small-scale cutoff `r₀ > 0` such that whenever `μ` satisfies the lower
Gibbs property at some scale `r ≤ r₀`, every flow-invariant probability `ν` singular to `μ` has
free energy strictly below the flow pressure `P_g(F)`. -/
theorem exists_pos_forall_measureEntropy_add_integral_lt_flowTopologicalPressure_of_mutuallySingular
    (h : IsExpansiveFlow g) (hF : HasFlowBowenProperty g F) :
    ∃ r₀ > 0, ∀ ⦃r K : ℝ⦄ ⦃μ : ProbabilityMeasure X⦄, r ≤ r₀ →
      HasLowerGibbsProperty g F μ r K → ∀ ⦃ν : ProbabilityMeasure X⦄,
      ν ∈ flowInvariantProbabilities g → (ν : Measure X) ⟂ₘ (μ : Measure X) →
      (measureEntropy (ν : Measure X) (g 1) : EReal) + ∫ x, F x ∂(ν : Measure X) <
        flowTopologicalPressure g F := by
  obtain ⟨r₀, hr₀, K_B, hscale⟩ := h.exists_scale_twoSidedBowenBall_and_bowen hF
  exact ⟨r₀, hr₀, fun r K μ hr hμ ν hν hνμ ↦
    hμ.measureEntropy_add_integral_lt_flowTopologicalPressure_of_mutuallySingular isCompact_Icc
      (hscale hr).1 (hscale hr).2 hν hνμ⟩

end PseudoMetric

section Metric

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {g : Flow ℝ X} {F : C(X, ℝ)}

/-- **Every equilibrium state of an expansive flow for a Bowen potential is absolutely continuous
with respect to a small-scale lower Gibbs measure.** -/
theorem exists_pos_forall_absolutelyContinuous_of_hasLowerGibbsProperty
    (h : IsExpansiveFlow g) (hF : HasFlowBowenProperty g F) :
    ∃ r₀ > 0, ∀ ⦃r K : ℝ⦄ ⦃μ : ProbabilityMeasure X⦄, r ≤ r₀ →
      HasLowerGibbsProperty g F μ r K → ∀ ⦃ν : ProbabilityMeasure X⦄,
      IsFlowEquilibriumState g F ν → (ν : Measure X) ≪ (μ : Measure X) := by
  obtain ⟨r₀, hr₀, K_B, hscale⟩ := h.exists_scale_twoSidedBowenBall_and_bowen hF
  exact ⟨r₀, hr₀, fun r K μ hr hμ ν hν ↦
    hμ.absolutelyContinuous_of_isFlowEquilibriumState isCompact_Icc (hscale hr).1 (hscale hr).2 hν⟩

/-- **A flow-ergodic small-scale lower Gibbs measure of an expansive flow is the unique equilibrium
state of a Bowen potential.** -/
theorem exists_pos_forall_isFlowEquilibriumState_iff_eq
    (h : IsExpansiveFlow g) (hF : HasFlowBowenProperty g F) :
    ∃ r₀ > 0, ∀ ⦃r K : ℝ⦄ ⦃μ : ProbabilityMeasure X⦄, r ≤ r₀ →
      HasLowerGibbsProperty g F μ r K →
      @ErgodicVAdd ℝ X g.toAddAction.toVAdd _ (μ : Measure X) →
      ∀ ⦃ν : ProbabilityMeasure X⦄, IsFlowEquilibriumState g F ν ↔ ν = μ := by
  obtain ⟨r₀, hr₀, K_B, hscale⟩ := h.exists_scale_twoSidedBowenBall_and_bowen hF
  exact ⟨r₀, hr₀, fun r K μ hr hμ hμe ν ↦
    hμ.isFlowEquilibriumState_iff_eq isCompact_Icc (hscale hr).1 (hscale hr).2 hμe⟩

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

/-- **Uniqueness of the equilibrium state** for an expansive flow, a Bowen potential, and a
flow-ergodic probability with the lower Gibbs property at arbitrarily small scales. -/
theorem existsUnique_isFlowEquilibriumState_of_forall_exists_hasLowerGibbsProperty
    (h : IsExpansiveFlow g) (hF : HasFlowBowenProperty g F) {μ : ProbabilityMeasure X}
    (hμ : ∀ δ > 0, ∃ ε < δ, ∃ K, HasLowerGibbsProperty g F μ ε K)
    (hμe : @ErgodicVAdd ℝ X g.toAddAction.toVAdd _ (μ : Measure X)) :
    ∃! ν, IsFlowEquilibriumState g F ν :=
  ⟨μ, (h.isFlowEquilibriumState_iff_eq_of_forall_exists_hasLowerGibbsProperty hF hμ hμe).2 rfl,
    fun _ hν ↦
      (h.isFlowEquilibriumState_iff_eq_of_forall_exists_hasLowerGibbsProperty hF hμ hμe).1 hν⟩

end Metric

end TauCeti.IsExpansiveFlow
